#!/usr/bin/env python3
"""Write the `vectors` runbook: NIST's ML-DSA-44 ACVP vectors as Surfpool transactions.

Runbooks have no loops or file reads, so this script expands the vectors into one block of
actions each. Every transaction is a v1 transaction (SIMD-0385, at most 4,096 bytes). A vector
takes eight or nine transactions:

1. key: a System `CreateAccountWithSeed` for the key account (owned by the program, based on the
   payer) and the program's `InitKey` with the 1,312-byte public key, in one transaction, so
   nobody can claim the account in between. Seeding from the payer keeps every transaction to one
   signer: txtx builds messages without an explicit fee payer, so Solana takes the writable signer
   with the lowest public key, which a second signer could be;
2. prepare_<n>: `PrepareRow` for two rows of `Â` each, two transactions (a row costs about a
   quarter of the compute budget);
3. create: the same for the upload buffer, with the program's first `Write`;
4. write_<n>: the remaining `Write`s of the payload (signature, then message);
5. verify: `Verify` alone, its compute unit limit in the v1 config (a v1 transaction ignores
   compute budget instructions), sent without preflight, so an invalid vector lands as a failed
   transaction instead of stopping the runbook. Its signature is an output.

After the vectors, three instructions the program must refuse, also sent without preflight: a
write past the end of a buffer (`writeOutOfBounds`), a write by a key that is not the buffer's
authority (`wrongAuthority`), and a `Verify` against a key account whose rows were never prepared
(`keyNotPrepared`). Outputs `rule_out_of_bounds`, `rule_wrong_authority` and
`rule_key_not_prepared`.

Last, each buffer and key account is closed (`Close` and `CloseKey`, outputs `close_<tcId>` and
`close_key_<tcId>`), returning its rent to the payer.

`check.py` then compares each landed transaction with the expected outcome.

Usage: runbook.py <ml-dsa-sigver.json> <program-keypair.json> <payer-keypair.json> <intruder-keypair.json> <out-dir>
Writes <out-dir>/main.tx, and for each environment in `ENVIRONMENTS` a `fund.<env>.tx` (the action
`fund`, which every account waits for) and a `signers.<env>.tx`; txtx loads only the files of the
environment it runs. Account seeds carry a fresh nonce, so a regenerated runbook can run again on
the same cluster.
"""

import hashlib
import json
import os
import struct
import sys
from typing import List, Optional

PARAMETER_SET = "ML-DSA-44"
INTERFACE = "pure"
TAG_WRITE = 0
TAG_VERIFY = 1
TAG_CLOSE = 2
TAG_INIT_KEY = 3
TAG_PREPARE_ROW = 4
TAG_CLOSE_KEY = 5
PAYLOAD_OFFSET = 40
# The key account's data: the header, then `MlDsaProgram.KEY_PAYLOAD_BYTES` (rows bitmask, pk, tr,
# and the k rows of ℓ + 1 polynomials of 1,024 bytes).
KEY_SPACE = PAYLOAD_OFFSET + 21864
# Rows of Â (k for ML-DSA-44), and how many `PrepareRow`s share a transaction: a row costs about
# 333,000 compute units, so two fit in a 1.4M budget with room to spare.
ROWS = 4
ROWS_PER_TRANSACTION = 2
# Payload bytes per v1 transaction, within its 4,096-byte limit. A `Write` transaction spends about
# 215 bytes on its signature, header, three keys and instruction framing, leaving 3,881; the first
# also carries `CreateAccountWithSeed` (one more key and about 130 bytes of instruction), leaving
# about 3,720. Both keep a margin; txtx refuses any transaction over the limit before sending it.
FIRST_CHUNK = 3500
CHUNK = 3800
TRANSACTION_VERSION = "v1"
# Every action's signer takes its blockhash at this commitment; txtx's default, `processed`, can
# name a blockhash that the node simulating the transaction does not know yet on a load-balanced
# RPC such as devnet's ("Blockhash not found").
COMMITMENT_LEVEL = "confirmed"
COMPUTE_UNIT_LIMIT = 1_400_000
ENVIRONMENTS = ("localnet", "devnet")
# On a surfnet, enough for every buffer's rent and every fee, with room to spare.
PAYER_LAMPORTS = 1_000_000_000_000
# The intruder pays one fee and must stay rent-exempt (890,880 lamports for an empty account).
INTRUDER_LAMPORTS = 10_000_000
# The System program is named with `svm::system_program_id()`: txtx reads the literal
# "111…1" as hex (every character is a hex digit) and panics on the 16 bytes it decodes to.
# Rent exemption on a surfnet, as on mainnet: (128 + data length) × 3,480 lamports × 2 years.
RENT_LAMPORTS_PER_BYTE_YEAR = 3480
RENT_EXEMPTION_YEARS = 2
ACCOUNT_STORAGE_OVERHEAD = 128
INPUT_BYTES_MAX = 32 * 1024 * 1024


def read_bounded(path: str) -> bytes:
    with open(path, "rb") as handle:
        raw = handle.read(INPUT_BYTES_MAX + 1)
    if len(raw) > INPUT_BYTES_MAX:
        raise SystemExit(f"refusing: {path} is larger than {INPUT_BYTES_MAX} bytes")
    return raw


def public_key(keypair_path: str) -> bytes:
    """The public key of a Solana keypair file: its last 32 bytes."""
    keypair = json.loads(read_bounded(keypair_path))
    assert len(keypair) == 64, f"{keypair_path}: expected a 64-byte keypair"
    return bytes(keypair[32:])


BASE58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def base58(data: bytes) -> str:
    number = int.from_bytes(data, "big")
    digits = ""
    while number:
        number, remainder = divmod(number, 58)
        digits = BASE58_ALPHABET[remainder] + digits
    return "1" * (len(data) - len(data.lstrip(b"\0"))) + digits


def address_with_seed(base: bytes, seed: bytes, owner: bytes) -> bytes:
    """`Pubkey::create_with_seed`: SHA-256(base ‖ seed ‖ owner)."""
    return hashlib.sha256(base + seed + owner).digest()


def literal_pubkey(key: bytes) -> str:
    text = base58(key)
    # txtx reads a string made only of hex digits as hex; no address here may look like one.
    assert not all(c in "0123456789abcdefABCDEF" for c in text), text
    return '"' + text + '"'


def hexed(data: bytes) -> str:
    return '"0x' + data.hex() + '"'


def write_data(offset: int, chunk: bytes) -> bytes:
    return bytes([TAG_WRITE]) + struct.pack("<I", offset) + chunk


def verify_data(vector: dict) -> bytes:
    ctx = bytes.fromhex(vector["context"])
    sig, msg = bytes.fromhex(vector["signature"]), bytes.fromhex(vector["message"])
    return (bytes([TAG_VERIFY]) + bytes([len(ctx)]) + ctx
            + struct.pack("<H", len(sig)) + struct.pack("<I", len(msg)))


def program_instruction(data: bytes, accounts: "List[str]", payer: "Optional[str]") -> str:
    """An instruction to the program: `accounts` are `(public key, writable)` pairs, then the payer
    as a writable signer, if any (writable as well: txtx takes the fee payer from the writable
    signers of the instructions; the program ignores accounts past those it reads)."""
    blocks = [f"""        account {{
            public_key = {key}
            is_writable = {str(writable).lower()}
        }}""" for key, writable in accounts]
    if payer is not None:
        blocks.append(f"""        account {{
            public_key = signer.{payer}.public_key
            is_signer = true
            is_writable = true
        }}""")
    return ("    instruction {\n        program_id = variable.ml_dsa.program_id\n"
            f"        data = {hexed(data)}\n" + "\n".join(blocks) + "\n    }\n")


def create_with_seed(payer_key: bytes, seed: bytes, space: int, owner: bytes, payer: str,
                     account: str) -> str:
    """System `CreateAccountWithSeed`: base, seed (u64 length, bytes), lamports, space, owner."""
    lamports = (ACCOUNT_STORAGE_OVERHEAD + space) * RENT_LAMPORTS_PER_BYTE_YEAR * RENT_EXEMPTION_YEARS
    data = (struct.pack("<I", 3) + payer_key + struct.pack("<Q", len(seed)) + seed
            + struct.pack("<QQ", lamports, space) + owner)
    return f"""    instruction {{
        program_id = svm::system_program_id()
        data = {hexed(data)}
        account {{
            public_key = signer.{payer}.public_key
            is_signer = true
            is_writable = true
        }}
        account {{
            public_key = {account}
            is_writable = true
        }}
    }}
"""


def transaction_tail(payer: str, depends_on: "List[str]", preflight: bool = True,
                     compute: bool = False) -> str:
    lines = [f"    signers = [signer.{payer}]",
             f'    transaction_version = "{TRANSACTION_VERSION}"',
             f'    commitment_level = "{COMMITMENT_LEVEL}"']
    if compute:
        lines.append(f"    compute_unit_limit = {COMPUTE_UNIT_LIMIT}")
    if not preflight:
        lines.append("    skip_preflight = true")
    lines.append(f"    depends_on = [{', '.join(f'action.{a}' for a in depends_on)}]")
    return "\n".join(lines) + "\n}\n"


def fund_block(environment: str, payer_key: bytes, intruder_key: bytes) -> str:
    """The action `fund`: on a surfnet, a cheatcode funds both throwaway keys; on devnet, the payer
    (funded beforehand by `just fund-devnet`) sends the intruder enough for its one fee."""
    if environment == "devnet":
        return f"""// Generated by scripts/acvp/runbook.py: do not edit.
// The payer was funded by `just fund-devnet`; it pays the intruder's one transaction.
action "fund" "svm::send_sol" {{
    description = "Fund the intruder key, whose write the program must refuse"
    amount = {INTRUDER_LAMPORTS}
    recipient = {literal_pubkey(intruder_key)}
    signer = signer.payer_fund
    commitment_level = "{COMMITMENT_LEVEL}"
}}
"""
    assert environment == "localnet", environment
    return f"""// Generated by scripts/acvp/runbook.py: do not edit.
// Both keys are throwaway keys from `build/`: fund them with a surfnet cheatcode.
action "fund" "svm::setup_surfnet" {{
    set_account {{
        public_key = {literal_pubkey(payer_key)}
        lamports = {PAYER_LAMPORTS}
    }}
    set_account {{
        public_key = {literal_pubkey(intruder_key)}
        lamports = {INTRUDER_LAMPORTS}
    }}
}}
"""


def account_seed(kind: str, name: str, nonce: str) -> bytes:
    """The seed of a buffer (`kind` "b") or key account ("k") for vector `name`."""
    seed = f"ml-dsa-{kind}-{nonce}-{name}".encode()
    assert len(seed) <= 32, "Solana seeds are at most 32 bytes"
    return seed


def seeded_address(kind: str, name: str, owner: bytes, payer_key: bytes, nonce: str) -> str:
    return literal_pubkey(address_with_seed(payer_key, account_seed(kind, name, nonce), owner))


class Actions:
    """The runbook's actions, each with its own payer construct: txtx panics when two
    `process_instructions` actions share a signer construct, so each gets one, all on the same
    keypair."""

    def __init__(self) -> None:
        self.payers: "List[str]" = ["payer_fund"]
        self.text: "List[str]" = []

    def payer(self, action: str) -> str:
        name = f"payer_{action}"
        self.payers.append(name)
        return name

    def add(self, name: str, description: str, body: str, payer: str, depends_on: "List[str]",
            preflight: bool = True, compute: bool = False, output: "Optional[str]" = None) -> None:
        self.text.append(f"""
action "{name}" "svm::process_instructions" {{
    description = "{description}"
{body}""" + transaction_tail(payer, depends_on, preflight, compute))
        if output is not None:
            self.text.append(f"""
output "{output}" {{
    value = action.{name}.signature
}}
""")


def key_actions(actions: Actions, name: str, pk: bytes, key: str, seed: bytes, owner: bytes,
                payer_key: bytes, rows: int, after: str) -> str:
    """Create and claim a key account holding `pk`, then prepare its first `rows` rows. Returns the
    last action."""
    payer = actions.payer(f"key_{name}")
    actions.add(f"key_{name}", f"{name}: create the key account and store the public key",
                create_with_seed(payer_key, seed, KEY_SPACE, owner, payer, key)
                + program_instruction(bytes([TAG_INIT_KEY]) + pk, [(key, True)], payer),
                payer, [after])
    last = f"key_{name}"
    for first in range(0, rows, ROWS_PER_TRANSACTION):
        batch = range(first, min(first + ROWS_PER_TRANSACTION, rows))
        payer = actions.payer(f"prepare_{name}_{first}")
        body = "".join(program_instruction(bytes([TAG_PREPARE_ROW, r]), [(key, True)], payer)
                       for r in batch)
        actions.add(f"prepare_{name}_{first}", f"{name}: prepare rows {batch[0]} to {batch[-1]} of A",
                    body, payer, [last], compute=True)
        last = f"prepare_{name}_{first}"
    return last


def vector_actions(actions: Actions, vector: dict, owner: bytes, payer_key: bytes, nonce: str,
                   after: str) -> str:
    """The vector's actions, starting once `after` is done; returns its `Verify` action. Vectors
    run one after another: a burst of a hundred transactions makes a load-balanced RPC such as
    devnet's answer "Blockhash not found" for some of them, which aborts the runbook."""
    tc = vector["tcId"]
    name = str(tc)
    actions.text.append(f"""
################################################################
# tcId {tc}, {'valid' if vector['valid'] else 'invalid'}: {vector['reason']}
################################################################
""")
    key = seeded_address("k", name, owner, payer_key, nonce)
    prepared = key_actions(actions, name, bytes.fromhex(vector["pk"]), key,
                           account_seed("k", name, nonce), owner, payer_key, ROWS, after)
    buffer = seeded_address("b", name, owner, payer_key, nonce)
    payload = bytes.fromhex(vector["signature"]) + bytes.fromhex(vector["message"])
    payer = actions.payer(f"create_{tc}")
    actions.add(f"create_{tc}", f"tcId {tc}: create the buffer and write payload bytes 0 to {FIRST_CHUNK}",
                create_with_seed(payer_key, account_seed("b", name, nonce),
                                 PAYLOAD_OFFSET + len(payload), owner, payer, buffer)
                + program_instruction(write_data(0, payload[:FIRST_CHUNK]), [(buffer, True)], payer),
                payer, [after])
    previous = f"create_{tc}"
    for n, offset in enumerate(range(FIRST_CHUNK, len(payload), CHUNK), start=1):
        chunk = payload[offset:offset + CHUNK]
        payer = actions.payer(f"write_{tc}_{n}")
        actions.add(f"write_{tc}_{n}", f"tcId {tc}: write payload bytes {offset} to {offset + len(chunk)}",
                    program_instruction(write_data(offset, chunk), [(buffer, True)], payer),
                    payer, [previous])
        previous = f"write_{tc}_{n}"
    payer = actions.payer(f"verify_{tc}")
    actions.add(f"verify_{tc}",
                f"tcId {tc}: verify (expected {'success' if vector['valid'] else 'invalidSignature'})",
                program_instruction(verify_data(vector), [(buffer, False), (key, False)], payer),
                payer, [previous, prepared], preflight=False, compute=True, output=f"tc{tc}")
    return f"verify_{tc}"


def close_actions(actions: Actions, name: str, owner: bytes, payer_key: bytes, nonce: str,
                  after: "List[str]", buffer: bool = True) -> None:
    """Close the vector's buffer and key account, the payer being both their authority and the
    recipient (the runtime passes the second as a duplicate of the first, which both accept)."""
    kinds = [("b", "close", TAG_CLOSE, "buffer")] if buffer else []
    kinds.append(("k", "close_key", TAG_CLOSE_KEY, "key account"))
    for kind, prefix, tag, what in kinds:
        account = seeded_address(kind, name, owner, payer_key, nonce)
        payer = actions.payer(f"{prefix}_{name}")
        body = program_instruction(bytes([tag]), [(account, True)], payer).replace("\n    }\n", f"""
        account {{
            public_key = signer.{payer}.public_key
            is_writable = true
        }}
    }}
""", 1)
        actions.add(f"{prefix}_{name}", f"{name}: close the {what}, returning its rent", body, payer,
                    after, output=f"{prefix}_{name}")


def rules_actions(actions: Actions, vector: dict, owner: bytes, payer_key: bytes, nonce: str) -> None:
    """Instructions the program must refuse, against the last vector's buffer."""
    tc = vector["tcId"]
    buffer = seeded_address("b", str(tc), owner, payer_key, nonce)
    payload_len = (len(vector["signature"]) + len(vector["message"])) // 2
    actions.text.append("""
################################################################
# Rules: instructions the program must refuse
################################################################
""")
    payer = actions.payer("rule_out_of_bounds")
    actions.add("rule_out_of_bounds",
                "Write 2 bytes starting at the last payload byte (expected writeOutOfBounds)",
                program_instruction(write_data(payload_len - 1, b"\0\0"), [(buffer, True)], payer),
                payer, [f"verify_{tc}"], preflight=False, output="rule_out_of_bounds")
    actions.add("rule_wrong_authority",
                "Write as a key that is not the buffer's authority (expected wrongAuthority)",
                program_instruction(write_data(0, b"\0"), [(buffer, True)], "intruder"),
                "intruder", [f"verify_{tc}"], preflight=False, output="rule_wrong_authority")
    # A key account that holds the vector's public key but none of its rows.
    key = seeded_address("k", "unprepared", owner, payer_key, nonce)
    created = key_actions(actions, "unprepared", bytes.fromhex(vector["pk"]), key,
                          account_seed("k", "unprepared", nonce), owner, payer_key, 0, f"verify_{tc}")
    payer = actions.payer("rule_key_not_prepared")
    actions.add("rule_key_not_prepared",
                "Verify against a key account with no prepared rows (expected keyNotPrepared)",
                program_instruction(verify_data(vector), [(buffer, False), (key, False)], payer),
                payer, [f"verify_{tc}", created], preflight=False, compute=True,
                output="rule_key_not_prepared")


HEADER = """################################################################
# NIST's ML-DSA-44 ACVP vectors, sent to the deployed verifier.
# Generated by scripts/acvp/runbook.py from scripts/acvp/vectors/ml-dsa-sigver.json: do not edit.
# Each output is the signature of a `Verify` transaction; `just test` checks their outcomes.
################################################################

addon "svm" {
    rpc_api_url = input.rpc_api_url
    network_id = input.network_id
}

variable "ml_dsa" {
    value = svm::get_program_from_native_project(
        "ml_dsa",
        "build/ml_dsa-keypair.json",
        null,
        "build/ml_dsa.cert.so"
    )
}
"""


def main() -> int:
    if len(sys.argv) != 6:
        print(__doc__, file=sys.stderr)
        return 2
    vectors_path, program_keypair, payer_keypair, intruder_keypair, out_dir = sys.argv[1:]
    vectors = [v for v in json.loads(read_bounded(vectors_path))
               if v["parameterSet"] == PARAMETER_SET and v["interface"] == INTERFACE]
    assert vectors, f"no {PARAMETER_SET} {INTERFACE} vectors in {vectors_path}"
    owner = public_key(program_keypair)
    payer_key = public_key(os.path.expanduser(payer_keypair))
    intruder_key = public_key(os.path.expanduser(intruder_keypair))
    nonce = os.urandom(4).hex()
    os.makedirs(out_dir, exist_ok=True)
    actions = Actions()
    previous = "fund"
    for vector in vectors:
        previous = vector_actions(actions, vector, owner, payer_key, nonce, previous)
    rules_actions(actions, vectors[-1], owner, payer_key, nonce)
    actions.text.append("\n################################################################\n"
                        "# Close every buffer and key account, returning their rent\n"
                        "################################################################\n")
    for vector in vectors[:-1]:
        close_actions(actions, str(vector["tcId"]), owner, payer_key, nonce,
                      [f"verify_{vector['tcId']}"])
    # The rules use the last buffer, so it closes after them.
    rules = ["rule_out_of_bounds", "rule_wrong_authority", "rule_key_not_prepared"]
    close_actions(actions, str(vectors[-1]["tcId"]), owner, payer_key, nonce, rules)
    close_actions(actions, "unprepared", owner, payer_key, nonce, rules, buffer=False)
    payers = actions.payers
    with open(os.path.join(out_dir, "main.tx"), "w") as handle:
        handle.write(HEADER + "".join(actions.text))
    for environment in ENVIRONMENTS:
        with open(os.path.join(out_dir, f"fund.{environment}.tx"), "w") as handle:
            handle.write(fund_block(environment, payer_key, intruder_key))
        with open(os.path.join(out_dir, f"signers.{environment}.tx"), "w") as handle:
            handle.write("// Generated by scripts/acvp/runbook.py: one construct per action, one keypair.\n")
            for name in payers:
                handle.write(f'\nsigner "{name}" "svm::secret_key" {{\n    keypair_json = "{payer_keypair}"\n}}\n')
            handle.write(f'\n// Not the buffers\' authority: its write must be refused.\n'
                         f'signer "intruder" "svm::secret_key" {{\n    keypair_json = "{intruder_keypair}"\n}}\n')
    print(f"{len(vectors)} vectors, {len(payers)} transactions -> {out_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
