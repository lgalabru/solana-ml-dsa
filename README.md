<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/banner-light.svg">
    <img alt="solana-ml-dsa: lattice signatures, verified on Solana" width="100%" src="docs/assets/banner-light.svg">
  </picture>
</div>

**solana-ml-dsa is an experiment in verifying post-quantum signatures on
Solana.** It is an ML-DSA
([FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf))
verifier written in Lean 4, compiled to sBPF with
[lean-svm](https://github.com/lgalabru/lean-svm), and checked transaction by
transaction against NIST's official test vectors.

New to ML-DSA? [How ML-DSA works](https://lgalabru.github.io/solana-ml-dsa/) is an interactive guide that
explains the scheme from scratch and quizzes you along the way.

> [!IMPORTANT]
> This repository is purely experimental: a study of what Lean and lean-svm can
> do, not a product. Do not use it, deploy it to mainnet, or build on it. It has
> not been audited. The proof that the program computes the specification rests
> on lean-svm's model of the Solana runtime and on its trusted front end. Its
> interfaces will change without notice, and it is provided "as is", without
> warranties of any kind. See [what is and is not established](packages/ml-dsa-program/TRUST.md).

> [!TIP]
> Its sibling, [solana-slh-dsa](https://github.com/lgalabru/solana-slh-dsa), verifies the hash-based standard, SLH-DSA (FIPS 205), the same way: a Lean specification, a program compiled with lean-svm, NIST's vectors on devnet, and a proof that the program computes the specification.

| | |
| --- | --- |
| **Specification** | FIPS 204 verification in Lean: 135 of 135 NIST ACVP vectors agree (ML-DSA-44, -65 and -87; pure, internal and external-μ interfaces) |
| **Program** | ML-DSA-44, pure interface: 15 of 15 NIST vectors agree on chain, 0.64 to 1.15 million compute units per verification depending on the message length, 21 KB certified build |
| **Compilation** | lean-svm's `--certify` passes; the certified build is the one deployed |
| **Proof of equivalence** | Proved in the kernel: for a prepared key, the `Verify` instruction succeeds exactly when `MlDsa.verify ML_DSA_44` accepts, for every input; `PrepareRow` writes exactly `ExpandA(ρ)` and `NTT(t1 · 2^d)` ([`ml-dsa-proof`](packages/ml-dsa-proof/README.md), [what it rests on](packages/ml-dsa-program/TRUST.md#what-the-proof-rests-on)) |

## Run it

You need [elan](https://github.com/leanprover/elan) (Lean),
[Surfpool](https://surfpool.run), the
[Solana CLI](https://solana.com/docs/intro/installation), Python 3,
[just](https://just.systems), and the lean-svm fork cloned next to this
repository:

```sh
git clone -b feat/sdk-glue https://github.com/lgalabru/lean-svm ../lgalabru
```

The public key, the vectors' signatures and messages travel in v1 transactions
([SIMD-0385](https://github.com/solana-foundation/solana-improvement-documents/pull/385),
up to 4,096 bytes). Surfpool's runbooks gain v1 support with
[solana-foundation/txtx#435](https://github.com/solana-foundation/txtx/pull/435);
until a Surfpool release includes it, build Surfpool against that branch (uncomment
the local `txtx-*` patches in Surfpool's `Cargo.toml`) and point `SURFPOOL` at the
binary:

```sh
export SURFPOOL=/path/to/surfpool/target/release/surfpool
```

### 1. The specification against NIST's vectors

```sh
just test-spec
```

This builds every library with warnings as errors, then runs
`MlDsa.verify`, `MlDsa.verifyInternal` and `MlDsa.verifyMu` on all 135 vectors in
[`scripts/acvp/vectors/`](scripts/acvp/vectors/SOURCE): three parameter sets,
three interfaces, valid and invalid signatures.

### 2. The program on a local surfnet

```sh
just test
```

`just test` runs the specification, then compiles the program and sends it
every vector. If no surfnet is listening on port 8899 it starts one for the
run. To watch the transactions land in Surfpool's dashboard, start one
yourself first, in another terminal:

```sh
just surfnet    # terminal 1: a local surfnet, offline
just test       # terminal 2
```

Step by step, `just test` does this:

| Step | Command | What happens |
| --- | --- | --- |
| Build | `just program` | Compiles `MlDsaProgram` to `build/ml_dsa.so` and the certified `build/ml_dsa.cert.so`, and creates throwaway keys in `build/` (program, payer, intruder). It never touches `~/.config/solana/id.json`. |
| Deploy | `just deploy` | [`runbooks/deployment`](runbooks/README.md) funds the payer with a surfnet cheatcode, then deploys `build/ml_dsa.cert.so`. |
| Generate | `just runbooks` | Turns NIST's ML-DSA-44 vectors into [`runbooks/vectors`](runbooks/README.md): 129 v1 transactions that, per vector, create a key account and prepare it, create a buffer, write the signature and message in chunks of up to 3,800 bytes, then verify. |
| Send | `surfpool run vectors` | Sends them. Invalid vectors fail on chain, which is the point: `Verify` runs without preflight so each rejection lands as a transaction that can be checked. |
| Check | `scripts/acvp/check.py` | Fetches every `Verify` transaction and compares it with NIST's verdict, checks that the program refuses three illegal instructions, and that every account was closed. It exits non-zero on any disagreement. |

Surfpool's log prints a `custom program error: 0x1` for each of the 12
invalid vectors. That is the program rejecting them, as NIST expects;
`check.py` is the verdict.

### 3. The program on devnet

The devnet RPC faucet is closed, so the throwaway payer needs devnet SOL from
you: about 4 SOL while it runs, mostly rent for the 16 key accounts and 15 buffers.
The runbook closes every account at the end, so all but the deployment (about
0.3 SOL) and the fees comes back.

```sh
just fund-devnet    # prints the payer's address and balance; send SOL there, e.g. from faucet.solana.com
just test-devnet    # deploys, sends every vector, checks them, and updates the table below
```

devnet's public RPC is rate limited and load balanced, which can fail a run with
"Blockhash not found". To use a provider's devnet endpoint instead, set
`DEVNET_RPC_URL`; it goes into a local manifest that Git ignores.

## Results

Each row is one of NIST's ML-DSA-44 ACVP vectors (pure interface), followed by
the three instructions the program must refuse. **NIST expects** is NIST's
verdict; **On chain** is what the deployed program did, linked to its
transaction. `just test-devnet` rewrites this table, and only when every row
agrees.

<!-- acvp:results begin: generated by scripts/acvp/check.py --readme -->
Program [`HvoLhPhENtUG8VsdtQS7ArHyUXuRoXbCrHSnzDEgNB4t`](https://explorer.solana.com/address/HvoLhPhENtUG8VsdtQS7ArHyUXuRoXbCrHSnzDEgNB4t?cluster=devnet) on devnet.

| tcId | NIST case | NIST expects | On chain | Compute units |
| ---: | --- | :---: | :---: | ---: |
| [1](scripts/acvp/vectors/ml-dsa-sigver.json#L3) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/57N7GDAoRBU2bYM4pYfVHBCvdPjg9ivDqsijBPLmJezuQDSUxeFembyVTAd2S9YeRp8j3Ey6mQTzGNcngQxTpPs5?cluster=devnet) | [1,148,469](https://explorer.solana.com/tx/57N7GDAoRBU2bYM4pYfVHBCvdPjg9ivDqsijBPLmJezuQDSUxeFembyVTAd2S9YeRp8j3Ey6mQTzGNcngQxTpPs5?cluster=devnet) |
| [2](scripts/acvp/vectors/ml-dsa-sigver.json#L15) | modified signature - z | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4yBKzWynX1GWn1r8wqct1BsnW3QancE75fB5GDEzKWLdSVBPQbfsnYCkRy7b1Qnd6RB7k2TF4TfLncjL53TnL9sK?cluster=devnet) | — |
| [3](scripts/acvp/vectors/ml-dsa-sigver.json#L27) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/E24TBcgEzLKaGF9LVv7Lw9zZHuy4iqHbiLEXQjHcsjrNGZZGEf8WYK6JsCZFGVHN1GRNuh2UhghPtiUkMDYH1W8?cluster=devnet) | [639,354](https://explorer.solana.com/tx/E24TBcgEzLKaGF9LVv7Lw9zZHuy4iqHbiLEXQjHcsjrNGZZGEf8WYK6JsCZFGVHN1GRNuh2UhghPtiUkMDYH1W8?cluster=devnet) |
| [4](scripts/acvp/vectors/ml-dsa-sigver.json#L39) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5C48i19MfuR66SpS7ATkUEg1EqUjnFqUrAd8QS23nuyWBbVq2XFkF1MQXb6P3wLUcxYBz2QFG6VvuUsNVwGRiDoX?cluster=devnet) | — |
| [5](scripts/acvp/vectors/ml-dsa-sigver.json#L51) | modified signature - hint | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5xCcN4GfZ8piky5xzwGRmevA88c7jwaKqr6r7n6azVh6ZwHFVeQZ7hgtvKbxg8ZTBv8xfxdKnmq4KTEUbknUMm1a?cluster=devnet) | — |
| [6](scripts/acvp/vectors/ml-dsa-sigver.json#L63) | modified signature - commitment | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5ZNnW2QNijeavvjUdbCottgWKpMBtdwNHRok5usu8TSqvswis8A9exxu2651NDrjrLGRmPiAjZTsyU11Pdt6fRRQ?cluster=devnet) | — |
| [7](scripts/acvp/vectors/ml-dsa-sigver.json#L75) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/xr2L7VYfhunQUDVkXchBymQRTKekzNcCzUTVESRtGGisrLgrfidbxvXTm3M3osAk37U67pfSiWh8wvUESUqh4ju?cluster=devnet) | [867,918](https://explorer.solana.com/tx/xr2L7VYfhunQUDVkXchBymQRTKekzNcCzUTVESRtGGisrLgrfidbxvXTm3M3osAk37U67pfSiWh8wvUESUqh4ju?cluster=devnet) |
| [8](scripts/acvp/vectors/ml-dsa-sigver.json#L87) | modified signature - z | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/65mwFbz4Tk3gB7b67ohYiGZ3ZnTFGtyrRw2nzoC5Cdq6VzXuzvEfyvXDFhmfoq9JZq1EfQFRLmKUNZKybQjfh3AM?cluster=devnet) | — |
| [9](scripts/acvp/vectors/ml-dsa-sigver.json#L99) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4W6bTJ5YuYerMCZzuJEBaeq6tQYH3f5iXcgzZCugmniykpxJV31nxwkeDopsoiTGbyDK5epst29Ey1rJofzdrhsE?cluster=devnet) | — |
| [10](scripts/acvp/vectors/ml-dsa-sigver.json#L111) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5HGwSTxevt1LM6wpWEHf8vAjbMrhA4RMtwjndbBBSHVuNihkHQYuCNS9sNdMgeK5FuKZKeG54SdQ8n3WqzQj9Jcr?cluster=devnet) | — |
| [11](scripts/acvp/vectors/ml-dsa-sigver.json#L123) | modified signature - z | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/2NF8jT7ywpEDP1JsHGE6HCpEm1Nqd1TgwrqKthop9mussd4MsV9pBpaH9kGCoMokBYA9r4uM9F8weSEGrPvczDKH?cluster=devnet) | — |
| [12](scripts/acvp/vectors/ml-dsa-sigver.json#L135) | modified signature - hint | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/45yGnTN6frMgLYjAseqpoNXiXdkMde4EM9xBqiv5as21tcGgk5M3WPxpDL6ak6dQSUtfL8GjPFj7eGd7zncda1qa?cluster=devnet) | — |
| [13](scripts/acvp/vectors/ml-dsa-sigver.json#L147) | modified signature - commitment | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/29fJLJTVMC4Q9xHS4MuqRw1WYMx5jdbj6P1ZKX8hBGsVFh3LnNRLJc9Yu6LUfhrL4fRNGGGS4u3Zsz9FLh7DzCMK?cluster=devnet) | — |
| [14](scripts/acvp/vectors/ml-dsa-sigver.json#L159) | modified signature - hint | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3vNAdiTXyRD9rHeGXM9xAa9n6yxcukKpEeouRuxhGZu4TKmsArfo8LhJ78WPGxQEfmYMUTvuVzwsFFDETd3W1skw?cluster=devnet) | — |
| [15](scripts/acvp/vectors/ml-dsa-sigver.json#L171) | modified signature - commitment | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5sKi3qy5C2zaZuref677st7n1bCZYkB9ABAQmPavQ5FzjqGyoHB5uBetFTUmTXe4ZQXqHQ3gd9rAtXzp1B1Gn22n?cluster=devnet) | — |
| — | A write past the end of the buffer | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/2GoEwnNYKZQtszbj6tmXPGZzaWnBZpihz8X5LhvhQomQhCXU7Xw4Pq4YjQ65d4bygtcgy2KzCA6Vh5jx3jSHw4EW?cluster=devnet) | — |
| — | A write by a key that is not the buffer's authority | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/2uDjigmtrpD2kXuvvBJqYbKhtgEmVUFgCYw9mz8gdqK7D3Rje34JCMTFuMVCW3hXXQ35zcduQC7Q2wnLfnBzoBiV?cluster=devnet) | — |
| — | A verification against a key account with no prepared rows | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/6w6JuJ2DF73T3iR5ggiRqHppicYUhed7ftEFkPE7EzdwiGEzhJNRCsZqBkv8DrufeDS8V6Bm9VvMYQ8H1insRwn?cluster=devnet) | — |
<!-- acvp:results end -->

## How it works

Verifying ML-DSA means rebuilding the signer's commitment `w1 = HighBits(Az − c·t1·2^d)`
from the public key and the signature, and hashing it to compare with the signature's
challenge. Two things are too big for one transaction:

- **The public key's matrix.** `Â = ExpandA(ρ)` is sixteen polynomials sampled from
  SHAKE128, and with `NTT(t1 · 2^d)` it costs about 1.3 million compute units. It depends
  only on the public key, so it is computed once, a row per instruction, into a **key
  account** (21,904 bytes) that any number of verifications then read.
- **The signature and message.** 2,420 bytes of signature and up to 8 KB of message are
  written into an **upload buffer** first, as in any large-input Solana program.

```mermaid
flowchart LR
    K1[CreateAccountWithSeed<br/>+ InitKey pk] --> K2[PrepareRow × 4]
    K2 --> K[(Key account<br/>pk, tr, Â, t̂1)]
    B1[CreateAccountWithSeed<br/>+ first Write] --> B2[Write × n]
    B2 --> B[(Buffer account<br/>signature ‖ message)]
    K --> V[Verify<br/>context]
    B --> V
    V -->|valid| E[Success]
    V -->|invalid| F[Custom error 1]
```

| Tag | Instruction | Data after the tag | What it does |
| ---: | --- | --- | --- |
| 0 | Write | offset `u32`, bytes | Stores bytes in the buffer. Only the key that created it may write, and never past its end. |
| 1 | Verify | context length, context, signature length `u16`, message length `u32` | Runs FIPS 204's `ML-DSA.Verify` (Algorithm 3) over the buffer, with the prepared key; fails with `invalidSignature` if the signature does not hold. |
| 2 | Close | — | Returns the buffer's rent to a recipient. Only its authority may close it. |
| 3 | InitKey | `pk` (1,312 bytes) | Claims a fresh key account, stores `pk` and `tr = H(pk, 64)`. |
| 4 | PrepareRow | row `r` | Computes row `r` of `Â` and `NTT(t1[r] · 2^d)`. Anyone may: it depends only on `pk`. |
| 5 | CloseKey | — | Returns the key account's rent. Only its authority may close it. |

Solana has no SHAKE syscall, so the program computes Keccak-f[1600] itself (about
10,000 compute units per permutation). Hashing the message to `μ` is most of the
cost for long messages; the NTTs, the sampling and the decoding make up the rest.

The program in
[`packages/ml-dsa-program`](packages/ml-dsa-program/README.md) mirrors the
specification in [`packages/ml-dsa-spec`](packages/ml-dsa-spec/README.md),
where every definition maps to a numbered algorithm in FIPS 204
([source notes](packages/ml-dsa-spec/source-notes/fips-204.md)).

## Layout

| Path | What |
| --- | --- |
| [`packages/ml-dsa-spec/`](packages/ml-dsa-spec/README.md) | `MlDsa`: FIPS 204 verification over bytes, with FIPS 202's SHAKE; `MlDsaTest`: the ACVP runner; source notes |
| [`packages/ml-dsa-program/`](packages/ml-dsa-program/README.md) | `MlDsaProgram`: the on-chain program and its trust boundary |
| [`packages/ml-dsa-proof/`](packages/ml-dsa-proof/README.md) | `MlDsaProof`: proofs that the program computes the specification |
| [`runbooks/`](runbooks/README.md) | Surfpool runbooks: deploy the program, send it NIST's vectors |
| [`scripts/acvp/`](scripts/acvp/README.md) | NIST's vectors, pinned by commit and hash, and the scripts that select them, turn them into a runbook and check the results |
| [`docs/`](docs/README.md) | Design records |

To refresh the vectors from NIST, at the pinned commit and with its hash
checked: `just vectors`.

## License

[Apache-2.0](LICENSE). Third-party material: [NOTICE.md](NOTICE.md).
