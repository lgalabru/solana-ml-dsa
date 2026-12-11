# ADR 0001: On-chain ML-DSA verifier

Status: accepted · Living design
Updated: 2026-12-11

## Scope and concepts

A Solana program, written in Lean and compiled to sBPF with lean-svm, that verifies ML-DSA
signatures as FIPS 204 specifies them. ML-DSA is NIST's module-lattice signature standard
(formerly CRYSTALS-Dilithium): a signature proves knowledge of a short secret `s` with
`t = As1 + s2`, and the verifier rebuilds the signer's commitment from the signature's response
`z`, its challenge `c` and a hint `h`.

| ML-DSA-44 | |
|---|---|
| Public key | 1,312 B (`ρ` ‖ `t1`, four polynomials of 10-bit coefficients) |
| Signature | 2,420 B (`c̃` 32 B, `z` 4 × 576 B, hint 84 B) |
| Message | any length, with a context string of up to 255 B |
| Hashes | SHAKE128 (`G`, sampling `Â`) and SHAKE256 (`H`: `tr`, `μ`, the challenge) |
| Arithmetic | `R_q = ℤ_q[X]/(X^256 + 1)`, `q = 8,380,417`, NTT-based multiplication |

## Current design and rationale

**Why ML-DSA-44.** It has the smallest keys and signatures of the three sets (security
category 2), and its matrix is 4 × 4, so a key prepares in four transactions. The specification
covers all three sets; the program could be instantiated for the others
([RFD 0001](../rfd/0001-messages-and-parameter-sets.md)).

**Specification first.** [`MlDsa.Spec`](../../packages/ml-dsa-spec/MlDsa/Spec.lean) restates the
FIPS 204 verification algorithms over bytes, one definition per algorithm, with its own FIPS 202
SHAKE ([`MlDsa.Shake`](../../packages/ml-dsa-spec/MlDsa/Shake.lean)); the
[source notes](../../packages/ml-dsa-spec/source-notes/fips-204.md) map each definition. The
rejection-sampling loops are bounded at FIPS 204 Appendix C's limits. It is checked against
NIST's ACVP vectors.

**Software Keccak.** Solana has no SHAKE syscall (`sol_keccak256` is legacy Keccak-256, a
different padding), so the program computes Keccak-f[1600] itself: 25 lanes on the heap, `θ`,
`ρ` and `π` fused into one pass per lane, `χ` a row at a time, about 10,000 compute units per
permutation. The sponge absorbs and squeezes a byte at a time, as FIPS 204's incremental API
does, with a lane-at-a-time fast path when aligned.

**Preparing a key.** `ExpandA(ρ)` (sixteen polynomials sampled from SHAKE128) and
`NTT(t1 · 2^d)` depend only on the public key and cost about 1.3 million compute units, nearly a
whole transaction's budget. They are computed once, one row of `Â` per `PrepareRow` instruction
(about 321,000 units each), into a key account that `InitKey` created with `pk` and
`tr = H(pk, 64)`. `Verify` reads them from there and refuses a key whose four rows are not all
prepared. Anyone may prepare a row: it depends only on the stored public key.

**Transport.** A signature and its message do not fit in a transaction with the rest. The client
writes both into a program-owned buffer account (lean-svm's `UploadBuffer`), calls `Verify`, then
`Close` returns the buffer's rent. The vectors runbook uses v1 transactions (SIMD-0385, 4,096 B),
which also carry `InitKey`'s 1,312-byte public key. Instructions and layouts are in the
[program README](../../packages/ml-dsa-program/README.md).

**Arithmetic.** Coefficients are `u32` in `[0, q)`; a product is below `q² < 2^46`, so plain
64-bit multiplication and `%` compute FIPS 204's arithmetic directly, with no Montgomery form.
The NTT and NTT⁻¹ follow Algorithms 41 and 42's loop nest exactly. The zetas table is a constant
in the program's read-only data (`.rodata`, lean-svm#47), proved equal to FIPS 204's Appendix B;
until lean-svm had read-only tables, each instruction rebuilt it on the heap from `ζ` by walking
`BitRev8`, which cost about 5,000 units per verification and 10,000 per prepared row.

**Working memory** is the program heap (8,560 of the 32 KiB Solana maps). A row of
`Â ∘ ẑ − ĉ ∘ t̂` is accumulated with one reduction for the four products, inverted, and passed
through `UseHint` and `w1Encode` before the next row, so only one row is ever held.

## Compute budget

Measured on devnet for the certified build (20,560 B, with the zetas table in `.rodata` and
lean-svm of 2026-12-11): 639,354, 867,918 and 1,148,469 compute units on the three valid NIST vectors, whose messages are 1,268, 4,193 and
7,872 bytes. Without the message, a verification costs about 545,000 units: nine NTTs (about
30,000 each), sampling the challenge, decoding, the rows, and two SHAKE256 hashes. Hashing the
message to `μ` costs about 80 units per byte.

Before tuning, the 7,872-byte vector cost 1,379,651 units. Two changes brought it down: absorbing
a lane at a time when aligned (with the position kept in a register), and restructuring the
Keccak round so the compiler stops spilling, by storing the column parities and `D` in memory
(from 474 to 414 instructions per round).

## Implementation map

| Path | Role |
|---|---|
| `packages/ml-dsa-spec/MlDsa/Params.lean` | Parameter sets (Table 1), sizes pinned to Table 2 |
| `packages/ml-dsa-spec/MlDsa/Shake.lean` | FIPS 202: Keccak-f[1600], SHAKE128 and SHAKE256 |
| `packages/ml-dsa-spec/MlDsa/Spec.lean` | FIPS 204 verification over bytes |
| `packages/ml-dsa-spec/MlDsaTest/Acvp.lean` | Specification against NIST's vectors |
| `packages/ml-dsa-program/MlDsaProgram/Keccak.lean` | Keccak-f[1600] and the sponge in sBPF |
| `packages/ml-dsa-program/MlDsaProgram/Poly.lean` | Zetas, NTT, NTT⁻¹ |
| `packages/ml-dsa-program/MlDsaProgram/Verifier.lean` | Sampling, decoding, hints, `verify`, the instructions |
| `packages/ml-dsa-proof/` | The equivalence proof ([map](../../packages/ml-dsa-proof/README.md)) |
| `scripts/acvp/` | NIST's vectors, the runbook generator and the result checker |
| `runbooks/` | Surfpool runbooks: deployment and vectors |
| `Justfile` | Build, test and vector recipes |

## Verification

`just test` runs the following; `just test-devnet` repeats the program checks on devnet.

- **Specification:** `MlDsa.verify`, `verifyInternal` and `verifyMu` agree with NIST on all 135
  ACVP vectors: ML-DSA-44, -65 and -87; pure, internal and external-μ (27 valid; invalid ones
  modify `z`, the hint, the commitment or the message).
- **Program:** on a surfnet, the vectors runbook sends every ML-DSA-44 pure vector as v1
  transactions (129 in all): per vector, a key account (`CreateAccountWithSeed` + `InitKey`, then
  two transactions of two `PrepareRow`s), a buffer (`CreateAccountWithSeed` + `Write`, more
  `Write`s), then `Verify`. `check.py` requires success for the 3 valid vectors and error `1` for
  the 12 invalid ones, then three refusals: a write past a buffer's end (`2`), a write by a key
  that is not its authority (`3`), and a `Verify` against an unprepared key (`4`). Every buffer
  and key account must close.
- **Compiler:** the deployed build passes lean-svm's certification (lowering, 594 optimizer steps,
  register allocation and code generation).
- **Equivalence, in the kernel:** `processVerify_spec` proves that `Verify` succeeds exactly when
  `MlDsa.verify ML_DSA_44` accepts, for every input and every prepared key; `prepareRow_spec`
  proves what `PrepareRow` writes. Both depend only on Lean's standard axioms, checked by
  `#guard_msgs`; `lake --wfail build` checks everything. The method is in
  [RFD 0002](../rfd/0002-program-equals-specification.md).

`just vectors` re-fetches NIST's file at the pinned commit, checks its SHA-256, and regenerates
the vectors.

## Trade-offs and gaps

- **The proof is relative to lean-svm's model** of memory and of `sol_memset`/`sol_memcpy`, and
  lean-svm's front end is trusted ([trust boundary](../../packages/ml-dsa-program/TRUST.md)). The
  account checks before verification are hypotheses of the theorem, and so is the key account's
  history across transactions.
- **Messages are bounded by compute**, not by the format: about 10 KB fits the 1.4 million
  units of one transaction ([RFD 0001](../rfd/0001-messages-and-parameter-sets.md)).
- **One parameter set on chain**, and no pre-hash interface.
- **A key account costs about 0.153 SOL of rent** while it lives (21,904 bytes); `CloseKey`
  returns it.
