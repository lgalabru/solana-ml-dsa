# FIPS 204 source correspondence

The reference is **FIPS 204, Module-Lattice-Based Digital Signature Standard** (NIST, August
2024), <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf>, SHA-256 of the PDF
`57239b9f84c03227eda3ca0991204dc7764c79af9ce2e6824eda774918d46b6b`. SHAKE comes from
**FIPS 202, SHA-3 Standard** (NIST, August 2015). Reviewed 10 December 2026.

## Scope

`MlDsa.Spec` restates the **verification** algorithms only, for the three parameter sets:
ML-DSA-44, ML-DSA-65 and ML-DSA-87. Key generation, signing and the pre-hash interface
(`HashML-DSA.Verify`, Algorithm 5) are out of scope.

The conformance evidence is NIST's ACVP vectors (`scripts/acvp/vectors/SOURCE`): 135 of 135
agree, across the three parameter sets and three interfaces: pure (`ML-DSA.Verify`), internal
(`ML-DSA.Verify_internal` given `M′`) and internal with an external `μ`.

## Definition by definition

| `MlDsa` | FIPS 204 | Notes |
|---|---|---|
| `q`, `n`, `d`, `zeta` | Section 4, Table 1; Section 2.5 | — |
| `Params`, `ML_DSA_44`, `ML_DSA_65`, `ML_DSA_87` | Section 4, Table 1 | Key and signature sizes pinned to Table 2 by `decide` |
| `bitlen` | Section 2.3 | — |
| `Shake.keccakF`, `theta`, `rho`, `pi`, `chi`, `iota`, `rc` | FIPS 202, Algorithms 1 to 7 | `ρ` offsets pinned to FIPS 202, Table 2 |
| `Shake.shake`, `pad`, `absorbBlocks`, `squeezeBlocks` | FIPS 202, Algorithm 8 and Sections 5.1, 6.2 | — |
| `H`, `G` | Section 3.7 | `SHAKE256` and `SHAKE128` |
| `integerToBits`, `bitsToInteger`, `bitsToBytes`, `bytesToBits` | Algorithms 9, 10, 12, 13 | — |
| `coeffFromThreeBytes` | Algorithm 14 | — |
| `simpleBitPack`, `simpleBitUnpack`, `bitUnpack` | Algorithms 16, 18, 19 | — |
| `hintBitUnpack` | Algorithm 21 | `none` is FIPS 204's `⊥` |
| `pkDecode`, `sigDecode`, `w1Encode` | Algorithms 23, 27, 28 | — |
| `sampleInBall`, `sampleJ` | Algorithm 29 | With the Appendix C limit; see below |
| `rejNTTPoly`, `rejNTTLoop` | Algorithm 30 | With the Appendix C limit; see below |
| `expandA` | Algorithm 32 | — |
| `modPm`, `decompose`, `useHint` | Section 2.3 (`mod±`); Algorithms 36 and 40 | — |
| `bitRev8`, `zetas` | Algorithm 43; Appendix B | First and last table entries pinned by `decide` |
| `ntt`, `invNtt` | Algorithms 41 and 42 | Loop counters in closed form; see below |
| `verifyMu` | Algorithm 8, lines 1 to 5 and 8 to 13 | Also refuses a key or signature of the wrong length |
| `verifyInternal` | Algorithm 8 | Lines 6 and 7 compute `μ` |
| `verify` | Algorithm 3 | — |

## Departures in form

Each is a restatement, not a change of behavior. The ACVP vectors exercise all of them.

- **Loop limits (Appendix C).** FIPS 204 lets an implementation bound its rejection-sampling
  loops, at no less than Table 3's limits, provided every execution that reaches the bound gets
  the same result. The specification bounds both loops verification uses at exactly Table 3's
  limits: RejNTTPoly at 298 iterations (894 bytes of `G`), SampleInBall at 221 bytes of `H`
  (which also bounds its loop iterations, at 213 ≥ 121). Reaching a limit makes `verify` return
  `false`. The probability of reaching either on any input is below 2^−256.
- **Incremental squeezing.** RejNTTPoly and SampleInBall call `Squeeze` repeatedly on one XOF
  context (Section 3.7). The concatenated outputs of successive squeezes are a prefix of one long
  squeeze (SP 800-185), so the specification squeezes the limit's worth of bytes once and reads
  them in order.
- **NTT loop counters.** Algorithms 41 and 42 advance a counter `m` through nested `while` loops.
  `ntt` and `invNtt` iterate layer `l` and block `b` and use the value `m` has there: `2^l + b`
  in the forward transform, `256/2^l − 1 − b` in the inverse.
- **Bit strings.** `M′` is a bit string in FIPS 204; every message here is a whole number of
  bytes, as are ACVP's, so `M′` and `μ`'s input are byte strings (`BytesToBits` of a byte string
  is the identity on its byte representation).
- **Signed values.** `z` and the low bits `r0` are integers; polynomials in `R_q` and `T_q` are
  arrays of naturals in `[0, q)`. `z` enters the NTT as `z mod q`.
- **The norm check is on decoded values.** `‖z‖∞` is computed on `BitUnpack`'s integers, which are
  already in `(−q/2, q/2]`, so `mod±` is the identity on them.

## Conditions

- Byte strings are Lean lists; lengths are unbounded. The on-chain program bounds them
  (`packages/ml-dsa-program/TRUST.md`).
- SHAKE is this package's own transcription of FIPS 202, tested only through the ACVP vectors
  (every vector hashes with both SHAKE128 and SHAKE256).
