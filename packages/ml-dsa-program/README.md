# ml-dsa-program

The on-chain verifier: ML-DSA-44, pure interface (FIPS 204, Algorithm 3), compiled to sBPF by
lean-svm. Each definition names the FIPS 204 or FIPS 202 algorithm it implements.

| Module | What |
|---|---|
| `MlDsaProgram.Keccak` | Keccak-f[1600] and a byte-at-a-time SHAKE sponge on the heap |
| `MlDsaProgram.Poly` | The zetas table, NTT and NTT⁻¹ in place, on `u32` coefficients |
| `MlDsaProgram.Verifier` | Sampling, decoding, hints, verification and the instructions |

| Tag | Instruction | Accounts | Data after the tag |
|---|---|---|---|
| 0 | `Write` | buffer `[writable]`, authority `[signer]` | offset `u32` LE, bytes |
| 1 | `Verify` | buffer, key | `|ctx|` (1), `ctx`, signature length `u16` LE, message length `u32` LE |
| 2 | `Close` | buffer `[writable]`, authority `[signer]`, recipient `[writable]` | — |
| 3 | `InitKey` | key `[writable]`, authority `[signer]` | `pk` (1,312) |
| 4 | `PrepareRow` | key `[writable]` | row `r` (1) |
| 5 | `CloseKey` | key `[writable]`, authority `[signer]`, recipient `[writable]` | — |

Two kinds of account, both laid out as lean-svm's upload buffer (`LeanSVM.UploadBuffer`): a magic
`u32` at 0 (zero until claimed), the authority at 8, the payload at 40.

- **The buffer** (magic `MLDB`) holds the signature, then the message. The first `Write` claims
  it for its signer.
- **The key account** (magic `MLDK`, 21,904 bytes) holds a `u64` bitmask of prepared rows, the
  public key, `tr = H(pk, 64)`, and the four rows of `Â` with `NTT(t1[r] · 2^d)` after each, as
  `u32` coefficients. `InitKey` claims it and stores `pk` and `tr`; `PrepareRow r` computes row
  `r` (about 333,000 compute units); `Verify` refuses a key whose four bits are not all set.

Create either account and claim it in the same transaction, so nobody can claim it in between.

Working memory is the program heap: the sponge (448 bytes), the zetas table, `ĉ`, `ẑ`, a row
accumulator, `w1Encode`'s output, `μ`, the hint and a few words, 9,584 bytes of the 32 KiB
Solana maps.

Custom errors (`svm_errors MlDsaError`): `1` invalid signature, `2` write out of bounds, `3`
wrong authority, `4` key not prepared, `5` sampling limit reached while preparing a key (FIPS 204,
Appendix C; probability below 2^−256).

Build with `just program`; deploy and test with `just test-surfnet` ([runbooks](../../runbooks/README.md)).
[`TRUST.md`](TRUST.md) states what a passing verification does and does not establish.
