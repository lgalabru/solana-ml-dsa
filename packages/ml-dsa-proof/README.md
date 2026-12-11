# ml-dsa-proof

Proofs, checked by Lean's kernel, that the on-chain program (`MlDsaProgram`) computes the FIPS 204
specification (`MlDsa.Spec`). The method and what was learned are in
[RFD 0002](../../docs/rfd/0002-program-equals-specification.md); what the proof rests on is in
the program's [trust boundary](../ml-dsa-program/TRUST.md#what-the-proof-rests-on).

## The theorems

- **`MlDsaProof.processVerify_spec`:** for a buffer and a key account the program accepts, a key
  prepared from `pk` (its rows hold `ExpandA(ρ)` and `NTT(t1 · 2^d)`, its `tr` is `H(pk, 64)`),
  and well-formed instruction data, the `Verify` instruction succeeds exactly when
  `MlDsa.verify ML_DSA_44` accepts the public key, message, signature and context, and otherwise
  fails with `invalidSignature`.
- **`MlDsaProof.verify_spec`:** the same for the verification itself.
- **`MlDsaProof.prepareRow_spec`:** `PrepareRow r` leaves row `r` of `ExpandA(ρ)` and `t̂[r]` in the
  key account, sets bit `r`, and changes nothing else outside the heap; or fails with
  `samplingLimit` exactly when the specification's RejNTTPoly reaches FIPS 204's Appendix C limit.

All depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). A
`#guard_msgs` test fails the build otherwise, and `lake --wfail build` checks everything.

## Modules, bottom up

| Module | Proves |
|---|---|
| `Run` | Running a `do` block one action at a time |
| `Bytes`, `Memset`, `Poly` | Words as bytes, `sol_memset`, polynomials of `u32` coefficients (`PolyIs`) |
| `Round`, `KeccakF` | One Keccak round is FIPS 202's `Rnd`; the 24 rounds are `Keccak-f[1600]` |
| `Stream` | A byte-at-a-time sponge model equals FIPS 202's SHAKE (`squeeze_absorb`) |
| `SpongeBytes`, `Absorb`, `Sponge` | The program's init, absorb, finish and squeeze follow the model |
| `Rej`, `Ball` | RejNTTPoly and SampleInBall (Algorithms 30 and 29), with Appendix C's limits |
| `Ntt` | NTT and NTT⁻¹ (Algorithms 41 and 42), reading the program's read-only zetas table, proved equal to Appendix B's |
| `Decode`, `Hint` | `t1` and `z` unpacking with the norm check; `HintBitUnpack`, `UseHint`, `w1Encode` |
| `Accumulate`, `Responses`, `Rows`, `Compare` | The row arithmetic, the responses, the rows, `c̃ = c̃′` |
| `Keeps` | Regions a step leaves alone, from every kind of frame |
| `Verify`, `Instruction` | `verify` (Algorithms 3 and 8) and the `Verify` instruction |
| `Prepare` | `PrepareRow` and `ExpandA` row by row (Algorithm 32) |
