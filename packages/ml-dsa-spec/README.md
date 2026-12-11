# ml-dsa-spec

The FIPS 204 verification algorithms in Lean, over bytes: the specification the on-chain program
is held to.

| Module | What |
|---|---|
| `MlDsa.Params` | The ML-DSA-44, ML-DSA-65 and ML-DSA-87 parameter sets and derived lengths |
| `MlDsa.Shake` | SHAKE128 and SHAKE256 (FIPS 202): Keccak-f[1600] and the sponge |
| `MlDsa.Spec` | `verify` (Algorithm 3), `verifyInternal` (Algorithm 8), `verifyMu` (Algorithm 8 given μ) and everything they use |
| `MlDsaTest.Acvp` | Runs all three against NIST's ACVP vectors (`lake exe ml-dsa-acvp`) |

[`source-notes/fips-204.md`](source-notes/fips-204.md) maps each definition to its section or
algorithm and records where the transcription differs from the pseudocode in form.

Imports: Lean core only, so the specification does not depend on the program or on lean-svm.
