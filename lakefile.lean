import Lake
open Lake DSL

/-!
## solana-ml-dsa

ML-DSA (FIPS 204) signature verification on Solana. One package, one build directory; each
library's sources live under `packages/`:

* `ml-dsa-spec`: the FIPS 204 verification algorithms over bytes, and their ACVP tests.
* `ml-dsa-program`: the on-chain program, compiled to sBPF by lean-svm.
* `ml-dsa-proof`: proofs that the program computes the specification.

lean-svm is the `lgalabru` fork, checked out next to this repository during development.
-/

package «solana-ml-dsa» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
  testDriver := "ml-dsa-acvp"

require «lean-svm» from "../lgalabru"

@[default_target]
lean_lib MlDsa where
  srcDir := "packages/ml-dsa-spec"
  roots := #[`MlDsa]
  globs := #[.andSubmodules `MlDsa]

lean_lib MlDsaTest where
  srcDir := "packages/ml-dsa-spec"
  roots := #[`MlDsaTest]
  globs := #[.andSubmodules `MlDsaTest]

@[default_target]
lean_lib MlDsaProgram where
  srcDir := "packages/ml-dsa-program"
  roots := #[`MlDsaProgram]
  globs := #[.andSubmodules `MlDsaProgram]

@[default_target]
lean_lib MlDsaProof where
  srcDir := "packages/ml-dsa-proof"
  roots := #[`MlDsaProof]
  globs := #[.andSubmodules `MlDsaProof]

/-- Runs the specification against NIST's ACVP vectors: `lake exe ml-dsa-acvp [vectors.json]`. -/
@[default_target]
lean_exe «ml-dsa-acvp» where
  srcDir := "packages/ml-dsa-spec"
  root := `MlDsaTest.Acvp
