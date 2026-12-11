import MlDsaProof.Run
import MlDsaProof.Bytes
import MlDsaProof.Round
import MlDsaProof.KeccakF
import MlDsaProof.Stream
import MlDsaProof.SpongeBytes
import MlDsaProof.Absorb
import MlDsaProof.Memset
import MlDsaProof.Sponge
import MlDsaProof.Poly
import MlDsaProof.Ntt
import MlDsaProof.Rej
import MlDsaProof.Ball
import MlDsaProof.Decode
import MlDsaProof.Hint
import MlDsaProof.Accumulate
import MlDsaProof.Responses
import MlDsaProof.Rows
import MlDsaProof.Compare
import MlDsaProof.Keeps
import MlDsaProof.Verify
import MlDsaProof.Instruction
import MlDsaProof.Prepare

/-!
# Proofs that the program computes FIPS 204

`MlDsaProof.Verify.verify_spec` is the result; the modules below it build it step by step, from
one Keccak round to the whole of Algorithm 3. `README.md` maps them.
-/
