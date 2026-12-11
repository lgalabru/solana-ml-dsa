import MlDsaProgram.Poly
import MlDsa.Spec
import LeanSVM.Verify

/-!
# The on-chain ML-DSA-44 verifier

A Solana program, compiled to sBPF by lean-svm, that computes `MlDsa.verify ML_DSA_44`
(FIPS 204, Algorithm 3) over bytes in program memory. Each definition names the FIPS 204
algorithm it implements, as `MlDsa.Spec` does.

Verification splits in two. `ExpandA` (Algorithm 32) and `NTT(t1 · 2^d)` depend only on the
public key and cost more than one transaction's compute budget, so they are computed once per
key, one row of `Â` per transaction, into a **key account**; `Verify` reads them from there. A
signature (2,420 bytes) and a message do not fit in a transaction with the rest, so they are
written in chunks into an **upload buffer** (`LeanSVM.UploadBuffer`), verified from there, and
the buffer closed to get its rent back.

| Tag | Instruction | Accounts | Data after the tag |
|---|---|---|---|
| 0 | Write      | buffer `[writable]`, authority `[signer]` | offset `u32` LE, bytes |
| 1 | Verify     | buffer, key | `|ctx|` (1), `ctx`, signature length `u16` LE, message length `u32` LE |
| 2 | Close      | buffer `[writable]`, authority `[signer]`, recipient `[writable]` | — |
| 3 | InitKey    | key `[writable]`, authority `[signer]` | `pk` (1,312) |
| 4 | PrepareRow | key `[writable]` | row `r` (1) |
| 5 | CloseKey   | key `[writable]`, authority `[signer]`, recipient `[writable]` | — |

Both kinds of account are created by the client, owned by this program, and claimed by the
first instruction that writes them: create the account and claim it in one transaction.

Working memory is the program heap (32 KiB at `0x300000000`), laid out in `Heap`.
-/

open LeanSVM MlDsa

namespace MlDsaProgram

/-! ### Sizes

Computed at compile time from `MlDsa.ML_DSA_44`; each `svm_const` also proves `NAME.toNat_eq`,
linking the literal the program uses to the parameter it comes from. -/

svm_const K := ML_DSA_44.k
svm_const L := ML_DSA_44.l
svm_const TAU := ML_DSA_44.tau
svm_const BETA := ML_DSA_44.beta
svm_const GAMMA1 := ML_DSA_44.gamma1
svm_const GAMMA2 := ML_DSA_44.gamma2
svm_const OMEGA := ML_DSA_44.omega
/-- `m = (q − 1)/(2γ2)`, the number of high-bits values. -/
svm_const M := ML_DSA_44.m
svm_const PK64 := ML_DSA_44.pkBytes
svm_const SIG64 := ML_DSA_44.sigBytes
svm_const C_TILDE_BYTES := ML_DSA_44.cTildeBytes
/-- Bytes of one packed `z` polynomial: 256 coefficients of 18 bits. -/
svm_const Z_POLY_BYTES := 32 * ML_DSA_44.zBits
/-- Bytes of one packed `t1` polynomial: 256 coefficients of 10 bits. -/
svm_const T1_POLY_BYTES := 32 * t1Bits
/-- Bytes of one packed `w1` polynomial: 256 coefficients of 6 bits. -/
svm_const W1_POLY_BYTES := 32 * ML_DSA_44.w1Bits
/-- Where the hint starts in a signature: after `c̃` and `z`. -/
svm_const HINT_OFFSET := ML_DSA_44.cTildeBytes + ML_DSA_44.l * 32 * ML_DSA_44.zBits
/-- FIPS 204, Appendix C, Table 3: the minimum allowed limits on `H` output for SampleInBall and
on RejNTTPoly's iterations. -/
svm_const SAMPLE_IN_BALL_BYTES := SAMPLE_IN_BALL_BYTES_MAX
svm_const REJ_NTT_ITERATIONS := REJ_NTT_POLY_BYTES_MAX / 3

-- The bit widths the unpacking below hard-codes.
example : ML_DSA_44.zBits = 18 ∧ t1Bits = 10 ∧ ML_DSA_44.w1Bits = 6 ∧ ML_DSA_44.m = 44 := by decide

/-! ### Errors -/

/-- The program's errors, as clients see them in `Custom(code)`. The codes are part of the
interface: do not renumber. -/
svm_errors MlDsaError where
  /-- The signature does not verify, or has the wrong length. -/
  | invalidSignature = 1
  /-- A write past the end of the buffer's payload. -/
  | writeOutOfBounds = 2
  /-- A write or close by a key that is not the account's authority. -/
  | wrongAuthority = 3
  /-- `Verify` with a key account whose rows are not all prepared. -/
  | keyNotPrepared = 4
  /-- `PrepareRow` reached the Appendix C limit of RejNTTPoly: this key cannot be prepared. -/
  | samplingLimit = 5

/-- The upload buffer's magic: `"MLDB"`. -/
abbrev BUFFER_MAGIC : UInt32 := 0x4d4c4442
/-- The key account's magic: `"MLDK"`. -/
abbrev KEY_MAGIC : UInt32 := 0x4d4c444b

/-! ### The key account

An `UploadBuffer`-shaped account (magic, authority, payload) whose payload is: -/

/-- `u64` bitmask of the prepared rows of `Â`. -/
abbrev KEY_ROWS : UInt64 := 0
/-- The public key. -/
abbrev KEY_PK : UInt64 := 8
/-- `tr = H(pk, 64)` (Algorithm 8, line 6). -/
abbrev KEY_TR : UInt64 := KEY_PK + PK64
/-- Row `r` of the prepared key: `Â[r][0], …, Â[r][ℓ − 1]`, then `NTT(t1[r] · 2^d)`. -/
abbrev KEY_POLYS : UInt64 := KEY_TR + 64
/-- Bytes of one prepared row. -/
abbrev ROW_BYTES : UInt64 := (L + 1) * POLY_BYTES
abbrev KEY_PAYLOAD_BYTES : UInt64 := KEY_POLYS + K * ROW_BYTES
/-- All `k` rows prepared. -/
abbrev ROWS_ALL : UInt64 := (1 <<< K) - 1

example : KEY_PAYLOAD_BYTES = 21864 := by decide

/-! ### Working memory -/

namespace Heap
/-- The program heap Solana maps for every invocation: 32 KiB, zeroed. -/
abbrev BASE : UInt64 := 0x300000000
abbrev SPONGE : Ptr := BASE
abbrev ZETAS : Ptr := BASE + 512
abbrev C_HAT : Ptr := ZETAS + POLY_BYTES
abbrev Z_HAT : Ptr := C_HAT + POLY_BYTES
abbrev ACC : Ptr := Z_HAT + L * POLY_BYTES
/-- `w1Encode(w1′)` (Algorithm 28). -/
abbrev W1 : Ptr := ACC + POLY_BYTES
abbrev MU : Ptr := W1 + K * W1_POLY_BYTES
/-- The hint, one byte per coefficient. -/
abbrev HINT : Ptr := MU + 64
/-- `c̃′`, then SampleInBall's signs and byte count. -/
abbrev C_TILDE : Ptr := HINT + K * 256
abbrev SIGNS : Ptr := C_TILDE + 32
abbrev CONSUMED : Ptr := SIGNS + 8
abbrev END : Ptr := CONSUMED + 8
end Heap

example : Keccak.SPONGE_BYTES ≤ 512 ∧ Heap.END - Heap.BASE ≤ 32768 := by decide

/-! ### Pseudorandom sampling (Section 7.3) -/

/-- The loop of Algorithm 30 with the Appendix C limit: accept three-byte candidates
(Algorithm 14) below `q` until 256 are found, in at most 298 iterations. -/
def rejLoop (S out : Ptr) (j iter : UInt64) : SolanaM Unit := do
  if _h : iter < REJ_NTT_ITERATIONS then
    if j < 256 then
      let b0 ← Keccak.squeezeByte S Keccak.RATE_128
      let b1 ← Keccak.squeezeByte S Keccak.RATE_128
      let b2 ← Keccak.squeezeByte S Keccak.RATE_128
      let z := b0 ||| (b1 <<< 8) ||| ((b2 &&& 127) <<< 16)
      if z < Q then
        storeU32 out (4 * j) z.toUInt32
        rejLoop S out (j + 1) (iter + 1)
      else rejLoop S out j (iter + 1)
    else pure ()
  else SolanaM.require (j == 256) MlDsaError.samplingLimit.err
termination_by REJ_NTT_ITERATIONS.toNat - iter.toNat
decreasing_by all_goals exact LeanSVM.Loop.measure_dec ‹_›

/-- Algorithm 30, `RejNTTPoly(ρ ‖ s ‖ r)`, for `ρ` at `rho`, into `out`. -/
@[noinline] def rejNTTPoly (rho out : Ptr) (s r : UInt64) : SolanaM Unit := do
  let S := Heap.SPONGE
  Keccak.init S
  Keccak.absorb S rho Keccak.RATE_128 32
  Keccak.absorbByte S Keccak.RATE_128 s.toUInt8
  Keccak.absorbByte S Keccak.RATE_128 r.toUInt8
  Keccak.finish S Keccak.RATE_128
  rejLoop S out 0 0

/-- Lines 7 to 10 of Algorithm 29: the next byte `j ≤ i` of `H(c̃)`, counting the bytes read
against the Appendix C limit; the count continues in `Heap.CONSUMED`. -/
def sampleJ (S : Ptr) (i consumed : UInt64) : SolanaM UInt64 := do
  if _h : consumed < SAMPLE_IN_BALL_BYTES then
    let j ← Keccak.squeezeByte S Keccak.RATE_256
    if j > i then sampleJ S i (consumed + 1)
    else
      storeU64 Heap.CONSUMED 0 (consumed + 1)
      pure j
  else SolanaM.fail MlDsaError.invalidSignature.err
termination_by SAMPLE_IN_BALL_BYTES.toNat - consumed.toNat
decreasing_by exact LeanSVM.Loop.measure_dec ‹_›

/-- Lines 6 to 13 of Algorithm 29: the Fisher–Yates steps. `−1` is stored as `q − 1`. -/
svm_for ballLoop (S c : Ptr) (signs : UInt64) from i below (256 : UInt64) do
  let j ← sampleJ S i (← loadU64 Heap.CONSUMED 0)
  storeU32 c (4 * i) (← loadU32 c (4 * j))
  storeU32 c (4 * j) (if (signs >>> (i + TAU - 256)) &&& 1 == 1 then Q - 1 else 1).toUInt32

/-- Algorithm 29, `SampleInBall(c̃)`, into `c`. -/
@[noinline] def sampleInBall (cTilde c : Ptr) : SolanaM Unit := do
  let S := Heap.SPONGE
  Keccak.init S
  Keccak.absorb S cTilde Keccak.RATE_256 C_TILDE_BYTES
  Keccak.finish S Keccak.RATE_256
  Keccak.squeeze S Heap.SIGNS Keccak.RATE_256 8 0
  memset c 0 POLY_BYTES
  storeU64 Heap.CONSUMED 0 8
  ballLoop S c (← loadU64 Heap.SIGNS 0) (256 - TAU)

/-! ### Decoding (Section 7.2) -/

/-- Algorithm 18 for `t1[r]` (10-bit coefficients), scaled by `2^d` (Algorithm 8, line 9). -/
svm_for decodeT1 (src out : Ptr) from i below (256 : UInt64) do
  let bit := 10 * i
  let lo := (← loadU8 src (bit >>> 3)).toUInt64
  let hi := (← loadU8 src ((bit >>> 3) + 1)).toUInt64
  let v := ((lo ||| (hi <<< 8)) >>> (bit &&& 7)) &&& 1023
  storeU32 out (4 * i) (v * TWO_POW_D % Q).toUInt32

/-- Algorithm 19 for `z[s]` (`z = γ1 − v`, `v` an 18-bit field), stored modulo `q`, with the
check `‖z‖∞ < γ1 − β` of Algorithm 8, line 13, which is `β < v < 2γ1 − β`. -/
svm_for decodeZ (src out : Ptr) from i below (256 : UInt64) do
  let bit := 18 * i
  let byte := bit >>> 3
  let b0 := (← loadU8 src byte).toUInt64
  let b1 := (← loadU8 src (byte + 1)).toUInt64
  let b2 := (← loadU8 src (byte + 2)).toUInt64
  let v := ((b0 ||| (b1 <<< 8) ||| (b2 <<< 16)) >>> (bit &&& 7)) &&& 0x3FFFF
  SolanaM.require (BETA < v && v < 2 * GAMMA1 - BETA) MlDsaError.invalidSignature.err
  storeU32 out (4 * i) (if v ≤ GAMMA1 then GAMMA1 - v else Q + GAMMA1 - v).toUInt32

/-- Lines 7 to 14 of Algorithm 21 for one polynomial: positions strictly increase. -/
svm_for hintRowLoop (y row : Ptr) (first stop : UInt64) from idx below stop do
  let pos := (← loadU8 y idx).toUInt64
  if idx > first then
    SolanaM.require ((← loadU8 y (idx - 1)).toUInt64 < pos) MlDsaError.invalidSignature.err
  storeU8 row pos 1

/-- Lines 3 to 15 of Algorithm 21: polynomial `i` takes positions `y[ω + i − 1] … y[ω + i] − 1`. -/
svm_for hintRows (y hint : Ptr) from i below K do
  let first ← if i == 0 then pure 0 else do pure (← loadU8 y (OMEGA + i - 1)).toUInt64
  let stop := (← loadU8 y (OMEGA + i)).toUInt64
  SolanaM.require (first ≤ stop && stop ≤ OMEGA) MlDsaError.invalidSignature.err
  hintRowLoop y (hint + 256 * i) first stop first

/-- Lines 16 to 19 of Algorithm 21: unused position bytes are zero. -/
svm_for hintTail (y : Ptr) from i below OMEGA do
  SolanaM.require ((← loadU8 y i) == 0) MlDsaError.invalidSignature.err

/-- Algorithm 21, `HintBitUnpack(y)`, into one byte per coefficient; a malformed hint fails with
`invalidSignature` (Algorithm 8, line 3). -/
@[noinline] def hintBitUnpack (y hint : Ptr) : SolanaM Unit := do
  memset hint 0 (K * 256)
  hintRows y hint 0
  hintTail y (← loadU8 y (OMEGA + K - 1)).toUInt64

/-! ### High bits and hints (Section 7.4) -/

/-- Algorithm 40, `UseHint(h, r)`, with Algorithm 36, `Decompose(r)`, unfolded for `r < q`:
`r0 = r mod± 2γ2` is positive exactly when `0 < r mod 2γ2 ≤ γ2`, and the wrap
`r − r0 = q − 1` is the high part reaching `m`. -/
@[inline] def useHint (h r : UInt64) : UInt64 :=
  let rem := r % (2 * GAMMA2)
  let high := if rem > GAMMA2 then (r - rem) / (2 * GAMMA2) + 1 else (r - rem) / (2 * GAMMA2)
  let wrap := high == M
  let r1 := if wrap then 0 else high
  if h == 0 then r1
  else if !wrap && rem != 0 && rem ≤ GAMMA2 then (r1 + 1) % M
  else (r1 + M - 1) % M

/-- Algorithm 28 for one polynomial: `UseHint` coefficient by coefficient, four 6-bit values to
three bytes. -/
svm_for w1Row (acc hint out : Ptr) from g below (64 : UInt64) do
  let u0 := useHint (← loadU8 hint (4 * g)).toUInt64 (← loadU32 acc (16 * g)).toUInt64
  let u1 := useHint (← loadU8 hint (4 * g + 1)).toUInt64 (← loadU32 acc (16 * g + 4)).toUInt64
  let u2 := useHint (← loadU8 hint (4 * g + 2)).toUInt64 (← loadU32 acc (16 * g + 8)).toUInt64
  let u3 := useHint (← loadU8 hint (4 * g + 3)).toUInt64 (← loadU32 acc (16 * g + 12)).toUInt64
  let v := u0 ||| (u1 <<< 6) ||| (u2 <<< 12) ||| (u3 <<< 18)
  storeU8 out (3 * g) v.toUInt8
  storeU8 out (3 * g + 1) (v >>> 8).toUInt8
  storeU8 out (3 * g + 2) (v >>> 16).toUInt8

/-! ### Verification (Algorithm 8) -/

/-- Line 9 for row `i`, before `NTT⁻¹`: `Σ_s Â[i][s] ∘ ẑ[s] − ĉ ∘ t̂[i]`. The four products stay
below `4q² < 2^48`, so one reduction covers the sum. -/
svm_for accumulate (acc row : Ptr) from j below (256 : UInt64) do
  let o := 4 * j
  let zHat := Heap.Z_HAT
  let sum :=
    (← loadU32 row o).toUInt64 * (← loadU32 zHat o).toUInt64 +
    (← loadU32 row (POLY_BYTES + o)).toUInt64 * (← loadU32 zHat (POLY_BYTES + o)).toUInt64 +
    (← loadU32 row (2 * POLY_BYTES + o)).toUInt64 * (← loadU32 zHat (2 * POLY_BYTES + o)).toUInt64 +
    (← loadU32 row (3 * POLY_BYTES + o)).toUInt64 * (← loadU32 zHat (3 * POLY_BYTES + o)).toUInt64
  let ct := (← loadU32 Heap.C_HAT o).toUInt64 * (← loadU32 row (L * POLY_BYTES + o)).toUInt64 % Q
  storeU32 acc o ((sum % Q + Q - ct) % Q).toUInt32

/-- Lines 1 and 2 of Algorithm 8 for `z`, and line 9's `NTT(z)`. -/
svm_for responses (sig : Ptr) from s below L do
  let zHat := Heap.Z_HAT + s * POLY_BYTES
  decodeZ (sig + C_TILDE_BYTES + s * Z_POLY_BYTES) zHat 0
  ntt zHat Heap.ZETAS

/-- Lines 9 and 10 of Algorithm 8, and line 12's `w1Encode`, row by row. -/
svm_for rows (key : Ptr) from i below K do
  accumulate Heap.ACC (key + KEY_POLYS + i * ROW_BYTES) 0
  invNtt Heap.ACC Heap.ZETAS
  w1Row Heap.ACC (Heap.HINT + 256 * i) (Heap.W1 + i * W1_POLY_BYTES) 0

/-- Line 13: `c̃ = c̃′`. -/
svm_for compareCTilde (sig : Ptr) from i below C_TILDE_BYTES do
  SolanaM.require ((← loadU8 sig i) == (← loadU8 Heap.C_TILDE i)) MlDsaError.invalidSignature.err

/-- Algorithm 3, `ML-DSA.Verify(pk, M, σ, ctx)`, with Algorithm 8 inlined, for a prepared key
(payload at `key`), `ctx` pointing at its length byte, and a signature of the right length (the
caller checks it). Fails with `invalidSignature` if the signature is not valid. -/
@[noinline] def verify (key ctx msg msgLen sig : Ptr) : SolanaM Unit := do
  let S := Heap.SPONGE
  initZetas Heap.ZETAS
  -- line 7: μ = H(tr ‖ M′, 64), with M′ = 0 ‖ |ctx| ‖ ctx ‖ M (Algorithm 3, line 5)
  Keccak.init S
  Keccak.absorb S (key + KEY_TR) Keccak.RATE_256 64
  Keccak.absorbByte S Keccak.RATE_256 0
  Keccak.absorb S ctx Keccak.RATE_256 (1 + (← loadU8 ctx 0).toUInt64)
  Keccak.absorb S msg Keccak.RATE_256 msgLen
  Keccak.finish S Keccak.RATE_256
  Keccak.squeeze S Heap.MU Keccak.RATE_256 64 0
  -- lines 2 and 3: the hint, then z with its norm check, into the NTT domain
  hintBitUnpack (sig + HINT_OFFSET) Heap.HINT
  responses sig 0
  -- line 8: c = SampleInBall(c̃), then NTT(c)
  sampleInBall sig Heap.C_HAT
  ntt Heap.C_HAT Heap.ZETAS
  -- lines 9 and 10
  rows key 0
  -- line 12: c̃′ = H(μ ‖ w1Encode(w1′), λ/4)
  Keccak.init S
  Keccak.absorb S Heap.MU Keccak.RATE_256 64
  Keccak.absorb S Heap.W1 Keccak.RATE_256 (K * W1_POLY_BYTES)
  Keccak.finish S Keccak.RATE_256
  Keccak.squeeze S Heap.C_TILDE Keccak.RATE_256 C_TILDE_BYTES 0
  compareCTilde sig 0

/-! ### Preparing a key -/

/-- Line 5 of Algorithm 8 for row `r` (Algorithm 32's inner loop), into the key's row. -/
svm_for expandRow (key out : Ptr) (r : UInt64) from s below L do
  rejNTTPoly (key + KEY_PK) (out + s * POLY_BYTES) s r

/-- Row `r` of the prepared key: `Â[r][·]` and `NTT(t1[r] · 2^d)`. -/
@[noinline] def prepareRow (key : Ptr) (r : UInt64) : SolanaM Unit := do
  initZetas Heap.ZETAS
  let out := key + KEY_POLYS + r * ROW_BYTES
  expandRow key out r 0
  let tHat := out + L * POLY_BYTES
  decodeT1 (key + KEY_PK + 32 + r * T1_POLY_BYTES) tHat 0
  ntt tHat Heap.ZETAS
  storeU64 key KEY_ROWS ((← loadU64 key KEY_ROWS) ||| (1 <<< r))

/-! ### Instructions -/

/-- The payload of a claimed key account of the right size. -/
@[inline] def keyPayload (key : AccountView) (programId : Ptr) : SolanaM Ptr := do
  let payload ← UploadBuffer.payload key programId KEY_MAGIC
  SolanaM.require (payload.len == KEY_PAYLOAD_BYTES) Err.invalidAccountData
  pure payload.ptr

/-- `InitKey`: claim a fresh key account for `authority` and store `pk` and `tr = H(pk, 64)`. -/
def processInitKey (key authority : AccountView) (programId : Ptr) (args : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  requireNonDup authority
  requireWritable key
  requireSigner authority
  requireKeyEq (AccountView.ownerPtr key) programId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen key) == UploadBuffer.PAYLOAD_OFFSET + KEY_PAYLOAD_BYTES)
    Err.invalidAccountData
  SolanaM.require (args.len == PK64) Err.invalidInstructionData
  let header := AccountView.dataPtr key
  SolanaM.require ((← loadU32 header UploadBuffer.MAGIC_OFFSET) == 0) Err.accountAlreadyInitialized
  storeU32 header UploadBuffer.MAGIC_OFFSET KEY_MAGIC
  pubkeyCopy (header + UploadBuffer.AUTHORITY_OFFSET) (AccountView.keyPtr authority)
  let payload := header + UploadBuffer.PAYLOAD_OFFSET
  storeU64 payload KEY_ROWS 0
  memcpy (payload + KEY_PK) args.ptr PK64
  -- Algorithm 8, line 6
  let S := Heap.SPONGE
  Keccak.init S
  Keccak.absorb S args.ptr Keccak.RATE_256 PK64
  Keccak.finish S Keccak.RATE_256
  Keccak.squeeze S (payload + KEY_TR) Keccak.RATE_256 64 0

/-- `PrepareRow`: compute row `r` of the key. Anyone may: the row depends only on `pk`. -/
def processPrepareRow (key : AccountView) (programId : Ptr) (args : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  requireWritable key
  let payload ← keyPayload key programId
  SolanaM.require (args.len == 1) Err.invalidInstructionData
  let r := (← loadU8 args.ptr 0).toUInt64
  SolanaM.require (r < K) Err.invalidInstructionData
  prepareRow payload r

/-- `Verify`: succeed only if the buffer's payload holds a valid signature, then the message,
under the prepared key. `args = [|ctx|][ctx][signature length u16][message length u32]`. -/
def processVerify (buffer key : AccountView) (programId : Ptr) (args : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  requireNonDup key
  let payload ← UploadBuffer.payload buffer programId BUFFER_MAGIC
  let keyData ← keyPayload key programId
  SolanaM.require ((← loadU64 keyData KEY_ROWS) == ROWS_ALL) MlDsaError.keyNotPrepared.err
  SolanaM.require (args.len >= 1) Err.invalidInstructionData
  let ctx := args.ptr
  let ctxLen := (← loadU8 ctx 0).toUInt64
  SolanaM.require (args.len == 1 + ctxLen + 6) Err.invalidInstructionData
  let sigLen := (← loadU16 (ctx + 1 + ctxLen) 0).toUInt64
  let msgLen := (← loadU32 (ctx + 1 + ctxLen) 2).toUInt64
  SolanaM.require (sigLen + msgLen <= payload.len) Err.invalidInstructionData
  -- a signature of the wrong length is invalid
  SolanaM.require (sigLen == SIG64) MlDsaError.invalidSignature.err
  verify keyData ctx (payload.ptr + SIG64) msgLen payload.ptr

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  let args : LeanSVM.ByteSlice := { ptr := ix.ptr + 1, len := ix.len - 1 }
  if tag == 0 then
    let (buffer, authority, _, programId) ← Input.parse2 input
    UploadBuffer.write buffer authority programId args BUFFER_MAGIC
      MlDsaError.writeOutOfBounds.err MlDsaError.wrongAuthority.err
  else if tag == 1 then
    let (buffer, key, _, programId) ← Input.parse2 input
    processVerify buffer key programId args
  else if tag == 2 then
    let (buffer, authority, recipient, _, programId) ← Input.parse3 input
    UploadBuffer.close buffer authority recipient programId BUFFER_MAGIC
      MlDsaError.wrongAuthority.err
  else if tag == 3 then
    let (key, authority, _, programId) ← Input.parse2 input
    processInitKey key authority programId args
  else if tag == 4 then
    let (key, _, programId) ← Input.parse1 input
    processPrepareRow key programId args
  else if tag == 5 then
    let (key, authority, recipient, _, programId) ← Input.parse3 input
    UploadBuffer.close key authority recipient programId KEY_MAGIC MlDsaError.wrongAuthority.err
  else
    SolanaM.fail Err.invalidInstructionData

end MlDsaProgram
