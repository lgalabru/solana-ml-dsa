import MlDsaProof.Verify

/-!
# The `Verify` instruction

`processVerify_spec` lifts `verify_spec` to the instruction: for a buffer and a key account the
program accepts, a key whose four rows are prepared, and well-formed instruction data
`[|ctx|][ctx][signature length][message length]`, the instruction succeeds exactly when FIPS 204's
`ML-DSA.Verify` accepts the public key, message, signature and context, including a signature of
the wrong length, which both reject.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- A signature of the wrong length is invalid (Algorithm 8's input type; `verifyMu` checks it). -/
theorem verify_wrong_length (pk M sigB ctx : Shake.Bytes) (h : sigB.length ≠ 2420) :
    MlDsa.verify ML_DSA_44 pk M sigB ctx = false := by
  unfold MlDsa.verify verifyInternal verifyMu
  split
  · rfl
  · rw [ite_pos' (Or.inr (by rw [show ML_DSA_44.sigBytes = 2420 from rfl]; exact h))]

set_option maxHeartbeats 1000000 in
/-- The `Verify` instruction computes `ML-DSA.Verify`. The buffer's payload at `P` holds the
signature then the message; the key account's payload at `K` holds a prepared key. Every pointer
is in account or instruction memory, past the heap (Solana's memory map places both at
`0x400000000` and above). -/
theorem processVerify_spec (s : SvmState) (buffer key programId : UInt64) (args P : LeanSVM.ByteSlice)
    (K : UInt64) (hnd : requireNonDup key Err.invalidAccountData s = .ok () s)
    (hp : UploadBuffer.payload buffer programId BUFFER_MAGIC s = .ok P s)
    (hk : keyPayload key programId s = .ok K s) (hrowsAll : s.readU64 (K + KEY_ROWS) = ROWS_ALL)
    (L : UInt64) (hL : L = (s.readU8 args.ptr).toUInt64)
    (sigLen msgLen : UInt64) (hsigLen : sigLen = (s.readU16 (args.ptr + 1 + L)).toUInt64)
    (hmsgLen : msgLen = (s.readU32 (args.ptr + 1 + L + 2)).toUInt64)
    (hargs1 : 1 ≤ args.len) (hargs2 : args.len = 1 + L + 6) (hfit : sigLen + msgLen ≤ P.len)
    (hK : Far K 21864) (hctx : Far args.ptr 256)
    (hmsg : sigLen = SIG64 → Far (P.ptr + SIG64) msgLen.toNat) (hsig : sigLen = SIG64 → Far P.ptr 2420)
    (A : List (List Poly))
    (hA : expandA ML_DSA_44 ((s.readBytes (K + 8) 1312).take 32) = some A)
    (htr : s.readBytes (K + 1320) 64 = H (s.readBytes (K + 8) 1312) 64)
    (hrows : KeyRows s K (fun i => A[i]!) (tRow (s.readBytes (K + 8) 1312))) :
    ∃ s', processVerify buffer key programId args s =
      if MlDsa.verify ML_DSA_44 (s.readBytes (K + 8) 1312) (s.readBytes (P.ptr + SIG64) msgLen.toNat)
          (s.readBytes P.ptr sigLen.toNat) (s.readBytes (args.ptr + 1) L.toNat)
      then .ok () s' else .err MlDsaError.invalidSignature.err s' := by
  have r0 : (s.readU64 K == ROWS_ALL) = true := by
    rw [show K = K + KEY_ROWS from (UInt64.add_zero K).symm, hrowsAll]; rfl
  have r1 : (args.len >= 1) = true := by simpa using hargs1
  have r2 : (args.len == 1 + L + 6) = true := by simpa using hargs2
  have r3 : (sigLen + msgLen <= P.len) = true := by simpa using hfit
  have eL : (s.readU8 args.ptr).toUInt64 = L := hL.symm
  have esig : (s.readU16 (args.ptr + 1 + L)).toUInt64 = sigLen := hsigLen.symm
  have emsg : (s.readU32 (args.ptr + 1 + L + 2)).toUInt64 = msgLen := hmsgLen.symm
  by_cases hs : sigLen = SIG64
  · have hL' : (s.readU8 args.ptr).toNat = L.toNat := by rw [hL]; simp
    obtain ⟨s', hv⟩ := verify_spec s K args.ptr (P.ptr + SIG64) msgLen P.ptr hK hctx (hmsg hs) (hsig hs)
      A hA htr hrows
    refine ⟨s', ?_⟩
    have r3' : decide (SIG64 + msgLen ≤ P.len) = true := by rw [← hs]; simpa using hfit
    simp only [processVerify, Bind.bind, SolanaM.bind, hnd, hp, hk, SolanaM.require, r0, r1, r2,
      SolanaM.pure, loadU8, rawLoadU8, loadU16, rawLoadU16, loadU32, rawLoadU32, loadU64, rawLoadU64,
      UInt64.add_zero, eL, esig, emsg, hs, beq_self_eq_true, ↓reduceIte, decide_true, r3']
    rw [hv, hL', show SIG64.toNat = 2420 from rfl]
  · refine ⟨s, ?_⟩
    have r4 : (sigLen == SIG64) = false := by simpa using hs
    rw [verify_wrong_length _ _ _ _ (by
      rw [readBytes_len]; intro h; exact hs (UInt64.toNat_inj.mp (by rw [h]; rfl)))]
    simp only [processVerify, Bind.bind, SolanaM.bind, hnd, hp, hk, SolanaM.require, r0, r1, r2,
      SolanaM.pure, loadU8, rawLoadU8, loadU16, rawLoadU16, loadU32, rawLoadU32, loadU64, rawLoadU64,
      UInt64.add_zero, eL, esig, emsg, r3, r4, ↓reduceIte, Bool.false_eq_true, SolanaM.fail, decide_true]

/-- info: 'MlDsaProof.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'MlDsaProof.processVerify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms processVerify_spec

end MlDsaProof
