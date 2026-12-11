import MlDsaProof.Rows
import MlDsaProof.Rej

/-!
# Comparing `c̃` and cutting the signature

`compareCTilde` checks `c̃ = c̃′` (Algorithm 8, line 13) byte by byte. `sigDecode` (Algorithm 27)
cuts the signature into `c̃`, the four response encodings and the hint: as memory reads, those
are the reads at the matching offsets.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

theorem readBytes_succ' (s : SvmState) (a : UInt64) (n : Nat) :
    s.readBytes a (n + 1) = s.mem a :: s.readBytes (a + 1) n := rfl

set_option maxHeartbeats 1000000 in
/-- `compareCTilde` from byte `i`: success exactly when the rest of `c̃` equals the rest of `c̃′`. -/
theorem compare_loop (sig : UInt64) :
    ∀ (m : Nat) (s : SvmState) (i : UInt64), 32 - i.toNat = m → i.toNat ≤ 32 →
      compareCTilde sig i s =
        if s.readBytes (sig + i) m = s.readBytes (Heap.C_TILDE + i) m then .ok () s
        else .err MlDsaError.invalidSignature.err s := by
  intro m
  induction m with
  | zero =>
    intro s i hm hi
    rw [compareCTilde, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp [C_TILDE_BYTES] at this; omega)]
    rfl
  | succ m ih =>
    intro s i hm hi
    rw [compareCTilde, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp [C_TILDE_BYTES]; omega)),
      bind_loadU8, bind_loadU8]
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [readBytes_succ', readBytes_succ', show sig + i + 1 = sig + (i + 1) from UInt64.add_assoc _ _ _,
      show Heap.C_TILDE + i + 1 = Heap.C_TILDE + (i + 1) from UInt64.add_assoc _ _ _]
    by_cases he : s.readU8 (sig + i) = s.readU8 (Heap.C_TILDE + i)
    · rw [show (s.readU8 (sig + i) == s.readU8 (Heap.C_TILDE + i)) = true by simp [he],
        bind_ok (require_true _ s), ih s (i + 1) (by rw [hi1]; omega) (by rw [hi1]; omega)]
      have he' : s.mem (sig + i) = s.mem (Heap.C_TILDE + i) := he
      simp only [he', List.cons.injEq, true_and]
    · rw [show (s.readU8 (sig + i) == s.readU8 (Heap.C_TILDE + i)) = false by simp [he],
        bind_err (require_false _ s)]
      have he' : ¬ s.mem (sig + i) = s.mem (Heap.C_TILDE + i) := he
      simp [he']

/-! ### The signature's parts -/

theorem readBytes_len (s : SvmState) (a : UInt64) (n : Nat) : (s.readBytes a n).length = n := by
  induction n generalizing a <;> simp [SvmState.readBytes, *]

theorem readBytes_take' (s : SvmState) (a : UInt64) (m n : Nat) (h : m ≤ n) :
    (s.readBytes a n).take m = s.readBytes a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_add, List.take_left' (readBytes_len _ _ _)]

theorem readBytes_drop' (s : SvmState) (a : UInt64) (m n : Nat) (h : m ≤ n) :
    (s.readBytes a n).drop m = s.readBytes (a + m.toUInt64) (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_add, List.drop_left' (readBytes_len _ _ _), Nat.add_sub_cancel_left]

end MlDsaProof
