import MlDsaProof.Run

/-!
# `memset`

`sol_memset` as lean-svm models it: the bytes `dst … dst + len − 1` take the value, every other
byte keeps its own.
-/

open LeanSVM

namespace MlDsaProof

theorem memset_loop_mem (dst val len : UInt64) (hnw : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∀ (i : Nat) (st : SvmState) (x : UInt64), i ≤ len.toNat →
      (sysMemset.loop dst val len i st).mem x =
        if dst.toNat + (len.toNat - i) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then val.toUInt8
        else st.mem x := by
  intro i
  induction i with
  | zero =>
    intro st x _
    simp only [sysMemset.loop]
    rw [ite_neg' (by omega)]
  | succ n ih =>
    intro st x hi
    simp only [sysMemset.loop]
    rw [ih _ x (by omega)]
    have hoff : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    by_cases hx : x = dst + (len.toNat - (n + 1)).toUInt64
    · subst hx
      rw [hoff, ite_neg' (by omega), ite_pos' (by omega)]
      simp [SvmState.writeU8]
    · have hx' : x.toNat ≠ dst.toNat + (len.toNat - (n + 1)) := by
        intro h; apply hx; apply UInt64.toNat_inj.mp; rw [hoff, h]
      unfold SvmState.writeU8
      simp only [show (x == dst + (len.toNat - (n + 1)).toUInt64) = false by simpa using hx]
      by_cases hin : dst.toNat + (len.toNat - n) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
      · rw [ite_pos' hin, ite_pos' (by omega)]
      · rw [ite_neg' hin]
        by_cases hin' : dst.toNat + (len.toNat - (n + 1)) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
        · exfalso; omega
        · rw [ite_neg' hin']; rfl

/-- `memset` sets exactly the bytes `dst … dst + len − 1`. -/
theorem memset_run (dst val len : UInt64) (s : SvmState) (hnw : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∃ s', memset dst val len s = .ok () s' ∧ ∀ x : UInt64,
      s'.mem x = if dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then val.toUInt8
        else s.mem x := by
  refine ⟨_, rfl, fun x => ?_⟩
  rw [memset_loop_mem dst val len hnw _ _ x (Nat.le_refl _), Nat.sub_self, Nat.add_zero]

end MlDsaProof
