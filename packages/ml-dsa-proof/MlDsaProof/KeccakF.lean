import MlDsaProof.Round

/-!
# Keccak-f[1600]

`Keccak.keccakF` calls `Keccak.round` 24 times with literal round constants; FIPS 202's
`keccakF` folds `Rnd` over `i_r = 0 … 23` with constants from the `rc` LFSR. `rc_<k>` pins each
literal to `Shake.roundConstant k` in the kernel, and `keccakF_spec` chains the 24 rounds.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

theorem rc_0 : Shake.roundConstant 0 = 0x0000000000000001 := by decide +kernel
theorem rc_1 : Shake.roundConstant 1 = 0x0000000000008082 := by decide +kernel
theorem rc_2 : Shake.roundConstant 2 = 0x800000000000808A := by decide +kernel
theorem rc_3 : Shake.roundConstant 3 = 0x8000000080008000 := by decide +kernel
theorem rc_4 : Shake.roundConstant 4 = 0x000000000000808B := by decide +kernel
theorem rc_5 : Shake.roundConstant 5 = 0x0000000080000001 := by decide +kernel
theorem rc_6 : Shake.roundConstant 6 = 0x8000000080008081 := by decide +kernel
theorem rc_7 : Shake.roundConstant 7 = 0x8000000000008009 := by decide +kernel
theorem rc_8 : Shake.roundConstant 8 = 0x000000000000008A := by decide +kernel
theorem rc_9 : Shake.roundConstant 9 = 0x0000000000000088 := by decide +kernel
theorem rc_10 : Shake.roundConstant 10 = 0x0000000080008009 := by decide +kernel
theorem rc_11 : Shake.roundConstant 11 = 0x000000008000000A := by decide +kernel
theorem rc_12 : Shake.roundConstant 12 = 0x000000008000808B := by decide +kernel
theorem rc_13 : Shake.roundConstant 13 = 0x800000000000008B := by decide +kernel
theorem rc_14 : Shake.roundConstant 14 = 0x8000000000008089 := by decide +kernel
theorem rc_15 : Shake.roundConstant 15 = 0x8000000000008003 := by decide +kernel
theorem rc_16 : Shake.roundConstant 16 = 0x8000000000008002 := by decide +kernel
theorem rc_17 : Shake.roundConstant 17 = 0x8000000000000080 := by decide +kernel
theorem rc_18 : Shake.roundConstant 18 = 0x000000000000800A := by decide +kernel
theorem rc_19 : Shake.roundConstant 19 = 0x800000008000000A := by decide +kernel
theorem rc_20 : Shake.roundConstant 20 = 0x8000000080008081 := by decide +kernel
theorem rc_21 : Shake.roundConstant 21 = 0x8000000000008080 := by decide +kernel
theorem rc_22 : Shake.roundConstant 22 = 0x0000000080000001 := by decide +kernel
theorem rc_23 : Shake.roundConstant 23 = 0x8000000080008008 := by decide +kernel

theorem round_size (A : Array UInt64) (ir : Nat) : (Shake.round A ir).size = 25 := by
  simp [Shake.round, Shake.iota, Shake.chi, Array.set!]

theorem lanesOf_size (s : SvmState) : (lanesOf s).size = 25 := by simp [lanesOf]

/-- `round_spec` with the lanes as one array and the constant given as any literal equal to it. -/
theorem round_step (s : SvmState) (ir : Nat) (rc : UInt64) (hrc : Shake.roundConstant ir = rc) :
    ∃ s', Keccak.round SP rc s = .ok () s' ∧ lanesOf s' = Shake.round (lanesOf s) ir ∧
      view s' 50 = view s 50 ∧ SpongeFrame s s' := by
  obtain ⟨s', e, hl, hp, hf⟩ := round_spec s ir
  rw [hrc] at e
  refine ⟨s', e, ?_, hp, hf⟩
  apply Array.ext
  · rw [lanesOf_size, round_size]
  · intro i h1 _
    rw [lanesOf_size] at h1
    have := hl i h1
    rw [← lanesOf_get s' i h1] at this
    simp only [getElem!_def] at this
    rw [Array.getElem?_eq_getElem (by rw [lanesOf_size]; exact h1),
      Array.getElem?_eq_getElem (by rw [round_size]; exact h1)] at this
    exact this

theorem keccakF_unfold (A : Array UInt64) : Shake.keccakF A =
    Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (Shake.round (A) 0) 1) 2) 3) 4) 5) 6) 7) 8) 9) 10) 11) 12) 13) 14) 15) 16) 17) 18) 19) 20) 21) 22) 23 := rfl

/-- `Keccak.keccakF` computes `Keccak-f[1600]` (FIPS 202, Algorithm 7) on the lanes at `SP`. -/
theorem keccakF_spec (s : SvmState) :
    ∃ s', Keccak.keccakF SP s = .ok () s' ∧ lanesOf s' = Shake.keccakF (lanesOf s) ∧
      view s' 50 = view s 50 ∧ SpongeFrame s s' := by
  simp only [Keccak.keccakF]
  obtain ⟨s1, e1, l1, p1, f1⟩ := round_step s 0 0x0000000000000001 rc_0
  rw [bind_ok e1]
  obtain ⟨s2, e2, l2, p2, f2⟩ := round_step s1 1 0x0000000000008082 rc_1
  rw [bind_ok e2]
  obtain ⟨s3, e3, l3, p3, f3⟩ := round_step s2 2 0x800000000000808A rc_2
  rw [bind_ok e3]
  obtain ⟨s4, e4, l4, p4, f4⟩ := round_step s3 3 0x8000000080008000 rc_3
  rw [bind_ok e4]
  obtain ⟨s5, e5, l5, p5, f5⟩ := round_step s4 4 0x000000000000808B rc_4
  rw [bind_ok e5]
  obtain ⟨s6, e6, l6, p6, f6⟩ := round_step s5 5 0x0000000080000001 rc_5
  rw [bind_ok e6]
  obtain ⟨s7, e7, l7, p7, f7⟩ := round_step s6 6 0x8000000080008081 rc_6
  rw [bind_ok e7]
  obtain ⟨s8, e8, l8, p8, f8⟩ := round_step s7 7 0x8000000000008009 rc_7
  rw [bind_ok e8]
  obtain ⟨s9, e9, l9, p9, f9⟩ := round_step s8 8 0x000000000000008A rc_8
  rw [bind_ok e9]
  obtain ⟨s10, e10, l10, p10, f10⟩ := round_step s9 9 0x0000000000000088 rc_9
  rw [bind_ok e10]
  obtain ⟨s11, e11, l11, p11, f11⟩ := round_step s10 10 0x0000000080008009 rc_10
  rw [bind_ok e11]
  obtain ⟨s12, e12, l12, p12, f12⟩ := round_step s11 11 0x000000008000000A rc_11
  rw [bind_ok e12]
  obtain ⟨s13, e13, l13, p13, f13⟩ := round_step s12 12 0x000000008000808B rc_12
  rw [bind_ok e13]
  obtain ⟨s14, e14, l14, p14, f14⟩ := round_step s13 13 0x800000000000008B rc_13
  rw [bind_ok e14]
  obtain ⟨s15, e15, l15, p15, f15⟩ := round_step s14 14 0x8000000000008089 rc_14
  rw [bind_ok e15]
  obtain ⟨s16, e16, l16, p16, f16⟩ := round_step s15 15 0x8000000000008003 rc_15
  rw [bind_ok e16]
  obtain ⟨s17, e17, l17, p17, f17⟩ := round_step s16 16 0x8000000000008002 rc_16
  rw [bind_ok e17]
  obtain ⟨s18, e18, l18, p18, f18⟩ := round_step s17 17 0x8000000000000080 rc_17
  rw [bind_ok e18]
  obtain ⟨s19, e19, l19, p19, f19⟩ := round_step s18 18 0x000000000000800A rc_18
  rw [bind_ok e19]
  obtain ⟨s20, e20, l20, p20, f20⟩ := round_step s19 19 0x800000008000000A rc_19
  rw [bind_ok e20]
  obtain ⟨s21, e21, l21, p21, f21⟩ := round_step s20 20 0x8000000080008081 rc_20
  rw [bind_ok e21]
  obtain ⟨s22, e22, l22, p22, f22⟩ := round_step s21 21 0x8000000000008080 rc_21
  rw [bind_ok e22]
  obtain ⟨s23, e23, l23, p23, f23⟩ := round_step s22 22 0x0000000080000001 rc_22
  rw [bind_ok e23]
  obtain ⟨s24, e24, l24, p24, f24⟩ := round_step s23 23 0x8000000080008008 rc_23
  refine ⟨s24, e24, ?_, ?_, (((((((((((((((((((((((f1.trans f2).trans f3).trans f4).trans f5).trans f6).trans f7).trans f8).trans f9).trans f10).trans f11).trans f12).trans f13).trans f14).trans f15).trans f16).trans f17).trans f18).trans f19).trans f20).trans f21).trans f22).trans f23).trans f24)⟩
  · rw [keccakF_unfold, l24, l23, l22, l21, l20, l19, l18, l17, l16, l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  · rw [p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1]

end MlDsaProof
