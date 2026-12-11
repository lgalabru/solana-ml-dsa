import MlDsaProof.Ntt

/-!
# One row of `Â ∘ ẑ − ĉ ∘ t̂`

`accumulate` computes Algorithm 8, line 9, for row `i`, before `NTT⁻¹`: coefficient by coefficient,
the four products `Â[i][s] ∘ ẑ[s]` summed, minus `ĉ ∘ t̂[i]`, modulo `q`. The specification reduces
after each product and each sum; the program reduces the sum once. Both are the same residue.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

theorem addNtt_get (a b : Poly) (j : Nat) (h : j < 256) : (addNtt a b)[j]! = (a[j]! + b[j]!) % q :=
  getElem!_map_range _ _ _ h
theorem mulNtt_get (a b : Poly) (j : Nat) (h : j < 256) : (mulNtt a b)[j]! = a[j]! * b[j]! % q :=
  getElem!_map_range _ _ _ h
theorem subNtt_get (a b : Poly) (j : Nat) (h : j < 256) :
    (subNtt a b)[j]! = (a[j]! + q - b[j]!) % q :=
  getElem!_map_range _ _ _ h

/-- The row the specification computes, before `NTT⁻¹`. -/
def rowSpec (Ai Zs : List Poly) (C T : Poly) : Poly :=
  subNtt ((List.range 4).foldl (fun acc t => addNtt acc (mulNtt Ai[t]! Zs[t]!)) (Array.replicate n 0))
    (mulNtt C T)

/-- Coefficient `j` of the row: the program's single reduction. -/
theorem rowSpec_get (Ai Zs : List Poly) (C T : Poly) (j : Nat) (h : j < 256) :
    (rowSpec Ai Zs C T)[j]! =
      ((Ai[0]![j]! * Zs[0]![j]! + Ai[1]![j]! * Zs[1]![j]! + Ai[2]![j]! * Zs[2]![j]! +
        Ai[3]![j]! * Zs[3]![j]!) % q + q - C[j]! * T[j]! % q) % q := by
  unfold rowSpec
  rw [subNtt_get _ _ _ h, mulNtt_get _ _ _ h]
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl, addNtt_get _ _ _ h,
    mulNtt_get _ _ _ h]
  rw [show (Array.replicate n 0 : Poly)[j]! = 0 by simp [show j < n from h]]
  generalize Ai[0]![j]! * Zs[0]![j]! = x0
  generalize Ai[1]![j]! * Zs[1]![j]! = x1
  generalize Ai[2]![j]! * Zs[2]![j]! = x2
  generalize Ai[3]![j]! * Zs[3]![j]! = x3
  generalize C[j]! * T[j]! % q = y
  rw [show q = 8380417 from rfl]
  omega

/-- A coefficient load at `p + (c + 4j)`, for a polynomial at `p + c`. -/
theorem readU32_coeff (s : SvmState) (p : UInt64) (c : Nat) (j : UInt64) (hj : j.toNat < 256) :
    (s.readU32 (p + ((OfNat.ofNat c : UInt64) + 4 * j))).toNat = coeff s (p + c.toUInt64) j.toNat := by
  unfold coeff
  congr 2
  rw [four_mul_eq j (by omega), ← UInt64.add_assoc]; rfl

theorem readU32_coeff0 (s : SvmState) (p : UInt64) (j : UInt64) (hj : j.toNat < 256) :
    (s.readU32 (p + 4 * j)).toNat = coeff s p j.toNat := by
  unfold coeff; rw [four_mul_eq j (by omega)]

theorem mul_toNat_small (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (a.toUInt64 * b.toUInt64).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; simp only [UInt32.toNat_toUInt64]
  apply Nat.mod_eq_of_lt
  have := Nat.mul_lt_mul'' ha hb
  rw [show q = 8380417 from rfl] at this
  omega

theorem toUInt64_toNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64]; omega

theorem Outside.trans {a : UInt64} {n : Nat} {s1 s2 s3 : SvmState} (h12 : Outside a n s1 s2)
    (h23 : Outside a n s2 s3) : Outside a n s1 s3 := fun x hx => (h23 x hx).trans (h12 x hx)

/-- A polynomial clear of `[a, a + m)` survives changes inside it. -/
theorem coeff_outside {a p : UInt64} {m : Nat} {s s' : SvmState} (h : Outside a m s s')
    (hp : p.toNat + 1024 ≤ 2 ^ 64) (hd : p.toNat + 1024 ≤ a.toNat ∨ a.toNat + m ≤ p.toNat)
    (j : Nat) (hj : j < 256) : coeff s' p j = coeff s p j :=
  coeff_congr hp (fun x h1 h2 => h x (by omega)) j hj

/-- The inputs of `accumulate` for row `row` (account data, past the heap): `Â[i][·]`, `t̂[i]`
at `row`, `ẑ` at `Heap.Z_HAT`, `ĉ` at `Heap.C_HAT`, all reduced. -/
structure AccInputs (s : SvmState) (row : UInt64) (Ai Zs : List Poly) (C T : Poly) : Prop where
  a : ∀ t, t < 4 → PolyIs s (row + (1024 * t).toUInt64) Ai[t]! ∧ Reduced Ai[t]!
  z : ∀ t, t < 4 → PolyIs s (Heap.Z_HAT + (1024 * t).toUInt64) Zs[t]! ∧ Reduced Zs[t]!
  c : PolyIs s Heap.C_HAT C ∧ Reduced C
  t : PolyIs s (row + (4096 : Nat).toUInt64) T ∧ Reduced T

theorem AccInputs.frame {s s' : SvmState} {row : UInt64} {Ai Zs : List Poly} {C T : Poly} {m : Nat}
    (h : AccInputs s row Ai Zs C T) (hrow : Heap.END.toNat ≤ row.toNat)
    (hrow2 : row.toNat + 5120 ≤ 2 ^ 64) (hm : m ≤ 1792) (hf : Outside Heap.ACC m s s') :
    AccInputs s' row Ai Zs C T := by
  have hA : Heap.ACC.toNat = 12884907520 := by decide
  have hE : Heap.END.toNat = 12884910448 := by decide
  have hZ : Heap.Z_HAT.toNat = 12884903424 := by decide
  have hC : Heap.C_HAT.toNat = 12884902400 := by decide
  have hr : ∀ t : Nat, t ≤ 4 → (row + (1024 * t).toUInt64).toNat = row.toNat + 1024 * t := fun t ht => by
    rw [UInt64.toNat_add, toUInt64_toNat (by omega)]; omega
  have hz : ∀ t : Nat, t < 4 → (Heap.Z_HAT + (1024 * t).toUInt64).toNat = Heap.Z_HAT.toNat + 1024 * t :=
    fun t ht => by rw [UInt64.toNat_add, toUInt64_toNat (by omega), hZ]; omega
  refine ⟨fun t ht => ⟨fun j hj => ?_, (h.a t ht).2⟩, fun t ht => ⟨fun j hj => ?_, (h.z t ht).2⟩,
    ⟨fun j hj => ?_, h.c.2⟩, ⟨fun j hj => ?_, h.t.2⟩⟩
  · rw [coeff_outside hf (by rw [hr t (by omega)]; omega) (by rw [hr t (by omega)]; omega) j hj]
    exact (h.a t ht).1 j hj
  · rw [coeff_outside hf (by rw [hz t ht, hZ]; omega) (by rw [hz t ht, hZ]; omega) j hj]
    exact (h.z t ht).1 j hj
  · rw [coeff_outside hf (by rw [hC]; decide) (by rw [hC, hA]; omega) j hj]; exact h.c.1 j hj
  · have := hr 4 (by decide)
    rw [Nat.mul_comm] at this
    rw [coeff_outside hf (by rw [this]; omega) (by rw [this]; omega) j hj]
    exact h.t.1 j hj

set_option maxHeartbeats 1000000 in
/-- `accumulate` from coefficient `j` on: coefficients `j …` of `Heap.ACC` become the row's, the
earlier ones stay. -/
theorem accumulate_spec (row : UInt64) (hrow : Heap.END.toNat ≤ row.toNat)
    (hrow2 : row.toNat + 5120 ≤ 2 ^ 64) (Ai Zs : List Poly) (C T : Poly) :
    ∀ (m : Nat) (s : SvmState) (j : UInt64), 256 - j.toNat = m → j.toNat ≤ 256 →
      AccInputs s row Ai Zs C T →
      ∃ s', accumulate Heap.ACC row j s = .ok () s' ∧
        (∀ t, j.toNat ≤ t → t < 256 → coeff s' Heap.ACC t = (rowSpec Ai Zs C T)[t]!) ∧
        (∀ t, t < j.toNat → coeff s' Heap.ACC t = coeff s Heap.ACC t) ∧ Outside Heap.ACC 1024 s s' := by
  have hA : Heap.ACC.toNat = 12884907520 := by decide
  intro m
  induction m with
  | zero =>
    intro s j hm hj _
    rw [accumulate, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega)]
    exact ⟨s, rfl, fun t h1 h2 => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro s j hm hj hin
    have hj256 : j.toNat < 256 := by omega
    rw [accumulate, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))]
    simp only [bind_loadU32, bind_storeU32, POLY_BYTES, L,
      UInt64.reduceMul]
    have hrow0 : row + (1024 * 0 : Nat).toUInt64 = row := by simp [Nat.toUInt64]
    have hz0 : Heap.Z_HAT + (1024 * 0 : Nat).toUInt64 = Heap.Z_HAT := by simp [Nat.toUInt64]
    have ga : ∀ t, t < 4 → ∀ c : Nat, c = 1024 * t →
        (s.readU32 (row + ((OfNat.ofNat c : UInt64) + 4 * j))).toNat = Ai[t]![j.toNat]! := by
      intro t ht c hc
      rw [readU32_coeff _ _ _ _ hj256, hc]; exact (hin.a t ht).1 j.toNat hj256
    have gz : ∀ t, t < 4 → ∀ c : Nat, c = 1024 * t →
        (s.readU32 (Heap.Z_HAT + ((OfNat.ofNat c : UInt64) + 4 * j))).toNat = Zs[t]![j.toNat]! := by
      intro t ht c hc
      rw [readU32_coeff _ _ _ _ hj256, hc]; exact (hin.z t ht).1 j.toNat hj256
    have a0 : (s.readU32 (row + 4 * j)).toNat = Ai[0]![j.toNat]! := by
      rw [readU32_coeff0 _ _ _ hj256, ← (hin.a 0 (by decide)).1 j.toNat hj256, hrow0]
    have z0 : (s.readU32 (Heap.Z_HAT + 4 * j)).toNat = Zs[0]![j.toNat]! := by
      rw [readU32_coeff0 _ _ _ hj256, ← (hin.z 0 (by decide)).1 j.toNat hj256, hz0]
    have a1 := ga 1 (by decide) 1024 rfl
    have a2 := ga 2 (by decide) 2048 rfl
    have a3 := ga 3 (by decide) 3072 rfl
    have z1 := gz 1 (by decide) 1024 rfl
    have z2 := gz 2 (by decide) 2048 rfl
    have z3 := gz 3 (by decide) 3072 rfl
    have tt : (s.readU32 (row + ((4096 : UInt64) + 4 * j))).toNat = T[j.toNat]! := by
      rw [readU32_coeff _ _ _ _ hj256]; exact hin.t.1 j.toNat hj256
    have cc : (s.readU32 (Heap.C_HAT + 4 * j)).toNat = C[j.toNat]! := by
      rw [readU32_coeff0 _ _ _ hj256]; exact hin.c.1 j.toNat hj256
    have ba : ∀ t, t < 4 → Ai[t]![j.toNat]! < q := fun t ht => (hin.a t ht).2.2 _ hj256
    have bz : ∀ t, t < 4 → Zs[t]![j.toNat]! < q := fun t ht => (hin.z t ht).2.2 _ hj256
    have bt := hin.t.2.2 _ hj256
    have bc := hin.c.2.2 _ hj256
    clear ga gz
    generalize s.readU32 (row + 4 * j) = x0 at a0 ⊢
    generalize s.readU32 (row + (1024 + 4 * j)) = x1 at a1 ⊢
    generalize s.readU32 (row + (2048 + 4 * j)) = x2 at a2 ⊢
    generalize s.readU32 (row + (3072 + 4 * j)) = x3 at a3 ⊢
    generalize s.readU32 (Heap.Z_HAT + 4 * j) = y0 at z0 ⊢
    generalize s.readU32 (Heap.Z_HAT + (1024 + 4 * j)) = y1 at z1 ⊢
    generalize s.readU32 (Heap.Z_HAT + (2048 + 4 * j)) = y2 at z2 ⊢
    generalize s.readU32 (Heap.Z_HAT + (3072 + 4 * j)) = y3 at z3 ⊢
    generalize s.readU32 (row + (4096 + 4 * j)) = w at tt ⊢
    generalize s.readU32 (Heap.C_HAT + 4 * j) = c at cc ⊢
    have hv : (((x0.toUInt64 * y0.toUInt64 + x1.toUInt64 * y1.toUInt64 + x2.toUInt64 * y2.toUInt64 +
        x3.toUInt64 * y3.toUInt64) % Q + Q - c.toUInt64 * w.toUInt64 % Q) % Q).toUInt32.toNat =
        (rowSpec Ai Zs C T)[j.toNat]! := by
      rw [rowSpec_get _ _ _ _ _ hj256]
      have p0 := mul_toNat_small x0 y0 (by rw [a0]; exact ba 0 (by decide)) (by rw [z0]; exact bz 0 (by decide))
      have p1 := mul_toNat_small x1 y1 (by rw [a1]; exact ba 1 (by decide)) (by rw [z1]; exact bz 1 (by decide))
      have p2 := mul_toNat_small x2 y2 (by rw [a2]; exact ba 2 (by decide)) (by rw [z2]; exact bz 2 (by decide))
      have p3 := mul_toNat_small x3 y3 (by rw [a3]; exact ba 3 (by decide)) (by rw [z3]; exact bz 3 (by decide))
      have pc := mul_toNat_small c w (by rw [cc]; exact bc) (by rw [tt]; exact bt)
      rw [a0, z0] at p0; rw [a1, z1] at p1; rw [a2, z2] at p2; rw [a3, z3] at p3; rw [cc, tt] at pc
      have q0 := Nat.mul_lt_mul'' (ba 0 (by decide)) (bz 0 (by decide))
      have q1 := Nat.mul_lt_mul'' (ba 1 (by decide)) (bz 1 (by decide))
      have q2 := Nat.mul_lt_mul'' (ba 2 (by decide)) (bz 2 (by decide))
      have q3 := Nat.mul_lt_mul'' (ba 3 (by decide)) (bz 3 (by decide))
      generalize Ai[0]![j.toNat]! * Zs[0]![j.toNat]! = m0 at p0 q0 ⊢
      generalize Ai[1]![j.toNat]! * Zs[1]![j.toNat]! = m1 at p1 q1 ⊢
      generalize Ai[2]![j.toNat]! * Zs[2]![j.toNat]! = m2 at p2 q2 ⊢
      generalize Ai[3]![j.toNat]! * Zs[3]![j.toNat]! = m3 at p3 q3 ⊢
      generalize C[j.toNat]! * T[j.toNat]! = mc at pc ⊢
      rw [show q = 8380417 from rfl] at *
      have hQ : Q.toNat = 8380417 := rfl
      rw [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_sub_of_le, UInt64.toNat_add,
        UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mod, hQ,
        p0, p1, p2, p3, pc]
      · omega
      · apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mod, hQ, pc]; omega
    generalize (((x0.toUInt64 * y0.toUInt64 + x1.toUInt64 * y1.toUInt64 + x2.toUInt64 * y2.toUInt64 +
        x3.toUInt64 * y3.toUInt64) % Q + Q - c.toUInt64 * w.toUInt64 % Q) % Q).toUInt32 = v at hv ⊢
    have haddr : Heap.ACC + 4 * j = Heap.ACC + (4 * j.toNat).toUInt64 := by rw [four_mul_eq j (by omega)]
    rw [haddr]
    generalize hs1 : s.writeU32 (Heap.ACC + (4 * j.toNat).toUInt64) v = s1
    have hf1 : Outside Heap.ACC 1024 s s1 := by
      intro x hx; rw [← hs1]
      apply mem_writeU32_outside _ _ _ _ (by rw [UInt64.toNat_add, toUInt64_toNat (by omega), hA]; omega)
      rw [UInt64.toNat_add, toUInt64_toNat (by omega)]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨s', e', hpost, hpre, hf'⟩ := ih s1 (j + 1) (by rw [hj1]; omega) (by rw [hj1]; omega)
      (hin.frame hrow hrow2 (by decide) hf1)
    have hacc : Heap.ACC.toNat + 1024 ≤ 2 ^ 64 := by rw [hA]; decide
    refine ⟨s', e', ?_, ?_, hf1.trans hf'⟩
    · intro t h1 h2
      by_cases htj : t = j.toNat
      · rw [hpre t (by rw [hj1]; omega), ← hs1, coeff_writeU32 _ _ hacc _ _ hj256 h2, ite_pos' htj,
          htj, hv]
      · exact hpost t (by rw [hj1]; omega) h2
    · intro t ht
      rw [hpre t (by rw [hj1]; omega), ← hs1, coeff_writeU32 _ _ hacc _ _ hj256 (by omega),
        ite_neg' (by omega)]

end MlDsaProof
