import MlDsaProof.Responses
import MlDsaProof.Hint

/-!
# The rows: `w1′ = UseHint(h, w′)`, encoded

`rows` computes Algorithm 8, lines 9 and 10, and line 12's `w1Encode`, one row of `Â` at a time:
the row of `Â ∘ ẑ − ĉ ∘ t̂` (`accumulate`), its `NTT⁻¹`, then `UseHint` and packing into
`Heap.W1`. Only `Heap.ACC` and `Heap.W1` change.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- Row `i` of the prepared key: its `ℓ + 1` polynomials start at `key + 1384 + 5120 i`. -/
def rowPtr (key : UInt64) (i : Nat) : UInt64 := key + (1384 + 5120 * i).toUInt64

/-- The prepared rows hold `Â[i][·]` and `t̂[i]`, all reduced. -/
def KeyRows (s : SvmState) (key : UInt64) (Arow : Nat → List Poly) (Trow : Nat → Poly) : Prop :=
  ∀ i, i < 4 →
    (∀ t, t < 4 → PolyIs s (rowPtr key i + (1024 * t).toUInt64) (Arow i)[t]! ∧ Reduced (Arow i)[t]!) ∧
    PolyIs s (rowPtr key i + (4096 : Nat).toUInt64) (Trow i) ∧ Reduced (Trow i)

/-- The bytes `w1Encode` writes for row `i`. -/
def rowBytes (H : Array (Array Bool)) (Arow : Nat → List Poly) (Trow : Nat → Poly) (Zs : List Poly)
    (C : Poly) (i : Nat) : List UInt8 :=
  simpleBitPack ((List.range n).toArray.map fun j =>
    MlDsa.useHint ML_DSA_44 H[i]![j]! (invNtt (rowSpec (Arow i) Zs C (Trow i)))[j]!) (ML_DSA_44.m - 1)

theorem rowSpec_reduced (Ai Zs : List Poly) (C T : Poly) : Reduced (rowSpec Ai Zs C T) := by
  refine ⟨by simp [rowSpec, subNtt], fun j hj => ?_⟩
  rw [rowSpec_get _ _ _ _ _ hj]
  exact Nat.mod_lt _ (by decide)

/-- What `rows` reads, all in the starting state. -/
structure RowInputs (s : SvmState) (key : UInt64) (Arow : Nat → List Poly) (Trow : Nat → Poly)
    (Zs : List Poly) (C : Poly) (H : Array (Array Bool)) : Prop where
  key : KeyRows s key Arow Trow
  z : ∀ t, t < 4 → PolyIs s (Heap.Z_HAT + (1024 * t).toUInt64) Zs[t]! ∧ Reduced Zs[t]!
  c : PolyIs s Heap.C_HAT C ∧ Reduced C
  zetas : ZetasIs s Heap.ZETAS
  hint : HintIs s Heap.HINT H

theorem toUInt64_add (a b : Nat) : (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := by
  apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]

theorem readBytes_outside {a p : UInt64} {m n : Nat} {s s' : SvmState} (h : Outside a m s s')
    (hp : p.toNat + n ≤ 2 ^ 64) (hd : p.toNat + n ≤ a.toNat ∨ a.toNat + m ≤ p.toNat) :
    s'.readBytes p n = s.readBytes p n :=
  (readBytes_congr hp (fun x h1 h2 => (h x (by omega)).symm)).symm

set_option maxHeartbeats 4000000 in
/-- `rows` from row `i` on. -/
theorem rows_loop (key : UInt64) (hkey : Heap.END.toNat ≤ key.toNat)
    (hkey2 : key.toNat + 21864 ≤ 2 ^ 64) (Arow : Nat → List Poly) (Trow : Nat → Poly)
    (Zs : List Poly) (C : Poly) (H : Array (Array Bool)) (s0 : SvmState)
    (hin : RowInputs s0 key Arow Trow Zs C H) :
    ∀ (m : Nat) (s : SvmState) (i : UInt64), 4 - i.toNat = m → i.toNat ≤ 4 →
      Outside Heap.ACC 1792 s0 s →
      (∀ u, u < i.toNat → s.readBytes (Heap.W1 + (192 * u).toUInt64) 192 = rowBytes H Arow Trow Zs C u) →
      ∃ s', rows key i s = .ok () s' ∧
        (∀ u, u < 4 → s'.readBytes (Heap.W1 + (192 * u).toUInt64) 192 = rowBytes H Arow Trow Zs C u) ∧
        Outside Heap.ACC 1792 s0 s' := by
  have hA : Heap.ACC.toNat = 12884908544 := by decide
  have hW : Heap.W1.toNat = 12884909568 := by decide
  have hE : Heap.END.toNat = 12884911472 := by decide
  have hZ : Heap.Z_HAT.toNat = 12884904448 := by decide
  have hC : Heap.C_HAT.toNat = 12884903424 := by decide
  have hZe : Heap.ZETAS.toNat = 12884902400 := by decide
  have hH : Heap.HINT.toNat = 12884910400 := by decide
  intro m
  induction m with
  | zero =>
    intro s i hm hi hf hw
    rw [rows, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp [K] at this; omega)]
    exact ⟨s, rfl, fun u hu => hw u (by omega), hf⟩
  | succ m ih =>
    intro s i hm hi hf hw
    have hi4 : i.toNat < 4 := by omega
    rw [rows, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp [K]; omega))]
    have hrow : key + KEY_POLYS + i * ROW_BYTES = rowPtr key i.toNat := by
      unfold rowPtr; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_small (by omega)]
      simp [KEY_POLYS, KEY_TR, KEY_PK, PK64, ROW_BYTES, L, POLY_BYTES]; omega
    have hrowN : (rowPtr key i.toNat).toNat = key.toNat + 1384 + 5120 * i.toNat := by
      unfold rowPtr; rw [UInt64.toNat_add, toNat_small (by omega)]; omega
    rw [hrow]
    -- accumulate
    have hacc : AccInputs s (rowPtr key i.toNat) (Arow i.toNat) Zs C (Trow i.toNat) :=
      AccInputs.frame ⟨(hin.key i.toNat hi4).1, hin.z, hin.c, (hin.key i.toNat hi4).2⟩
        (by rw [hrowN]; omega) (by rw [hrowN]; omega) (by decide) hf
    obtain ⟨s1, e1, hpost1, _, hf1⟩ := accumulate_spec (rowPtr key i.toNat) (by rw [hrowN]; omega)
      (by rw [hrowN]; omega) (Arow i.toNat) Zs C (Trow i.toNat) 256 s 0 rfl (by decide) hacc
    rw [bind_ok e1]
    have hf01 : Outside Heap.ACC 1792 s0 s1 := hf.trans (hf1.widen (by omega))
    have hz1 : ZetasIs s1 Heap.ZETAS := zetas_outside hf01 hin.zetas (by rw [hZe, hA]; omega)
    have hP1 : PolyIs s1 Heap.ACC (rowSpec (Arow i.toNat) Zs C (Trow i.toNat)) :=
      fun t ht => hpost1 t (by simp) ht
    -- NTT⁻¹
    obtain ⟨s2, e2, hP2, hr2, hf2⟩ := invNtt_spec Heap.ACC Heap.ZETAS (by rw [hA]; decide) (by decide)
      (by rw [hA, hZe]; omega) s1 _ hP1 (rowSpec_reduced _ _ _ _) hz1
    rw [bind_ok e2]
    have hf02 : Outside Heap.ACC 1792 s0 s2 := hf01.trans (hf2.widen (by omega))
    -- UseHint and w1Encode
    have o1 : (256 : UInt64) * i = (256 * i.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, toNat_small (by omega), show (256 : UInt64).toNat = 256 from rfl]; omega
    have o2 : i * W1_POLY_BYTES = (192 * i.toNat).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, toNat_small (by omega), show W1_POLY_BYTES.toNat = 192 from rfl]; omega
    have hHint : Heap.HINT + 256 * i = Heap.HINT + (256 * i.toNat).toUInt64 := by rw [o1]
    have hW1 : Heap.W1 + i * W1_POLY_BYTES = Heap.W1 + (192 * i.toNat).toUInt64 := by rw [o2]
    rw [hHint, hW1]
    have hhN : (Heap.HINT + (256 * i.toNat).toUInt64).toNat = Heap.HINT.toNat + 256 * i.toNat := by
      rw [UInt64.toNat_add, toNat_small (by omega)]; omega
    have hwN : (Heap.W1 + (192 * i.toNat).toUInt64).toNat = Heap.W1.toNat + 192 * i.toNat := by
      rw [UInt64.toNat_add, toNat_small (by omega)]; omega
    have hHrow : ∀ j, j < 256 → s2.mem (Heap.HINT + (256 * i.toNat).toUInt64 + j.toUInt64) =
        if H[i.toNat]![j]! then 1 else 0 := by
      intro j hj
      have ha : Heap.HINT + (256 * i.toNat).toUInt64 + j.toUInt64 =
          Heap.HINT + (256 * i.toNat + j).toUInt64 := by
        rw [UInt64.add_assoc, toUInt64_add]
      rw [ha, hf02 _ (by rw [UInt64.toNat_add, toNat_small (by omega)]; omega)]
      exact hin.hint i.toNat hi4 j hj
    obtain ⟨s3, e3, hb3, hf3⟩ := w1Row_spec Heap.ACC (Heap.HINT + (256 * i.toNat).toUInt64)
      (Heap.W1 + (192 * i.toNat).toUInt64) (by rw [hA]; decide) (by rw [hhN]; omega)
      (by rw [hwN]; omega) (by rw [hwN, hA]; omega) (by rw [hwN, hhN]; omega) s2 _ hP2 hr2
      (H[i.toNat]!) hHrow
    rw [bind_ok e3]
    have hf03 : Outside Heap.ACC 1792 s0 s3 := hf02.trans (hf3.widen (by rw [hwN, hW, hA]; omega))
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hw3 : ∀ u, u < (i + 1).toNat →
        s3.readBytes (Heap.W1 + (192 * u).toUInt64) 192 = rowBytes H Arow Trow Zs C u := by
      intro u hu
      have huN : (Heap.W1 + (192 * u).toUInt64).toNat = Heap.W1.toNat + 192 * u := by
        rw [UInt64.toNat_add, toNat_small (by omega)]; omega
      by_cases hui : u = i.toNat
      · subst hui; rw [hb3]; rfl
      · rw [readBytes_outside hf3 (by rw [huN]; omega) (by rw [huN, hwN]; omega),
          readBytes_outside hf2 (by rw [huN]; omega) (by rw [huN, hA, hW]; omega),
          readBytes_outside hf1 (by rw [huN]; omega) (by rw [huN, hA, hW]; omega)]
        exact hw u (by omega)
    exact ih s3 (i + 1) (by rw [hi1]; omega) (by rw [hi1]; omega) hf03 hw3

end MlDsaProof
