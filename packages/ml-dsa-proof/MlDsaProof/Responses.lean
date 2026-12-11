import MlDsaProof.Decode
import MlDsaProof.Accumulate

/-!
# The responses: `z` into the NTT domain

`responses` decodes the four response polynomials of a signature (with the norm check of
Algorithm 8, line 13) and transforms each with the NTT into `Heap.Z_HAT`, failing with
`invalidSignature` at the first polynomial whose norm is too large.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64]; omega

/-- Response polynomial `t` of the signature at `sig`. -/
def zAt (s : SvmState) (sig : UInt64) (t : Nat) : Array Int := zOf s (sig + (32 + 576 * t).toUInt64)

/-- Its norm check. -/
def zOk (s : SvmState) (sig : UInt64) (t : Nat) : Bool :=
  (zAt s sig t).all (fun c => c.natAbs < ML_DSA_44.gamma1 - ML_DSA_44.beta)

/-- `ẑ[t]`, as the specification computes it. -/
def zHatAt (s : SvmState) (sig : UInt64) (t : Nat) : Poly :=
  ntt ((zAt s sig t).map fun c => (c % (q : Int)).toNat)

theorem zOf_congr {s s' : SvmState} {src : UInt64} (hn : src.toNat + 576 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, src.toNat ≤ x.toNat → x.toNat < src.toNat + 576 → s.mem x = s'.mem x) :
    zOf s src = zOf s' src := by
  unfold zOf; rw [readBytes_congr hn h]

theorem reduced_mapMod (z : Array Int) (hz : z.size = 256) :
    Reduced (z.map fun c => (c % (q : Int)).toNat) := by
  refine ⟨by simp [hz], fun j hj => ?_⟩
  rw [getElem!_pos _ _ (by simp [hz]; exact hj), Array.getElem_map]
  have : (0 : Int) ≤ z[j]'(by omega) % (q : Int) := Int.emod_nonneg _ (by decide)
  have : z[j]'(by omega) % (q : Int) < q := Int.emod_lt_of_pos _ (by decide)
  omega

theorem Outside.widen {a b : UInt64} {m n : Nat} {s s' : SvmState} (h : Outside a m s s')
    (hab : b.toNat ≤ a.toNat ∧ a.toNat + m ≤ b.toNat + n) : Outside b n s s' :=
  fun x hx => h x (by omega)

theorem zetas_outside {a : UInt64} {m : Nat} {s s' : SvmState} (h : Outside a m s s')
    (hz : ZetasIs s Heap.ZETAS) (hd : Heap.ZETAS.toNat + 1024 ≤ a.toNat) : ZetasIs s' Heap.ZETAS :=
  fun k hk => by rw [coeff_outside h (by decide) (Or.inl hd) k hk]; exact hz k hk

theorem polyIs_outside {a p : UInt64} {m : Nat} {s s' : SvmState} {P : Poly} (h : Outside a m s s')
    (hP : PolyIs s p P) (hp : p.toNat + 1024 ≤ 2 ^ 64)
    (hd : p.toNat + 1024 ≤ a.toNat ∨ a.toNat + m ≤ p.toNat) : PolyIs s' p P :=
  fun k hk => by rw [coeff_outside h hp hd k hk]; exact hP k hk

set_option maxHeartbeats 2000000 in
/-- `responses` from polynomial `t` on. -/
theorem responses_loop (sig : UInt64) (hsig : Heap.END.toNat ≤ sig.toNat)
    (hsig2 : sig.toNat + 2420 ≤ 2 ^ 64) (s0 : SvmState) :
    ∀ (m : Nat) (s : SvmState) (t : UInt64), 4 - t.toNat = m → t.toNat ≤ 4 →
      Outside Heap.Z_HAT 4096 s0 s → ZetasIs s Heap.ZETAS →
      (∀ u, u < t.toNat → PolyIs s (Heap.Z_HAT + (1024 * u).toUInt64) (zHatAt s0 sig u) ∧
        Reduced (zHatAt s0 sig u)) →
      ((∀ u, t.toNat ≤ u → u < 4 → zOk s0 sig u = true) →
        ∃ s', responses sig t s = .ok () s' ∧
          (∀ u, u < 4 → PolyIs s' (Heap.Z_HAT + (1024 * u).toUInt64) (zHatAt s0 sig u) ∧
            Reduced (zHatAt s0 sig u)) ∧
          Outside Heap.Z_HAT 4096 s0 s') ∧
      ((∃ u, t.toNat ≤ u ∧ u < 4 ∧ zOk s0 sig u = false) →
        ∃ s', responses sig t s = .err MlDsaError.invalidSignature.err s') := by
  have hZ : Heap.Z_HAT.toNat = 12884904448 := by decide
  have hE : Heap.END.toNat = 12884911472 := by decide
  have hZe : Heap.ZETAS.toNat = 12884902400 := by decide
  intro m
  induction m with
  | zero =>
    intro s t hm ht hf hz hP
    have ht4 : t.toNat = 4 := by omega
    rw [responses, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp [L] at this; omega)]
    refine ⟨fun _ => ⟨s, rfl, fun u hu => hP u (by omega), hf⟩, fun ⟨u, h1, h2, _⟩ => by omega⟩
  | succ m ih =>
    intro s t hm ht hf hz hP
    have ht4 : t.toNat < 4 := by omega
    rw [responses, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp [L]; omega))]
    have haddrZ : Heap.Z_HAT + t * POLY_BYTES = Heap.Z_HAT + (1024 * t.toNat).toUInt64 := by
      congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, toNat_small (by omega)]; simp [POLY_BYTES]; omega
    have haddrS : sig + C_TILDE_BYTES + t * Z_POLY_BYTES = sig + (32 + 576 * t.toNat).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_small (by omega)]
      simp [C_TILDE_BYTES, Z_POLY_BYTES]; omega
    rw [haddrZ, haddrS]
    have hout : (Heap.Z_HAT + (1024 * t.toNat).toUInt64).toNat = Heap.Z_HAT.toNat + 1024 * t.toNat := by
      rw [UInt64.toNat_add, toNat_small (by omega)]; omega
    have hsrc : (sig + (32 + 576 * t.toNat).toUInt64).toNat = sig.toNat + (32 + 576 * t.toNat) := by
      rw [UInt64.toNat_add, toNat_small (by omega)]; omega
    have hzeq : zOf s (sig + (32 + 576 * t.toNat).toUInt64) = zAt s0 sig t.toNat := by
      unfold zAt
      apply zOf_congr (by rw [hsrc]; omega)
      intro x h1 h2; exact hf x (by rw [hsrc] at h1 h2; omega)
    have hdec := decodeZ_spec (sig + (32 + 576 * t.toNat).toUInt64)
      (Heap.Z_HAT + (1024 * t.toNat).toUInt64) (by rw [hsrc]; omega) (by rw [hout]; omega)
      (by rw [hsrc, hout]; omega) s
    rw [hzeq] at hdec
    have ht1 : (t + 1).toNat = t.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    by_cases hok : zOk s0 sig t.toNat = true
    · unfold zOk at hok
      rw [ite_pos' hok] at hdec
      obtain ⟨s1, e1, hP1, hf1⟩ := hdec
      rw [bind_ok e1]
      have hz1 : ZetasIs s1 Heap.ZETAS := zetas_outside hf1 hz (by rw [hout, hZe, hZ]; omega)
      obtain ⟨s2, e2, hP2, hR2, hf2⟩ := ntt_spec (Heap.Z_HAT + (1024 * t.toNat).toUInt64) Heap.ZETAS
        (by rw [hout]; omega) (by decide) (by rw [hout]; omega) s1 _ hP1
        (reduced_mapMod _ (zOf_size _ _)) hz1
      rw [bind_ok e2]
      have hfs : Outside Heap.Z_HAT 4096 s0 s2 :=
        hf.trans ((hf1.trans hf2).widen (by rw [hout]; omega))
      have hz2 : ZetasIs s2 Heap.ZETAS := zetas_outside hf2 hz1 (by rw [hout, hZe, hZ]; omega)
      have hP' : ∀ u, u < (t + 1).toNat →
          PolyIs s2 (Heap.Z_HAT + (1024 * u).toUInt64) (zHatAt s0 sig u) ∧ Reduced (zHatAt s0 sig u) := by
        intro u hu
        by_cases hut : u = t.toNat
        · subst hut; exact ⟨hP2, hR2⟩
        · have hu' : (Heap.Z_HAT + (1024 * u).toUInt64).toNat = Heap.Z_HAT.toNat + 1024 * u := by
            rw [UInt64.toNat_add, toNat_small (by omega)]; omega
          exact ⟨polyIs_outside (hf1.trans hf2) (hP u (by omega)).1 (by rw [hu']; omega)
            (by rw [hu', hout]; omega), (hP u (by omega)).2⟩
      obtain ⟨hgood, hbad⟩ := ih s2 (t + 1) (by rw [ht1]; omega) (by rw [ht1]; omega) hfs hz2 hP'
      refine ⟨fun hall => hgood (fun u h1 h2 => hall u (by omega) h2), fun ⟨u, h1, h2, h3⟩ => ?_⟩
      have hut : u ≠ t.toNat := by intro e; subst e; unfold zOk at h3; rw [hok] at h3; simp at h3
      exact hbad ⟨u, by rw [ht1]; omega, h2, h3⟩
    · have hbad : zOk s0 sig t.toNat = false := by simpa using hok
      unfold zOk at hok
      rw [ite_neg' hok] at hdec
      obtain ⟨s1, e1⟩ := hdec
      rw [bind_err e1]
      exact ⟨fun hall => absurd (hall t.toNat (by omega) ht4) (by rw [hbad]; simp),
        fun _ => ⟨s1, rfl⟩⟩

end MlDsaProof
