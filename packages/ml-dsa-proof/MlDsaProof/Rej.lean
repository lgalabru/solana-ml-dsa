import MlDsaProof.Sponge
import MlDsaProof.Poly

/-!
# Rejection sampling: RejNTTPoly

`rejLoop` squeezes SHAKE128 three bytes at a time and keeps candidates below `q`, at most 298
times (Appendix C). The specification reads the same bytes from `G(ρ, 894)`: by `squeezeS_add`
the bytes the program squeezes from position `3·iter` are those of the long squeeze there.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

/-! ### Reading the squeezed stream by position -/

theorem squeezeS_length (rate n : Nat) (st : Stream) : (squeezeS rate n st).1.length = n := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => simp [squeezeS, ih]

/-- The `m` bytes squeezed after `k` are bytes `k … k + m − 1` of a longer squeeze. -/
theorem squeezeS_window (rate k m N : Nat) (h : k + m ≤ N) (st : Stream) :
    (squeezeS rate m (squeezeS rate k st).2).1 = ((squeezeS rate N st).1.drop k).take m := by
  have e := squeezeS_add rate k (N - k) st
  rw [show k + (N - k) = N by omega] at e
  rw [e, List.drop_left' (squeezeS_length _ _ _)]
  have e2 := squeezeS_add rate m (N - k - m) (squeezeS rate k st).2
  rw [show m + (N - k - m) = N - k by omega] at e2
  rw [e2, List.take_left' (squeezeS_length _ _ _)]

/-- The stream a seed starts squeezing from. -/
def streamOf (rate : Nat) (seed : Shake.Bytes) : Stream := finishS rate (absorbS rate initS seed)

/-- Byte `k` the program squeezes is byte `k` of SHAKE's output. -/
theorem squeezeByte_at (rate : Nat) (hr : RateOk rate) (seed : Shake.Bytes) (k N : Nat) (h : k < N) :
    (squeezeByteS rate (squeezeS rate k (streamOf rate seed)).2).1 =
      (Shake.shake rate seed N)[k]! := by
  have w := squeezeS_window rate k 1 N (by omega) (streamOf rate seed)
  rw [streamOf, squeeze_absorb rate hr] at w
  have hl : (Shake.shake rate seed N).length = N := by
    rw [← squeeze_absorb rate hr]; exact squeezeS_length _ _ _
  rw [show ∀ X, (squeezeS rate 1 X).1 = [(squeezeByteS rate X).1] from fun _ => rfl,
    List.drop_eq_getElem_cons (by omega)] at w
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at w
  rw [streamOf, w, getElem!_pos _ _ (by omega)]

/-! ### Candidates -/

/-- The program's candidate, `b0 | b1 << 8 | (b2 & 127) << 16`, as a number. -/
theorem candidate_toNat (b0 b1 b2 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| ((b2.toUInt64 &&& 127) <<< 16)).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat % 128) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64,
    show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (127 : UInt64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have m1 := or_shl_add b0.toNat b1.toNat 8 (by omega)
  have m2 := or_shl_add (b0.toNat + b1.toNat * 2 ^ 8) (b2.toNat % 2 ^ 7) 16 (by omega)
  rw [Nat.shiftLeft_eq] at m1 m2
  rw [m1, m2]; omega

/-- Algorithm 14 on the same bytes: the candidate when it is below `q`. -/
theorem coeffFromThreeBytes_eq (b0 b1 b2 : UInt8) :
    coeffFromThreeBytes b0 b1 b2 =
      if b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat % 128) < q
      then some (b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat % 128)) else none := by
  unfold coeffFromThreeBytes
  have h2 := b2.toNat_lt
  have e : (if b2.toNat > 127 then b2.toNat - 128 else b2.toNat) = b2.toNat % 128 := by
    by_cases h : b2.toNat > 127
    · rw [ite_pos' h]; omega
    · rw [ite_neg' h]; omega
  dsimp only
  rw [e]
  by_cases hz : b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat % 128) < q
  · rw [ite_pos' hz, ite_pos' (by omega)]; congr 1; omega
  · rw [ite_neg' hz, ite_neg' (by omega)]

/-! ### The sponge survives stores elsewhere -/

theorem spongeIs_congr {rate : Nat} {s s' : SvmState} {st : Stream}
    (h : ∀ x : UInt64, SP.toNat ≤ x.toNat → x.toNat < SP.toNat + SPONGE_REGION → s'.mem x = s.mem x)
    (hs : SpongeIs rate s st) : SpongeIs rate s' st := by
  have hv : ∀ j, j < 64 → view s' j = view s j := by
    intro j hj
    apply word_ext; intro k hk
    rw [byteOf_view _ _ _ hj hk, byteOf_view _ _ _ hj hk]
    apply h
    · rw [SP_add_toNat _ (by omega)]; omega
    · rw [SP_add_toNat _ (by omega)]; unfold SPONGE_REGION; omega
  refine ⟨?_, ?_, hs.2.2⟩
  · rw [← hs.1]; apply lanes_ext (lanesOf_size' _) (lanesOf_size' _)
    intro j hj; rw [lanesOf_get _ _ hj, lanesOf_get _ _ hj, hv j (by omega)]
  · rw [hv 50 (by decide)]; exact hs.2.1

/-! ### The loop -/

theorem squeezeS_state_add (rate k m : Nat) (st : Stream) :
    (squeezeS rate (k + m) st).2 = (squeezeS rate m (squeezeS rate k st).2).2 := by
  induction k generalizing st with
  | zero => simp [squeezeS]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [squeezeS]
    exact ih _

theorem squeezeByteS_next (rate k : Nat) (st : Stream) :
    (squeezeByteS rate (squeezeS rate k st).2).2 = (squeezeS rate (k + 1) st).2 := by
  rw [squeezeS_state_add]; rfl

/-- The first `a.size` coefficients at `out` are `a`'s. -/
def PrefixIs (s : SvmState) (out : UInt64) (a : Poly) : Prop :=
  ∀ t, t < a.size → coeff s out t = a[t]!

theorem FrameExcept.trans {lo hi : Nat} {s1 s2 s3 : SvmState} (h12 : FrameExcept lo hi s1 s2)
    (h23 : FrameExcept lo hi s2 s3) : FrameExcept lo hi s1 s3 :=
  fun a h1 h2 => (h23 a h1 h2).trans (h12 a h1 h2)

theorem FrameExcept.ofSponge {lo hi : Nat} {s1 s2 : SvmState} (h : SpongeFrame s1 s2) :
    FrameExcept lo hi s1 s2 := fun a h1 _ => h a h1

theorem G_eq (seed : Shake.Bytes) (n : Nat) : G seed n = Shake.shake 168 seed n := rfl

theorem require_true (code : UInt64) (s : SvmState) : SolanaM.require true code s = .ok () s := rfl
theorem require_false (code : UInt64) (s : SvmState) :
    SolanaM.require false code s = .err code s := rfl

set_option maxHeartbeats 2000000 in
/-- `rejLoop` from iteration `iter` with `j` coefficients accepted computes the rest of
Algorithm 30's loop, or fails with `samplingLimit` exactly when the specification's runs out. -/
theorem rejLoop_spec (out : UInt64) (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : out.toNat + 1024 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ out.toNat) (seed : Shake.Bytes) :
    ∀ (fuel : Nat) (s : SvmState) (j iter : UInt64) (a : Poly),
      iter.toNat + fuel = 298 → a.size = j.toNat → j.toNat ≤ 256 →
      SpongeIs 168 s (squeezeS 168 (3 * iter.toNat) (streamOf 168 seed)).2 → PrefixIs s out a →
      match rejNTTLoop (G seed REJ_NTT_POLY_BYTES_MAX).toArray fuel (3 * iter.toNat) a with
      | some P => ∃ s', rejLoop SP out j iter s = .ok () s' ∧ PolyIs s' out P ∧
          FrameExcept out.toNat (out.toNat + 1024) s s'
      | none => ∃ s', rejLoop SP out j iter s = .err MlDsaError.samplingLimit.err s' := by
  have hR : REJ_NTT_ITERATIONS.toNat = 298 := rfl
  have hn : MlDsa.n = 256 := rfl
  have h256 : (256 : UInt64).toNat = 256 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro s j iter a hf ha hj hs hpre
    rw [rejLoop, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega)]
    simp only [rejNTTLoop]
    by_cases hsz : a.size = MlDsa.n
    · rw [ite_pos' hsz]
      have hj' : j = 256 := by apply UInt64.toNat_inj.mp; omega
      rw [hj', show ((256 : UInt64) == 256) = true from rfl, require_true]
      exact ⟨s, rfl, fun t ht => hpre t (by omega), fun _ _ _ => rfl⟩
    · rw [ite_neg' hsz]
      have hj' : (j == 256) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; omega
      rw [hj', require_false]
      exact ⟨s, rfl⟩
  | succ fuel ih =>
    intro s j iter a hf ha hj hs hpre
    have hit : iter.toNat < 298 := by omega
    rw [rejLoop, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by omega))]
    simp only [rejNTTLoop]
    by_cases hsz : a.size = MlDsa.n
    · rw [ite_pos' hsz, ite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega)]
      exact ⟨s, rfl, fun t ht => hpre t (by omega), fun _ _ _ => rfl⟩
    · rw [ite_neg' hsz, ite_pos' (UInt64.lt_iff_toNat_lt.mpr (by omega))]
      have hr : Keccak.RATE_128.toNat = 136 ∨ Keccak.RATE_128.toNat = 168 := Or.inr rfl
      have hr' : Keccak.RATE_128.toNat = 168 := rfl
      have hok : RateOk 168 := Or.inr rfl
      generalize hk : 3 * iter.toNat = k at hs ⊢
      rw [← hr'] at hs
      obtain ⟨s1, e1, hs1, hf1⟩ := squeezeByte_spec Keccak.RATE_128 hr s _ hs
      rw [bind_ok e1]
      rw [hr', squeezeByteS_next] at hs1
      rw [← hr'] at hs1
      obtain ⟨s2, e2, hs2, hf2⟩ := squeezeByte_spec Keccak.RATE_128 hr s1 _ hs1
      rw [bind_ok e2]
      rw [hr', squeezeByteS_next] at hs2
      rw [← hr'] at hs2
      obtain ⟨s3, e3, hs3, hf3⟩ := squeezeByte_spec Keccak.RATE_128 hr s2 _ hs2
      rw [bind_ok e3]
      rw [hr', squeezeByteS_next] at hs3
      simp only [hr']
      -- the three bytes are bytes `k, k + 1, k + 2` of `G(seed, 894)`
      have hb : ∀ m, m < 3 → (squeezeByteS 168 (squeezeS 168 (k + m) (streamOf 168 seed)).2).1 =
          (G seed REJ_NTT_POLY_BYTES_MAX).toArray[k + m]! := by
        intro m hm
        rw [squeezeByte_at 168 hok seed (k + m) REJ_NTT_POLY_BYTES_MAX (by unfold REJ_NTT_POLY_BYTES_MAX; omega),
          G_eq, List.getElem!_toArray]
      rw [show k = k + 0 from rfl, hb 0 (by decide), show k + 0 + 1 = k + 1 from rfl, hb 1 (by decide),
        show k + 1 + 1 = k + 2 from rfl, hb 2 (by decide)]
      simp only [Nat.add_zero]
      generalize (G seed REJ_NTT_POLY_BYTES_MAX).toArray[k]! = b0
      generalize (G seed REJ_NTT_POLY_BYTES_MAX).toArray[k + 1]! = b1
      generalize (G seed REJ_NTT_POLY_BYTES_MAX).toArray[k + 2]! = b2
      have hz := candidate_toNat b0 b1 b2
      generalize b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| (b2.toUInt64 &&& 127) <<< 16 = z at hz ⊢
      rw [coeffFromThreeBytes_eq, ← hz]
      have hQ : Q.toNat = q := rfl
      have hit1 : (iter + 1).toNat = iter.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
      have hk3 : k + 3 = 3 * (iter + 1).toNat := by rw [hit1]; omega
      have hf13 : FrameExcept out.toNat (out.toNat + 1024) s s3 :=
        (FrameExcept.ofSponge hf1).trans ((FrameExcept.ofSponge hf2).trans (FrameExcept.ofSponge hf3))
      have hsf : SpongeFrame s s3 := hf1.trans (hf2.trans hf3)
      have hpre3 : PrefixIs s3 out a := fun t ht => by
        rw [← hpre t ht]
        exact coeff_congr hout (fun x h1 h2 => hsf x (by unfold SPONGE_REGION at hd ⊢; omega)) t
          (by omega)
      have hs3' : SpongeIs 168 s3 (squeezeS 168 (3 * (iter + 1).toNat) (streamOf 168 seed)).2 := by
        rw [← hk3]; exact hs3
      by_cases hq : z.toNat < q
      · rw [ite_pos' hq, ite_pos' (UInt64.lt_iff_toNat_lt.mpr (by rw [hQ]; exact hq)), bind_storeU32]
        have hj256 : j.toNat < 256 := by omega
        have haddr : out + 4 * j = out + (4 * j.toNat).toUInt64 := by rw [four_mul_eq j (by omega)]
        rw [haddr]
        generalize hs4 : s3.writeU32 (out + (4 * j.toNat).toUInt64) z.toUInt32 = s4
        have hzz : z.toUInt32.toNat = z.toNat := by
          have : q = 8380417 := rfl
          rw [UInt64.toNat_toUInt32]; omega
        have hj1 : (j + 1).toNat = j.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
        have hsp4 : SpongeIs 168 s4 (squeezeS 168 (3 * (iter + 1).toNat) (streamOf 168 seed)).2 := by
          apply spongeIs_congr _ hs3'
          intro x h1 h2; rw [← hs4]
          apply mem_writeU32_outside _ _ _ _ (by rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
          rw [UInt64.toNat_add]; simp [Nat.toUInt64]; unfold SPONGE_REGION at hd h2; omega
        have hpre4 : PrefixIs s4 out (a.push z.toNat) := by
          intro t ht
          rw [Array.size_push] at ht
          rw [← hs4, coeff_writeU32 _ _ hout _ _ hj256 (by omega)]
          by_cases htj : t = j.toNat
          · rw [ite_pos' htj, hzz, htj, ← ha]; simp
          · rw [ite_neg' htj, hpre3 t (by omega)]
            simp [getElem!_def, Array.getElem?_push, show t ≠ a.size by omega]
        have hf34 : FrameExcept out.toNat (out.toNat + 1024) s3 s4 := by
          intro x _ h2; rw [← hs4]
          apply mem_writeU32_outside _ _ _ _ (by rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
          rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
        have key := ih s4 (j + 1) (iter + 1) (a.push z.toNat) (by rw [hit1]; omega)
          (by rw [Array.size_push, hj1, ha]) (by rw [hj1]; omega) hsp4 hpre4
        rw [hk3]
        dsimp only
        revert key
        cases rejNTTLoop (G seed REJ_NTT_POLY_BYTES_MAX).toArray fuel (3 * (iter + 1).toNat)
          (a.push z.toNat) with
        | some P =>
          intro ⟨s', e', hP, hf'⟩
          exact ⟨s', e', hP, hf13.trans (hf34.trans hf')⟩
        | none =>
          intro ⟨s', e'⟩
          exact ⟨s', e'⟩
      · rw [ite_neg' hq, ite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [hQ] at this; exact hq this)]
        have key := ih s3 j (iter + 1) a (by rw [hit1]; omega) ha hj hs3' hpre3
        rw [hk3]
        dsimp only
        revert key
        cases rejNTTLoop (G seed REJ_NTT_POLY_BYTES_MAX).toArray fuel (3 * (iter + 1).toNat) a with
        | some P =>
          intro ⟨s', e', hP, hf'⟩
          exact ⟨s', e', hP, hf13.trans hf'⟩
        | none =>
          intro ⟨s', e'⟩
          exact ⟨s', e'⟩

/-- `rejNTTPoly ρ out s r` samples `RejNTTPoly(ρ ‖ s ‖ r)` (Algorithm 30) into `out`, or fails
with `samplingLimit` when the specification reaches the Appendix C limit. -/
theorem rejNTTPoly_spec (rho out : UInt64) (hrho : rho.toNat + 32 ≤ 2 ^ 64)
    (hrd : rho.toNat + 32 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ rho.toNat)
    (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : out.toNat + 1024 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ out.toNat)
    (sv rv : UInt64) (s : SvmState) :
    match MlDsa.rejNTTPoly (s.readBytes rho 32 ++ [sv.toUInt8, rv.toUInt8]) with
    | some P => ∃ s', MlDsaProgram.rejNTTPoly rho out sv rv s = .ok () s' ∧ PolyIs s' out P ∧
        FrameExcept out.toNat (out.toNat + 1024) s s'
    | none => ∃ s', MlDsaProgram.rejNTTPoly rho out sv rv s =
        .err MlDsaError.samplingLimit.err s' := by
  have hr : Keccak.RATE_128.toNat = 136 ∨ Keccak.RATE_128.toNat = 168 := Or.inr rfl
  have hr' : Keccak.RATE_128.toNat = 168 := rfl
  obtain ⟨s1, e1, hs1, hf1⟩ := init_spec Keccak.RATE_128.toNat s
  obtain ⟨s2, e2, hs2, hl2, hf2⟩ := absorb_spec Keccak.RATE_128 hr rho 32 hrho hrd s1 initS hs1
    (by rw [hr']; decide)
  obtain ⟨s3, e3, hs3, hl3, hf3⟩ := absorbByte_spec Keccak.RATE_128 hr s2 _ hs2 hl2 sv.toUInt8
  obtain ⟨s4, e4, hs4, hl4, hf4⟩ := absorbByte_spec Keccak.RATE_128 hr s3 _ hs3 hl3 rv.toUInt8
  obtain ⟨s5, e5, hs5, hf5⟩ := finish_spec Keccak.RATE_128 hr s4 _ hs4 hl4
  rw [MlDsaProgram.rejNTTPoly, bind_ok e1, bind_ok e2, bind_ok e3, bind_ok e4, bind_ok e5]
  have hrb : s1.readBytes rho 32 = s.readBytes rho 32 := hf1.readBytes (by omega) hrd
  rw [show UInt64.toNat 32 = 32 from rfl, hrb, hr'] at hs5
  have hseed : finishS 168 (absorbByteS 168 (absorbByteS 168
      (absorbS 168 initS (s.readBytes rho 32)) sv.toUInt8) rv.toUInt8) =
      streamOf 168 (s.readBytes rho 32 ++ [sv.toUInt8, rv.toUInt8]) := by
    have e : ∀ (st : Stream) (xs : Shake.Bytes) (a b : UInt8),
        absorbS 168 st (xs ++ [a, b]) = absorbByteS 168 (absorbByteS 168 (absorbS 168 st xs) a) b :=
      fun _ _ _ _ => by simp only [absorbS, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [streamOf, e]
  rw [hseed] at hs5
  have key := rejLoop_spec out hout hd (s.readBytes rho 32 ++ [sv.toUInt8, rv.toUInt8]) 298 s5 0 0
    #[] rfl rfl (by decide) hs5 (fun t ht => by simp at ht)
  have hsf : SpongeFrame s s5 := hf1.trans (hf2.trans (hf3.trans (hf4.trans hf5)))
  unfold MlDsa.rejNTTPoly
  revert key
  rw [show REJ_NTT_POLY_BYTES_MAX / 3 = 298 from rfl, show 3 * (0 : UInt64).toNat = 0 from rfl]
  cases rejNTTLoop (G (s.readBytes rho 32 ++ [sv.toUInt8, rv.toUInt8]) REJ_NTT_POLY_BYTES_MAX).toArray
    298 0 #[] with
  | some P =>
    intro ⟨s', e', hP, hf'⟩
    exact ⟨s', e', hP, (FrameExcept.ofSponge hsf).trans hf'⟩
  | none =>
    intro ⟨s', e'⟩
    exact ⟨s', e'⟩

end MlDsaProof
