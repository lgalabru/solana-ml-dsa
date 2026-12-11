import MlDsaProof.Rej

/-!
# SampleInBall

`sampleInBall` (Algorithm 29) hashes `c̃` with SHAKE256, takes 8 sign bytes, then places `τ`
signs by a Fisher–Yates shuffle, reading position bytes from the same stream; at most 221 bytes
in all (Appendix C). `−1` is stored as `q − 1`.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

/-- `s'` agrees with `s` outside the sponge, outside the polynomial at `c`, and outside
SampleInBall's two heap words (`Heap.SIGNS`, `Heap.CONSUMED`). -/
def BallFrame (c : UInt64) (s s' : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ x.toNat) →
    (x.toNat < c.toNat ∨ c.toNat + 1024 ≤ x.toNat) →
    (x.toNat < Heap.SIGNS.toNat ∨ Heap.SIGNS.toNat + 16 ≤ x.toNat) → s'.mem x = s.mem x

/-- `IntegerToBits(x, 8)` has 8 bits. -/
theorem integerToBits_length (x : Nat) : (integerToBits x 8).length = 8 := by simp [integerToBits]

/-- `BytesToBits` gives 8 bits per byte. -/
theorem flatBits_length (z : List UInt8) :
    (z.flatMap fun byte => integerToBits byte.toNat 8).length = 8 * z.length := by
  induction z with
  | nil => rfl
  | cons b z ih => rw [List.flatMap_cons, List.length_append, ih, integerToBits_length]; simp; omega

/-- Bit `m` of `bytesToBits z` is bit `m mod 8` of byte `m / 8`. -/
theorem bytesToBits_get (z : List UInt8) (m : Nat) (hm : m < 8 * z.length) :
    (bytesToBits z)[m]! = (z[m / 8]!.toNat / 2 ^ (m % 8) % 2 == 1) := by
  induction z generalizing m with
  | nil => simp at hm
  | cons b z ih =>
    unfold bytesToBits at ih ⊢
    simp only [List.getElem!_toArray, List.flatMap_cons] at ih ⊢
    have hl := integerToBits_length b.toNat
    have hz := flatBits_length z
    simp only [List.length_cons] at hm
    by_cases h8 : m < 8
    · rw [getElem!_pos _ _ (by rw [List.length_append, hl, hz]; omega), List.getElem_append_left (by omega)]
      simp [integerToBits, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
    · have := ih (m - 8) (by omega)
      rw [getElem!_pos _ _ (by rw [List.length_append, hl, hz]; omega), List.getElem_append_right (by omega)]
      rw [getElem!_pos _ _ (by omega)] at this
      simp only [hl]
      rw [this, show m / 8 = (m - 8) / 8 + 1 by omega, show m % 8 = (m - 8) % 8 by omega]
      simp

/-- Bit `b < 8` of byte `a` of `x` is bit `8a + b` of `x`. -/
theorem byte_bit (x a b : Nat) (hb : b < 8) :
    x / 256 ^ a % 256 / 2 ^ b % 2 = x / 2 ^ (8 * a + b) % 2 := by
  have e1 : x / 2 ^ (8 * a + b) = x / 256 ^ a / 2 ^ b := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul]
  rw [e1]
  generalize x / 256 ^ a = y
  have e : (256 : Nat) = 2 ^ b * 2 ^ (8 - b) := by
    rw [← Nat.pow_add, show b + (8 - b) = 8 by omega]
  have hd : 2 ∣ 2 ^ (8 - b) := ⟨2 ^ (8 - b - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- The program's bit test `(w >>> m) &&& 1 == 1` as a number test. -/
theorem shift_bit (w m : UInt64) (hm : m.toNat < 64) :
    ((w >>> m) &&& 1 == 1) = (w.toNat / 2 ^ m.toNat % 2 == 1) := by
  have e : ((w >>> m) &&& 1).toNat = w.toNat / 2 ^ m.toNat % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← e]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UInt64.toNat_inj.mp h

/-- Byte `k` of `readBytes` is the byte at `a + k`. -/
theorem readBytes_get (s : SvmState) (a : UInt64) (n k : Nat) (hk : k < n) :
    (s.readBytes a n)[k]! = s.mem (a + k.toUInt64) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [SvmState.readBytes]; rfl
    | succ k =>
      show (s.readBytes (a + 1) n)[k]! = _
      rw [ih _ _ (by omega), UInt64.add_assoc]; congr 2
      apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]; omega

/-- The program's sign test is the specification's bit: `signs` holds the bytes `L`. -/
theorem sign_bit (signs : UInt64) (L : List UInt8) (hL : L.length = 8)
    (hb : ∀ k, k < 8 → byteOf signs k = L[k]!) (m : UInt64) (hm : m.toNat < 64) :
    ((signs >>> m) &&& 1 == 1) = (bytesToBits L)[m.toNat]! := by
  rw [bytesToBits_get L _ (by omega), ← hb _ (by omega), byteOf_toNat _ _ (by omega),
    byte_bit _ _ _ (by omega), show 8 * (m.toNat / 8) + m.toNat % 8 = m.toNat by omega]
  exact shift_bit signs m hm

/-- `H` is SHAKE256 at rate 136. -/
theorem H_eq (seed : Shake.Bytes) (n : Nat) : H seed n = Shake.shake 136 seed n := rfl

/-- Byte `k < 221` the program squeezes is byte `k` of `H(seed, 221)`. -/
theorem squeezed_byte (seed : Shake.Bytes) (k : Nat) (hk : k < SAMPLE_IN_BALL_BYTES_MAX) :
    (squeezeByteS 136 (squeezeS 136 k (streamOf 136 seed)).2).1 =
      (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray[k]! := by
  rw [squeezeByte_at 136 (Or.inl rfl) seed k _ hk, H_eq, List.getElem!_toArray]

/-- The address of the byte count. -/
theorem CONSUMED_toNat : Heap.CONSUMED.toNat = 12884911464 := rfl

/-- The store of the byte count: the sponge and everything outside the count's word stay. -/
theorem storeConsumed (s : SvmState) (v : UInt64) {st : Stream} (hs : SpongeIs 136 s st) :
    (s.writeU64 (Heap.CONSUMED + 0) v).readU64 Heap.CONSUMED = v ∧
    SpongeIs 136 (s.writeU64 (Heap.CONSUMED + 0) v) st ∧
    FrameExcept Heap.CONSUMED.toNat (Heap.CONSUMED.toNat + 8) s (s.writeU64 (Heap.CONSUMED + 0) v) := by
  rw [UInt64.add_zero]
  have hw : ∀ x : UInt64, (x.toNat < Heap.CONSUMED.toNat ∨ Heap.CONSUMED.toNat + 8 ≤ x.toNat) →
      (s.writeU64 Heap.CONSUMED v).mem x = s.mem x := fun x hx =>
    mem_writeU64_outside_span _ _ _ _ (by rw [CONSUMED_toNat]; omega)
      (by unfold inSpan; rw [show (8 : UInt64).toNat = 8 from rfl]; omega)
  refine ⟨readU64_writeU64_same' _ _ _, spongeIs_congr (fun x h1 h2 => hw x ?_) hs,
    fun x _ h2 => hw x h2⟩
  rw [CONSUMED_toNat]; rw [SP_toNat] at h2; unfold SPONGE_REGION at h2; omega

/-- `sampleJ` from count `p` is the specification's `sampleJ` from position `p`: it returns the
first byte `j ≤ i` and stores the count after it, or fails when the 221 bytes run out. -/
theorem sampleJ_spec (seed : Shake.Bytes) (i : UInt64) :
    ∀ (fuel : Nat) (s : SvmState) (p : UInt64), SAMPLE_IN_BALL_BYTES_MAX ≤ p.toNat + fuel →
      p.toNat ≤ SAMPLE_IN_BALL_BYTES_MAX →
      SpongeIs 136 s (squeezeS 136 p.toNat (streamOf 136 seed)).2 →
      match MlDsa.sampleJ (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray i.toNat fuel p.toNat with
      | some (j, p') => ∃ jU s', MlDsaProgram.sampleJ SP i p s = .ok jU s' ∧ jU.toNat = j ∧
          j ≤ i.toNat ∧ p' ≤ SAMPLE_IN_BALL_BYTES_MAX ∧ s'.readU64 Heap.CONSUMED = p'.toUInt64 ∧
          SpongeIs 136 s' (squeezeS 136 p' (streamOf 136 seed)).2 ∧
          FrameExcept Heap.CONSUMED.toNat (Heap.CONSUMED.toNat + 8) s s'
      | none => ∃ s', MlDsaProgram.sampleJ SP i p s = .err MlDsaError.invalidSignature.err s' := by
  have hB : SAMPLE_IN_BALL_BYTES.toNat = 221 := rfl
  have hM : SAMPLE_IN_BALL_BYTES_MAX = 221 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro s p hf hp hs
    rw [MlDsaProgram.sampleJ, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega)]
    exact ⟨s, rfl⟩
  | succ fuel ih =>
    intro s p hf hp hs
    simp only [MlDsa.sampleJ]
    by_cases hlt : p.toNat < SAMPLE_IN_BALL_BYTES_MAX
    · rw [ite_pos' hlt, MlDsaProgram.sampleJ, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by omega))]
      have hr : Keccak.RATE_256.toNat = 136 ∨ Keccak.RATE_256.toNat = 168 := Or.inl rfl
      have hr' : Keccak.RATE_256.toNat = 136 := rfl
      rw [← hr'] at hs
      obtain ⟨s1, e1, hs1, hf1⟩ := squeezeByte_spec Keccak.RATE_256 hr s _ hs
      rw [bind_ok e1]
      rw [hr', squeezeByteS_next] at hs1
      rw [hr', squeezed_byte seed _ hlt]
      generalize (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray[p.toNat]! = b
      have hp1 : (p + 1).toNat = p.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
      by_cases hj : b.toNat > i.toNat
      · rw [ite_pos' hj, ite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simpa using hj))]
        have key := ih s1 (p + 1) (by omega) (by omega) (by rw [hp1]; exact hs1)
        rw [hp1] at key
        revert key
        cases MlDsa.sampleJ (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray i.toNat fuel (p.toNat + 1) with
        | none => intro ⟨s', e'⟩; exact ⟨s', e'⟩
        | some r =>
          obtain ⟨j, p'⟩ := r
          intro ⟨jU, s', e', h1, h2, h3, h4, h5, h6⟩
          exact ⟨jU, s', e', h1, h2, h3, h4, h5,
            fun x a1 a2 => (h6 x a1 a2).trans (hf1 x a1)⟩
      · rw [ite_neg' hj, ite_neg' (fun h => hj (by simpa using UInt64.lt_iff_toNat_lt.mp h)),
          bind_storeU64]
        obtain ⟨c1, c2, c3⟩ := storeConsumed s1 (p + 1) hs1
        refine ⟨b.toUInt64, _, rfl, by simp, by omega, by omega, ?_, ?_, ?_⟩
        · rw [c1]; exact u64_eq_of_toNat hp1
        · exact c2
        · exact fun x a1 a2 => (c3 x a1 a2).trans (hf1 x a1)
    · rw [ite_neg' hlt, MlDsaProgram.sampleJ,
        dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega)]
      exact ⟨s, rfl⟩

/-- Option binds on a known value. -/
theorem opt_none_bind {α β} (f : α → Option β) : (none >>= f) = none := rfl
theorem opt_some_bind {α β} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl
theorem opt_pure {α} (a : α) : (pure a : Option α) = some a := rfl

/-- One step of Algorithm 29's loop (lines 6 to 13), as in `MlDsa.sampleInBall` for ML-DSA-44. -/
def ballStep (s : Array UInt8) (h : Array Bool) : Poly × Nat → Nat → Option (Poly × Nat) :=
  fun (c, pos) i => do
    let (j, pos) ← MlDsa.sampleJ s i SAMPLE_IN_BALL_BYTES_MAX pos
    let c := c.set! i c[j]!
    pure (c.set! j (if h[i + ML_DSA_44.tau - n]! then q - 1 else 1), pos)

/-- `BallFrame` composes. -/
theorem BallFrame.trans {c : UInt64} {s1 s2 s3 : SvmState} (h12 : BallFrame c s1 s2)
    (h23 : BallFrame c s2 s3) : BallFrame c s1 s3 :=
  fun x a b d => (h23 x a b d).trans (h12 x a b d)

/-- A coefficient store in the polynomial at `c` leaves every byte outside it. -/
theorem writeCoeff_mem (s : SvmState) (c : UInt64) (hc : c.toNat + 1024 ≤ 2 ^ 64) (t : Nat)
    (ht : t < 256) (v : UInt32) (x : UInt64) (hx : x.toNat < c.toNat ∨ c.toNat + 1024 ≤ x.toNat) :
    (s.writeU32 (c + (4 * t).toUInt64) v).mem x = s.mem x := by
  have ha : (c + (4 * t).toUInt64).toNat = c.toNat + 4 * t := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  exact mem_writeU32_outside _ _ _ _ (by omega) (by rw [ha]; omega)

/-- The word at `a` is unchanged when its eight bytes are. -/
theorem readU64_congr {s1 s2 : SvmState} {a : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s1.mem x = s2.mem x) :
    s1.readU64 a = s2.readU64 a := by
  have ha4 : (a + 4).toNat = a.toNat + 4 := toNat_add_lit (k := 4) (by decide) (by omega)
  unfold SvmState.readU64
  rw [readU32_congr (by omega) (fun x h1 h2 => h x h1 (by omega)),
    readU32_congr (a := a + 4) (by omega) (fun x h1 h2 => h x (by omega) (by omega))]

/-- The value stored for the sign: `q − 1` or `1`. -/
theorem signValue_toNat (b : Bool) :
    ((if b = true then Q - 1 else 1 : UInt64).toUInt32).toNat = if b = true then q - 1 else 1 := by
  cases b <;> rfl

/-- `ballLoop` from `i` runs the rest of Algorithm 29's loop from position `pos`. -/
theorem ballLoop_spec (seed : Shake.Bytes) (c : UInt64) (hc : c.toNat + 1024 ≤ 2 ^ 64)
    (hcd : c.toNat + 1024 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ c.toNat)
    (hcs : c.toNat + 1024 ≤ Heap.SIGNS.toNat ∨ Heap.SIGNS.toNat + 16 ≤ c.toNat)
    (signs : UInt64) (h : Array Bool)
    (hsg : ∀ m : UInt64, m.toNat < 64 → ((signs >>> m) &&& 1 == 1) = h[m.toNat]!) :
    ∀ (fuel : Nat) (s : SvmState) (i : UInt64) (C : Poly) (pos : Nat),
      i.toNat + fuel = 256 → 256 - ML_DSA_44.tau ≤ i.toNat → C.size = 256 →
      pos ≤ SAMPLE_IN_BALL_BYTES_MAX → s.readU64 Heap.CONSUMED = pos.toUInt64 →
      SpongeIs 136 s (squeezeS 136 pos (streamOf 136 seed)).2 → PolyIs s c C →
      match (List.range' i.toNat fuel).foldlM (ballStep (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray h)
          (C, pos) with
      | some (C', _) => ∃ s', ballLoop SP c signs i s = .ok () s' ∧ PolyIs s' c C' ∧
          BallFrame c s s'
      | none => ∃ s', ballLoop SP c signs i s = .err MlDsaError.invalidSignature.err s' := by
  have hn : MlDsa.n = 256 := rfl
  have htau : ML_DSA_44.tau = 39 := rfl
  have hS : Heap.SIGNS.toNat = 12884911456 := rfl
  have hSP := SP_toNat
  intro fuel
  induction fuel with
  | zero =>
    intro s i C pos hf hi hsz hpos hcons hsp hpoly
    rw [ballLoop, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega)]
    exact ⟨s, rfl, hpoly, fun _ _ _ _ => rfl⟩
  | succ fuel ih =>
    intro s i C pos hf hi hsz hpos hcons hsp hpoly
    have hi256 : i.toNat < 256 := by omega
    rw [ballLoop, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp; omega)), bind_loadU64,
      UInt64.add_zero, hcons]
    have hpu : pos.toUInt64.toNat = pos := by simp [Nat.toUInt64]; unfold SAMPLE_IN_BALL_BYTES_MAX at hpos; omega
    have key := sampleJ_spec seed i SAMPLE_IN_BALL_BYTES_MAX s pos.toUInt64 (by omega) (by omega)
      (by rw [hpu]; exact hsp)
    rw [hpu] at key
    rw [List.range'_succ, List.foldlM_cons]
    simp only [ballStep]
    revert key
    cases MlDsa.sampleJ (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray i.toNat SAMPLE_IN_BALL_BYTES_MAX pos with
    | none =>
      intro ⟨s', e'⟩
      rw [opt_none_bind, opt_none_bind]
      exact ⟨s', bind_err e' _⟩
    | some r =>
      obtain ⟨j, p'⟩ := r
      intro ⟨jU, s1, e1, hjU, hji, hp', hcons1, hsp1, hf1⟩
      rw [opt_some_bind, opt_pure, opt_some_bind]
      dsimp only
      rw [bind_ok e1, bind_loadU32, bind_storeU32, four_mul_eq i (by omega),
        four_mul_eq jU (by omega), hjU]
      -- the sign bit
      have hm : (i + TAU - 256).toNat = i.toNat + ML_DSA_44.tau - n := by
        have h1 : (i + TAU).toNat = i.toNat + 39 := toNat_add_lit (k := 39) (by decide) (by omega)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; simp; omega)), h1,
          htau, hn]; rfl
      rw [hsg _ (by rw [hm, htau, hn]; omega), hm]
      generalize hb : h[i.toNat + ML_DSA_44.tau - n]! = b
      -- the two stores
      have hcj : coeff s1 c j = C[j]! := by
        rw [← hpoly j (by omega)]
        exact coeff_congr hc (fun x h1 h2 => hf1 x (by unfold SPONGE_REGION at hcd ⊢; omega)
          (by rw [CONSUMED_toNat]; omega)) j (by omega)
      have hpoly1 : PolyIs s1 c C := fun t ht => by
        rw [← hpoly t ht]
        exact coeff_congr hc (fun x h1 h2 => hf1 x (by unfold SPONGE_REGION at hcd ⊢; omega)
          (by rw [CONSUMED_toNat]; omega)) t ht
      generalize hv : s1.readU32 (c + (4 * j).toUInt64) = v
      have hvj : v.toNat = C[j]! := by rw [← hv, ← hcj]; rfl
      generalize hs2 : s1.writeU32 (c + (4 * i.toNat).toUInt64) v = s2
      rw [bind_storeU32]
      generalize hs3 : s2.writeU32 (c + (4 * j).toUInt64)
        (if b = true then Q - 1 else 1 : UInt64).toUInt32 = s3
      have hf13 : ∀ x : UInt64, (x.toNat < c.toNat ∨ c.toNat + 1024 ≤ x.toNat) → s3.mem x = s1.mem x :=
        fun x hx => by
          rw [← hs3, writeCoeff_mem _ _ hc _ (by omega) _ _ hx, ← hs2,
            writeCoeff_mem _ _ hc _ (by omega) _ _ hx]
      have hpoly3 : PolyIs s3 c ((C.set! i.toNat C[j]!).set! j
          (if b = true then q - 1 else 1)) := by
        intro t ht
        rw [← hs3, coeff_writeU32 _ _ hc _ _ (by omega) ht, ← hs2, coeff_writeU32 _ _ hc _ _ hi256 ht]
        by_cases htj : t = j
        · subst htj
          rw [ite_pos' rfl, getElem!_set!_same _ _ _ (by rw [Array.size_set!]; omega), signValue_toNat]
        · rw [ite_neg' htj, getElem!_set!_ne _ _ _ _ htj]
          by_cases hti : t = i.toNat
          · subst hti; rw [ite_pos' rfl, getElem!_set!_same _ _ _ (by omega), hvj]
          · rw [ite_neg' hti, getElem!_set!_ne _ _ _ _ hti, hpoly1 t ht]
      have hcons3 : s3.readU64 Heap.CONSUMED = p'.toUInt64 := by
        rw [← hcons1]
        exact readU64_congr (by rw [CONSUMED_toNat]; omega)
          (fun x h1 h2 => hf13 x (by rw [CONSUMED_toNat] at h1 h2; omega))
      have hsp3 : SpongeIs 136 s3 (squeezeS 136 p' (streamOf 136 seed)).2 :=
        spongeIs_congr (fun x h1 h2 => hf13 x (by unfold SPONGE_REGION at hcd h2; omega)) hsp1
      have hfr : BallFrame c s s3 := fun x a1 a2 a3 => by
        rw [hf13 x a2, hf1 x a1 (by rw [CONSUMED_toNat]; omega)]
      have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
      have key := ih s3 (i + 1) _ p' (by omega) (by omega)
        (by rw [Array.size_set!, Array.size_set!]; exact hsz) hp' hcons3 hsp3 hpoly3
      rw [hi1] at key
      revert key
      cases (List.range' (i.toNat + 1) fuel).foldlM (ballStep (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray h)
          ((C.set! i.toNat C[j]!).set! j (if b = true then q - 1 else 1), p') with
      | none => intro ⟨s', e'⟩; exact ⟨s', e'⟩
      | some r =>
        obtain ⟨C', _⟩ := r
        intro ⟨s', e', hP, hf'⟩
        exact ⟨s', e', hP, hfr.trans hf'⟩

/-- Zero bytes hold the zero polynomial. -/
theorem polyIs_zero (s : SvmState) (c : UInt64) (hc : c.toNat + 1024 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, c.toNat ≤ x.toNat → x.toNat < c.toNat + 1024 → s.mem x = 0) :
    PolyIs s c (Array.replicate 256 0) := by
  intro t ht
  have ha : (c + (4 * t).toUInt64).toNat = c.toNat + 4 * t := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  have hk : ∀ k : Nat, k < 4 → (c + (4 * t).toUInt64 + (OfNat.ofNat k : UInt64)).toNat =
      c.toNat + 4 * t + k := fun k hk => by
    rw [toNat_add_lit (by omega) (by omega), ha]
  have h0 := h _ (by rw [ha]; omega) (by rw [ha]; omega)
  have h1 := h _ (by rw [hk 1 (by decide)]; omega) (by rw [hk 1 (by decide)]; omega)
  have h2 := h _ (by rw [hk 2 (by decide)]; omega) (by rw [hk 2 (by decide)]; omega)
  have h3 := h _ (by rw [hk 3 (by decide)]; omega) (by rw [hk 3 (by decide)]; omega)
  unfold coeff
  rw [readU32_toNat, h0, h1, h2, h3]
  simp [ht]

/-- The first 8 squeezed bytes are the first 8 bytes of `H(seed, 221)`. -/
theorem signs_bytes (seed : Shake.Bytes) :
    (squeezeS 136 8 (streamOf 136 seed)).1 =
      ((H seed SAMPLE_IN_BALL_BYTES_MAX).toArray.extract 0 8).toList := by
  have w := squeezeS_window 136 0 8 SAMPLE_IN_BALL_BYTES_MAX (by decide) (streamOf 136 seed)
  rw [show squeezeS 136 0 (streamOf 136 seed) = ([], streamOf 136 seed) from rfl] at w
  unfold streamOf at w ⊢
  rw [squeeze_absorb 136 (Or.inl rfl) seed SAMPLE_IN_BALL_BYTES_MAX] at w
  rw [w, Array.toList_extract, H_eq]

/-- Algorithm 29 for ML-DSA-44, with the loop's step named. -/
theorem sampleInBall_eq (rho : Shake.Bytes) : MlDsa.sampleInBall ML_DSA_44 rho =
    ((List.range' 217 39).foldlM (ballStep (H rho SAMPLE_IN_BALL_BYTES_MAX).toArray
      (bytesToBits ((H rho SAMPLE_IN_BALL_BYTES_MAX).toArray.extract 0 8).toList))
      (Array.replicate 256 0, 8) >>= fun r => pure r.1) := rfl

/-- `sampleInBall c̃ c` writes `SampleInBall(c̃)` (Algorithm 29) to `c`, or fails with
`invalidSignature` when the specification reaches the Appendix C limit. -/
theorem sampleInBall_spec (cTilde c : UInt64) (hct : cTilde.toNat + 32 ≤ 2 ^ 64)
    (hctd : cTilde.toNat + 32 ≤ SP.toNat ∨ Heap.END.toNat ≤ cTilde.toNat)
    (hc : c.toNat + 1024 ≤ 2 ^ 64)
    (hcd : c.toNat + 1024 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ c.toNat)
    (hcs : c.toNat + 1024 ≤ Heap.SIGNS.toNat ∨ Heap.SIGNS.toNat + 16 ≤ c.toNat)
    (s : SvmState) :
    match MlDsa.sampleInBall ML_DSA_44 (s.readBytes cTilde 32) with
    | some C => ∃ s', MlDsaProgram.sampleInBall cTilde c s = .ok () s' ∧ PolyIs s' c C ∧
        BallFrame c s s'
    | none => ∃ s', MlDsaProgram.sampleInBall cTilde c s = .err MlDsaError.invalidSignature.err s' := by
  have hS : Heap.SIGNS.toNat = 12884911456 := rfl
  have hE : Heap.END.toNat = 12884911472 := rfl
  have hSP := SP_toNat
  have hr : Keccak.RATE_256.toNat = 136 ∨ Keccak.RATE_256.toNat = 168 := Or.inl rfl
  have hr' : Keccak.RATE_256.toNat = 136 := rfl
  have hP : POLY_BYTES.toNat = 1024 := rfl
  have hR : SPONGE_REGION = 512 := rfl
  have hct' : cTilde.toNat + 32 ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ cTilde.toNat := by
    rw [hE] at hctd; rw [hSP]; unfold SPONGE_REGION; omega
  obtain ⟨s1, e1, hs1, hf1⟩ := init_spec Keccak.RATE_256.toNat s
  obtain ⟨s2, e2, hs2, hl2, hf2⟩ := absorb_spec Keccak.RATE_256 hr cTilde C_TILDE_BYTES hct hct' s1
    initS hs1 (by rw [hr']; decide)
  obtain ⟨s3, e3, hs3, hf3⟩ := finish_spec Keccak.RATE_256 hr s2 _ hs2 hl2
  rw [MlDsaProgram.sampleInBall, bind_ok e1, bind_ok e2, bind_ok e3]
  have hrb : s1.readBytes cTilde 32 = s.readBytes cTilde 32 := hf1.readBytes hct hct'
  rw [show C_TILDE_BYTES.toNat = 32 from rfl, hrb, hr'] at hs3
  generalize s.readBytes cTilde 32 = seed at hs3 ⊢
  rw [show finishS 136 (absorbS 136 initS seed) = streamOf 136 seed from rfl, ← hr'] at hs3
  -- the sign bytes
  obtain ⟨s4, e4, hb4, hs4, hf4⟩ := squeeze_spec Keccak.RATE_256 hr Heap.SIGNS 8 (by rw [hS]; decide)
    (by rw [hS, hSP]; unfold SPONGE_REGION; decide) 8 s3 _ 0 rfl (by decide) hs3
  rw [bind_ok e4]
  rw [hr'] at hb4 hs4
  obtain ⟨s5, e5, h5⟩ := memset_run c 0 POLY_BYTES s4 hc
  rw [bind_ok e5, bind_storeU64, bind_loadU64]
  have hf45 : ∀ x : UInt64, (x.toNat < c.toNat ∨ c.toNat + 1024 ≤ x.toNat) → s5.mem x = s4.mem x :=
    fun x hx => by rw [h5, ite_neg' (by rw [hP]; omega)]
  have hs5 := spongeIs_congr (fun x h1 h2 => hf45 x (by omega)) hs4
  obtain ⟨hc6, hs6, hf6⟩ := storeConsumed s5 8 hs5
  generalize s5.writeU64 (Heap.CONSUMED + 0) 8 = s6 at hc6 hs6 hf6 ⊢
  have hpoly6 : PolyIs s6 c (Array.replicate 256 0) := polyIs_zero s6 c hc fun x h1 h2 => by
    rw [hf6 x (by rw [SP_toNat]; unfold SPONGE_REGION at hcd; omega)
      (by rw [CONSUMED_toNat]; omega), h5, ite_pos' (by rw [hP]; omega)]; rfl
  -- the signs word holds the first 8 bytes of `H`
  have hlen : (H seed SAMPLE_IN_BALL_BYTES_MAX).length = SAMPLE_IN_BALL_BYTES_MAX := by
    rw [H_eq, ← squeeze_absorb 136 (Or.inl rfl)]; exact squeezeS_length _ _ _
  have hL : ((H seed SAMPLE_IN_BALL_BYTES_MAX).toArray.extract 0 8).toList.length = 8 := by
    simp [hlen, SAMPLE_IN_BALL_BYTES_MAX]
  have hsg := sign_bit (s6.readU64 (Heap.SIGNS + 0)) _ hL (fun k hk => by
    rw [byteOf_readU64 _ _ _ hk, ← signs_bytes, ← hb4, readBytes_get _ _ _ _ hk]
    have ha : (Heap.SIGNS + 0 + k.toUInt64).toNat = Heap.SIGNS.toNat + k := by
      have hk' : k.toUInt64.toNat = k := by simp [Nat.toUInt64]; omega
      rw [UInt64.add_zero, UInt64.toNat_add, hk', hS]; exact Nat.mod_eq_of_lt (by omega)
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hf4
    rw [hf6 _ (by rw [ha]; omega) (by rw [ha, CONSUMED_toNat]; omega), hf45 _ (by rw [ha]; omega)])
  have key := ballLoop_spec seed c hc hcd hcs _ _ hsg 39 s6 (256 - TAU) (Array.replicate 256 0) 8
    rfl (by decide) (by simp) (by decide) hc6 hs6 hpoly6
  have hfr : BallFrame c s s6 := fun x a1 a2 a3 => by
    rw [hf6 x a1 (by rw [CONSUMED_toNat]; omega), hf45 x a2,
      hf4 x a1 (by rw [show (0 : UInt64).toNat = 0 from rfl, show (8 : UInt64).toNat = 8 from rfl]; omega),
      hf3 x a1, hf2 x a1, hf1 x a1]
  rw [sampleInBall_eq]
  revert key
  rw [show (256 - TAU).toNat = 217 from rfl]
  cases (List.range' 217 39).foldlM (ballStep (H seed SAMPLE_IN_BALL_BYTES_MAX).toArray
      (bytesToBits ((H seed SAMPLE_IN_BALL_BYTES_MAX).toArray.extract 0 8).toList))
      (Array.replicate 256 0, 8) with
  | none => intro ⟨s', e'⟩; exact ⟨s', e'⟩
  | some r =>
    obtain ⟨C', _⟩ := r
    intro ⟨s', e', hP, hf'⟩
    exact ⟨s', e', hP, hfr.trans hf'⟩

end MlDsaProof
