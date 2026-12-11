import MlDsaProof.Absorb
import MlDsaProof.Memset

/-!
# The sponge's operations

`SpongeIs rate s st`: the sponge at `SP` in state `s` is the model's stream `st`. Each operation
of `MlDsaProgram.Keccak` takes it to the model's next stream: `init` to `initS`, `absorb` to
`absorbS`, `absorbByte` to `absorbByteS`, `finish` to `finishS`, `squeezeByte` and `squeeze` to
`squeezeByteS` and `squeezeS`. With `squeeze_absorb`, a run of them computes SHAKE.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

/-- The sponge in memory is the stream `st`: its lanes, and its position in the position word. -/
def SpongeIs (rate : Nat) (s : SvmState) (st : Stream) : Prop :=
  lanesOf s = st.lanes ∧ view s 50 = st.pos.toUInt64 ∧ st.pos ≤ rate

theorem view50_toNat {rate : Nat} {s : SvmState} {st : Stream} (h : SpongeIs rate s st)
    (hr : rate ≤ 200) : (view s 50).toNat = st.pos := by
  rw [h.2.1]; simp [Nat.toUInt64]; have := h.2.2; omega

theorem byteOf_zero (k : Nat) : byteOf 0 k = 0 := by simp [byteOf]

theorem zeroState_get (j : Nat) (h : j < 25) : Shake.zeroState[j]! = 0 := by
  simp [Shake.zeroState, h]

/-- `init` empties the sponge. -/
theorem init_spec (rate : Nat) (s : SvmState) :
    ∃ s', Keccak.init SP s = .ok () s' ∧ SpongeIs rate s' initS ∧ SpongeFrame s s' := by
  obtain ⟨s1, e1, h1⟩ := memset_run SP 0 200 s (by rw [SP_toNat]; decide)
  rw [Keccak.init, bind_ok e1, storeU64_run]
  refine ⟨_, rfl, ⟨?_, ?_, by simp [initS]⟩, ?_⟩
  · rw [lanesOf_writePos]
    apply lanes_ext (lanesOf_size' _) (by simp [initS, Shake.zeroState])
    intro j hj
    rw [lanesOf_get _ _ hj, show initS.lanes = Shake.zeroState from rfl, zeroState_get j hj]
    apply word_ext; intro k hk
    rw [byteOf_view _ _ _ (by omega) hk, h1, ite_pos' (by
      rw [SP_add_toNat _ (by omega)]; simp; omega), byteOf_zero]; rfl
  · rw [view_writePos]; rfl
  · apply SpongeFrame.writeU64 400 _ (by decide)
    intro a ha; rw [h1, ite_neg' (by rw [SP_toNat] at ha ⊢; unfold SPONGE_REGION at ha; simp; omega)]

theorem rate_bounds {rate : UInt64} (hr : rate.toNat = 136 ∨ rate.toNat = 168) :
    0 < rate.toNat ∧ rate.toNat ≤ 168 ∧ rate.toNat % 8 = 0 := by omega

/-- `absorb` absorbs the `len` bytes at `src`. -/
theorem absorb_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (src len : UInt64) (hnw : src.toNat + len.toNat ≤ 2 ^ 64)
    (hout : src.toNat + len.toNat ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ src.toNat)
    (s : SvmState) (st : Stream) (hs : SpongeIs rate.toNat s st) (hlt : st.pos < rate.toNat) :
    ∃ s', Keccak.absorb SP src rate len s = .ok () s' ∧
      SpongeIs rate.toNat s' (absorbS rate.toNat st (s.readBytes src len.toNat)) ∧
      (absorbS rate.toNat st (s.readBytes src len.toNat)).pos < rate.toNat ∧ SpongeFrame s s' := by
  have hb := rate_bounds hr
  rw [Keccak.absorb, bind_load_view 400 _ _ (by decide)]
  obtain ⟨s', e, hA⟩ := absorbLoop_spec rate hr src len hnw hout len.toNat s st (view s 50) 0
    (by simp) (by simp) hs.1 (by rw [view50_toNat hs (by omega)]) (by rw [view50_toNat hs (by omega)]; exact hlt)
  rw [show src + 0 = src from UInt64.add_zero src] at hA
  exact ⟨s', e, ⟨hA.1, hA.2.1, by have := hA.2.2.1; omega⟩, hA.2.2.1, hA.2.2.2⟩

theorem readU8_SP (s : SvmState) (pos : UInt64) : s.readU8 (SP + pos) = s.mem (SP + pos) := rfl

/-- `absorbByte` absorbs one byte. -/
theorem absorbByte_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (s : SvmState) (st : Stream) (hs : SpongeIs rate.toNat s st) (hlt : st.pos < rate.toNat)
    (b : UInt8) :
    ∃ s', Keccak.absorbByte SP rate b s = .ok () s' ∧
      SpongeIs rate.toNat s' (absorbByteS rate.toNat st b) ∧
      (absorbByteS rate.toNat st b).pos < rate.toNat ∧ SpongeFrame s s' := by
  have hb := rate_bounds hr
  have hp := view50_toNat hs (by omega)
  rw [Keccak.absorbByte, bind_load_view 400 _ _ (by decide)]
  simp only [Nat.reduceDiv]
  rw [bind_loadU8, bind_storeU8, readU8_SP]
  generalize hpos : view s 50 = pos at hp
  have hpv : pos = (st.pos).toUInt64 := by rw [← hp]; exact u64_eq_of_toNat rfl
  have hl1 := lanesOf_writeU8 s st.pos (by omega) b
  have hf1 := SpongeFrame.writeU8 (s := s) (s' := s) st.pos (s.mem (SP + st.pos.toUInt64) ^^^ b)
    (by omega) (SpongeFrame.refl s)
  rw [← hpv] at hl1 hf1
  generalize hs1 : s.writeU8 (SP + pos) (s.mem (SP + pos) ^^^ b) = s1 at hl1 hf1
  have hp1 : (pos + 1).toNat = st.pos + 1 := by rw [toNat_add_lit (k := 1) (by decide) (by omega), hp]
  by_cases he : pos + 1 == rate
  · have he' : st.pos + 1 = rate.toNat := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp he); rwa [hp1] at this
    rw [ite_pos' he]; clear he
    obtain ⟨s2, e2, hl2, _, hf2⟩ := keccakF_spec s1
    rw [bind_ok e2, storeU64_run]
    have hm : absorbByteS rate.toNat st b = ⟨Shake.keccakF (xorByte st.lanes st.pos b), 0⟩ := by
      unfold absorbByteS; rw [ite_pos' he']
    rw [hm, ← hs.1]
    refine ⟨_, rfl, ⟨?_, ?_, by simp⟩, by simp; omega, ?_⟩
    · rw [lanesOf_writePos, hl2, hl1, hs.1]
    · rw [view_writePos]; rfl
    · exact hf1.trans (hf2.trans (SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl _)))
  · have he' : st.pos + 1 ≠ rate.toNat := by
      intro h; apply he; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [hp1]; exact h
    rw [ite_neg' he, storeU64_run]; clear he
    have hm : absorbByteS rate.toNat st b = ⟨xorByte st.lanes st.pos b, st.pos + 1⟩ := by
      unfold absorbByteS; rw [ite_neg' he']
    rw [hm, ← hs.1]
    refine ⟨_, rfl, ⟨?_, ?_, by simp; omega⟩, by simp; omega, ?_⟩
    · rw [lanesOf_writePos, hl1, hs.1]
    · rw [view_writePos]; apply u64_eq_of_toNat; simpa using hp1
    · exact hf1.trans (SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl _))

/-- `finish` pads and permutes: the model's `finishS`. -/
theorem finish_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (s : SvmState) (st : Stream) (hs : SpongeIs rate.toNat s st) (hlt : st.pos < rate.toNat) :
    ∃ s', Keccak.finish SP rate s = .ok () s' ∧ SpongeIs rate.toNat s' (finishS rate.toNat st) ∧
      SpongeFrame s s' := by
  have hb := rate_bounds hr
  have hp := view50_toNat hs (by omega)
  rw [Keccak.finish, bind_load_view 400 _ _ (by decide)]
  simp only [Nat.reduceDiv]
  rw [bind_loadU8, bind_storeU8, readU8_SP]
  generalize hpos : view s 50 = pos at hp
  have hpv : pos = (st.pos).toUInt64 := by rw [← hp]; exact u64_eq_of_toNat rfl
  have hl1 := lanesOf_writeU8 s st.pos (by omega) 0x1F
  have hf1 := SpongeFrame.writeU8 (s := s) (s' := s) st.pos (s.mem (SP + st.pos.toUInt64) ^^^ 0x1F)
    (by omega) (SpongeFrame.refl s)
  rw [← hpv] at hl1 hf1
  generalize hs1 : s.writeU8 (SP + pos) (s.mem (SP + pos) ^^^ 0x1F) = s1 at hl1 hf1
  rw [bind_loadU8, bind_storeU8, readU8_SP]
  have hrv : rate - 1 = (rate.toNat - 1).toUInt64 := by
    apply u64_eq_of_toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have hl2 := lanesOf_writeU8 s1 (rate.toNat - 1) (by omega) 0x80
  have hf2 := SpongeFrame.writeU8 (s := s1) (s' := s1) (rate.toNat - 1)
    (s1.mem (SP + (rate.toNat - 1).toUInt64) ^^^ 0x80) (by omega) (SpongeFrame.refl s1)
  rw [← hrv] at hl2 hf2
  generalize hs2 : s1.writeU8 (SP + (rate - 1)) (s1.mem (SP + (rate - 1)) ^^^ 0x80) = s2 at hl2 hf2
  obtain ⟨s3, e3, hl3, _, hf3⟩ := keccakF_spec s2
  rw [bind_ok e3, storeU64_run]
  refine ⟨_, rfl, ⟨?_, ?_, by simp [finishS]⟩, ?_⟩
  · rw [lanesOf_writePos, hl3, hl2, hl1, hs.1]; rfl
  · rw [view_writePos]; rfl
  · exact hf1.trans (hf2.trans (hf3.trans (SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl _))))

/-- `squeezeByte` returns the model's next byte and moves the stream on. -/
theorem squeezeByte_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (s : SvmState) (st : Stream) (hs : SpongeIs rate.toNat s st) :
    ∃ s', Keccak.squeezeByte SP rate s = .ok (squeezeByteS rate.toNat st).1.toUInt64 s' ∧
      SpongeIs rate.toNat s' (squeezeByteS rate.toNat st).2 ∧ SpongeFrame s s' := by
  have hb := rate_bounds hr
  have hp := view50_toNat hs (by omega)
  rw [Keccak.squeezeByte, bind_load_view 400 _ _ (by decide)]
  simp only [Nat.reduceDiv]
  generalize hpos : view s 50 = pos at hp
  have hpv : pos = (st.pos).toUInt64 := by rw [← hp]; exact u64_eq_of_toNat rfl
  by_cases he : pos == rate
  · have he' : st.pos = rate.toNat := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp he); rwa [hp] at this
    rw [ite_pos' he]; clear he
    obtain ⟨s1, e1, hl1, _, hf1⟩ := keccakF_spec s
    rw [bind_ok e1, bind_storeU64, bind_loadU8]
    have hm : squeezeByteS rate.toNat st =
        (stateByte (Shake.keccakF st.lanes) 0, ⟨Shake.keccakF st.lanes, 1⟩) := by
      unfold squeezeByteS; rw [ite_pos' he']
    rw [hm]
    have hbyte : (s1.writeU64 (SP + 400) 1).readU8 (SP + 0) = stateByte (Shake.keccakF st.lanes) 0 := by
      rw [← hs.1, ← hl1]
      have := stateByte_lanesOf (s1.writeU64 (SP + 400) 1) 0 (by decide)
      rw [lanesOf_writePos] at this
      rw [this]; rfl
    rw [hbyte]
    refine ⟨_, rfl, ⟨?_, ?_, by simp; omega⟩, ?_⟩
    · rw [lanesOf_writePos, hl1, hs.1]
    · rw [view_writePos]; rfl
    · exact hf1.trans (SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl _))
  · have he' : st.pos ≠ rate.toNat := by
      intro h; apply he; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [hp]; exact h
    have hlt : st.pos < rate.toNat := by have := hs.2.2; omega
    rw [ite_neg' he, bind_storeU64, bind_loadU8]; clear he
    have hm : squeezeByteS rate.toNat st = (stateByte st.lanes st.pos, ⟨st.lanes, st.pos + 1⟩) := by
      unfold squeezeByteS; rw [ite_neg' he']
    rw [hm]
    have hbyte : (s.writeU64 (SP + 400) (pos + 1)).readU8 (SP + pos) = stateByte st.lanes st.pos := by
      rw [← hs.1]
      have := stateByte_lanesOf (s.writeU64 (SP + 400) (pos + 1)) st.pos (by omega)
      rw [lanesOf_writePos, ← hpv] at this
      rw [this]; rfl
    rw [hbyte]
    have hp1 : (pos + 1).toNat = st.pos + 1 := by rw [toNat_add_lit (k := 1) (by decide) (by omega), hp]
    refine ⟨_, rfl, ⟨?_, ?_, by simp; omega⟩, ?_⟩
    · rw [lanesOf_writePos, hs.1]
    · rw [view_writePos]; apply u64_eq_of_toNat; simpa using hp1
    · exact SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl _)

/-- `s'` agrees with `s` outside the sponge and outside `[lo, hi)`. -/
def FrameExcept (lo hi : Nat) (s s' : SvmState) : Prop :=
  ∀ a : UInt64, (a.toNat < SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat) →
    (a.toNat < lo ∨ hi ≤ a.toNat) → s'.mem a = s.mem a

theorem toUInt8_toUInt64 (b : UInt8) : b.toUInt64.toUInt8 = b := by
  apply UInt8.toNat_inj.mp; simp

set_option maxHeartbeats 1000000 in
/-- `squeeze` writes the model's next `len − i` bytes to `out + i …`. -/
theorem squeeze_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (out len : UInt64) (hnw : out.toNat + len.toNat ≤ 2 ^ 64)
    (hout : out.toNat + len.toNat ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ out.toNat) :
    ∀ (n : Nat) (s : SvmState) (st : Stream) (i : UInt64),
      len.toNat - i.toNat = n → i.toNat ≤ len.toNat → SpongeIs rate.toNat s st →
      ∃ s', Keccak.squeeze SP out rate len i s = .ok () s' ∧
        s'.readBytes (out + i) n = (squeezeS rate.toNat n st).1 ∧
        SpongeIs rate.toNat s' (squeezeS rate.toNat n st).2 ∧
        FrameExcept (out.toNat + i.toNat) (out.toNat + len.toNat) s s' := by
  intro n
  induction n with
  | zero =>
    intro s st i hn hi hs
    rw [Keccak.squeeze, dite_neg' (by intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega)]
    exact ⟨s, rfl, rfl, hs, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro s st i hn hi hs
    have hlen := len.toNat_lt
    have hlt : i < len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [Keccak.squeeze, dite_pos' hlt]
    obtain ⟨s1, e1, hs1, hf1⟩ := squeezeByte_spec rate hr s st hs
    rw [bind_ok e1, bind_storeU8, toUInt8_toUInt64]
    generalize hb : (squeezeByteS rate.toNat st).1 = b at hs1
    have hoi : (out + i).toNat = out.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
    generalize hs2 : s1.writeU8 (out + i) b = s2
    have hsp2 : SpongeIs rate.toNat s2 (squeezeByteS rate.toNat st).2 := by
      have hsame : ∀ j, j < 64 → view s2 j = view s1 j := by
        intro j hj
        apply word_ext; intro k hk
        rw [byteOf_view _ _ _ hj hk, byteOf_view _ _ _ hj hk, ← hs2]
        apply mem_writeU8_ne
        intro e; have := congrArg UInt64.toNat e
        rw [SP_add_toNat _ (by omega), hoi] at this; unfold SPONGE_REGION at hout; omega
      refine ⟨?_, ?_, hs1.2.2⟩
      · rw [← hs1.1]; apply lanes_ext (lanesOf_size' _) (lanesOf_size' _)
        intro j hj; rw [lanesOf_get _ _ hj, lanesOf_get _ _ hj, hsame j (by omega)]
      · rw [hsame 50 (by decide)]; exact hs1.2.1
    obtain ⟨s3, e3, hb3, hs3, hf3⟩ := ih s2 _ (i + 1) (by rw [hi1]; omega) (by rw [hi1]; omega) hsp2
    refine ⟨s3, e3, ?_, ?_, ?_⟩
    · show s3.mem (out + i) :: s3.readBytes (out + i + 1) n = _
      simp only [squeezeS]
      rw [hb, show out + i + 1 = out + (i + 1) from UInt64.add_assoc _ _ _, hb3]
      congr 1
      rw [hf3 (out + i) (by rw [hoi]; unfold SPONGE_REGION at hout ⊢; omega) (by rw [hoi, hi1]; omega),
        ← hs2]
      simp [SvmState.writeU8]
    · simpa [squeezeS] using hs3
    · intro a ha1 ha2
      rw [hf3 a ha1 (by rw [hi1]; omega), ← hs2, mem_writeU8_ne _ _ _ _ (by
        intro e; subst e; rw [hoi] at ha2; omega)]
      exact hf1 a ha1

end MlDsaProof
