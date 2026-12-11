import MlDsaProof.SpongeBytes
import MlDsaProof.KeccakF

/-!
# Absorbing

`Keccak.absorbLoop` absorbs a run of bytes into the sponge: a lane at a time when the position is
lane-aligned and eight bytes remain, else a byte at a time, permuting when a block fills. Either
way it computes `absorbS`, the byte-at-a-time model, over the bytes it reads.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

/-! ### Reading bytes -/

theorem readBytes_add (s : SvmState) (a : UInt64) (m n : Nat) :
    s.readBytes a (m + n) = s.readBytes a m ++ s.readBytes (a + m.toUInt64) n := by
  induction m generalizing a with
  | zero => simp [SvmState.readBytes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [SvmState.readBytes, List.cons_append, ih (a + 1)]
    congr 2
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, Nat.toUInt64]
    omega

/-- The eight bytes a word load reads, as the word's bytes. -/
theorem readBytes_eight (s : SvmState) (a : UInt64) :
    s.readBytes a 8 = (List.range 8).map (byteOf (s.readU64 a)) := by
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map,
    byteOf_readU64 _ _ _ (by decide : 0 < 8), byteOf_readU64 _ _ _ (by decide : 1 < 8),
    byteOf_readU64 _ _ _ (by decide : 2 < 8), byteOf_readU64 _ _ _ (by decide : 3 < 8),
    byteOf_readU64 _ _ _ (by decide : 4 < 8), byteOf_readU64 _ _ _ (by decide : 5 < 8),
    byteOf_readU64 _ _ _ (by decide : 6 < 8), byteOf_readU64 _ _ _ (by decide : 7 < 8),
    SvmState.readBytes, SvmState.readU8, UInt64.add_assoc, UInt64.reduceAdd,
    show Nat.toUInt64 0 = 0 from rfl, show Nat.toUInt64 1 = 1 from rfl,
    show Nat.toUInt64 2 = 2 from rfl, show Nat.toUInt64 3 = 3 from rfl,
    show Nat.toUInt64 4 = 4 from rfl, show Nat.toUInt64 5 = 5 from rfl,
    show Nat.toUInt64 6 = 6 from rfl, show Nat.toUInt64 7 = 7 from rfl, UInt64.add_zero]

/-- Bytes outside the sponge read the same after a step that only wrote the sponge. -/
theorem SpongeFrame.readBytes {s s' : SvmState} (h : SpongeFrame s s') {a : UInt64} {n : Nat}
    (hnw : a.toNat + n ≤ 2 ^ 64) (hout : a.toNat + n ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat) :
    s'.readBytes a n = s.readBytes a n :=
  SvmState.readBytes_eq_of_mem_eq _ _ _ _ hnw (fun x h1 h2 => h x (by omega))

/-! ### The model, eight bytes at a time -/

theorem absorbByteS_mid (rate : Nat) (A : Array UInt64) (q : Nat) (b : UInt8) (h : q + 1 ≠ rate) :
    absorbByteS rate ⟨A, q⟩ b = ⟨xorByte A q b, q + 1⟩ := by
  simp [absorbByteS, h]

theorem absorbByteS_end (rate : Nat) (A : Array UInt64) (q : Nat) (b : UInt8) (h : q + 1 = rate) :
    absorbByteS rate ⟨A, q⟩ b = ⟨Shake.keccakF (xorByte A q b), 0⟩ := by
  simp [absorbByteS, h]

/-- Absorbing a word's eight bytes from a lane-aligned position XORs the word in, then permutes if
that filled the block. -/
theorem absorbS_word (rate : Nat) (st : Stream) (u : UInt64) (hp : st.pos + 8 ≤ rate) :
    absorbS rate st ((List.range 8).map (byteOf u)) =
      if st.pos + 8 = rate then ⟨Shake.keccakF (xorWord st.lanes st.pos u), 0⟩
      else ⟨xorWord st.lanes st.pos u, st.pos + 8⟩ := by
  obtain ⟨A, p⟩ := st
  simp only at hp
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map, absorbS,
    List.foldl, xorWord]
  by_cases h : p + 8 = rate
  · simp (disch := omega) only [absorbByteS_mid, absorbByteS_end, ite_pos' h, Nat.add_zero,
      Nat.add_assoc, Nat.reduceAdd]
  · simp (disch := omega) only [absorbByteS_mid, ite_neg' h, Nat.add_zero, Nat.add_assoc,
      Nat.reduceAdd]

/-! ### The loop -/

theorem u64_eq_of_toNat {a : UInt64} {n : Nat} (h : a.toNat = n) : a = n.toUInt64 := by
  apply UInt64.toNat_inj.mp; rw [h]; simp [Nat.toUInt64]; have := a.toNat_lt; omega

theorem toNat_add_small {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + k.toUInt64).toNat = a.toNat + k := by
  rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega

theorem toNat_add_lit {a : UInt64} {k : Nat} (hk : k < 2 ^ 64) (h : a.toNat + k < 2 ^ 64) :
    (a + (OfNat.ofNat k : UInt64)).toNat = a.toNat + k := by
  rw [UInt64.toNat_add, ofNat_toNat k hk]; omega

/-- The position word after storing the loop's register back. -/
theorem lanesOf_writePos (s : SvmState) (v : UInt64) :
    lanesOf (s.writeU64 (SP + 400) v) = lanesOf s := by
  apply lanes_ext (lanesOf_size' _) (lanesOf_size' _)
  intro j hj
  rw [lanesOf_get _ _ hj, lanesOf_get _ _ hj, view_writeU64' s 400 v (by decide),
    upd_ne _ _ _ _ (by omega)]

theorem view_writePos (s : SvmState) (v : UInt64) : view (s.writeU64 (SP + 400) v) 50 = v := by
  rw [view_writeU64' s 400 v (by decide)]; rfl

theorem SpongeFrame.writeU64' {s s' : SvmState} (p : Nat) (v : UInt64) (h : p + 8 ≤ 512)
    (hf : SpongeFrame s s') : SpongeFrame s (s'.writeU64 (SP + p.toUInt64) v) := by
  have := SpongeFrame.writeU64 (s := s) (s' := s') p v h hf
  rwa [show (OfNat.ofNat p : UInt64) = p.toUInt64 from rfl] at this

/-- What `absorbLoop` leaves: the model's lanes and position after the bytes it read. -/
def Absorbed (rate : Nat) (s s' : SvmState) (st : Stream) (bytes : Shake.Bytes) : Prop :=
  lanesOf s' = (absorbS rate st bytes).lanes ∧ view s' 50 = (absorbS rate st bytes).pos.toUInt64 ∧
    (absorbS rate st bytes).pos < rate ∧ SpongeFrame s s'

theorem absorbS_pos_lt (rate : Nat) (hr : 0 < rate) (st : Stream) (h : st.pos < rate)
    (bs : Shake.Bytes) : (absorbS rate st bs).pos < rate := by
  induction bs generalizing st with
  | nil => exact h
  | cons b bs ih =>
    apply ih
    unfold absorbByteS
    split
    · exact hr
    · simp only; omega

set_option maxHeartbeats 1000000 in
/-- `Keccak.absorbLoop` absorbs the bytes `src[i … len − 1]`, from block position `pos`. -/
theorem absorbLoop_spec (rate : UInt64) (hr : rate.toNat = 136 ∨ rate.toNat = 168)
    (src len : UInt64) (hnw : src.toNat + len.toNat ≤ 2 ^ 64)
    (hout : src.toNat + len.toNat ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ src.toNat) :
    ∀ (n : Nat) (s : SvmState) (st : Stream) (pos i : UInt64),
      len.toNat - i.toNat = n → i.toNat ≤ len.toNat → lanesOf s = st.lanes →
      st.pos = pos.toNat → pos.toNat < rate.toNat →
      ∃ s', Keccak.absorbLoop SP src rate len pos i s = .ok () s' ∧
        Absorbed rate.toNat s s' st (s.readBytes (src + i) n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s st pos i hn hi hl hp hpr
  have hSP := SP_toNat
  rw [Keccak.absorbLoop]
  by_cases hlt : i < len
  · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
    rw [dite_pos' hlt]
    by_cases hc : (pos &&& 7 == 0 && len - i ≥ 8) = true
    · -- a lane at a time
      rw [ite_pos' hc]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hal : pos.toNat % 8 = 0 := by
        have := congrArg UInt64.toNat hc1
        rw [UInt64.toNat_and] at this
        have h7 : pos.toNat &&& 7 = 0 := by simpa using this
        rwa [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h7
      have h8 : 8 ≤ n := by
        have := UInt64.le_iff_toNat_le.mp hc2
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)] at this; simp at this; omega
      have hpos8 : pos.toNat + 8 ≤ rate.toNat := by omega
      rw [bind_loadU64, bind_loadU64, bind_storeU64]
      have hpv : pos = (pos.toNat).toUInt64 := u64_eq_of_toNat rfl
      have hread : s.readU64 (SP + pos) = view s (pos.toNat / 8) := by
        rw [view_eq _ _ (by omega)]; congr 2
        apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]; omega
      rw [hread]
      generalize hu : s.readU64 (src + i) = u
      have hl1 : lanesOf (s.writeU64 (SP + pos) (view s (pos.toNat / 8) ^^^ u)) =
          xorWord st.lanes st.pos u := by
        have := lanesOf_writeU64_xor s pos.toNat (by omega) hal u
        rw [← hpv] at this; rw [this, hl, hp]
      have hf1 : SpongeFrame s (s.writeU64 (SP + pos) (view s (pos.toNat / 8) ^^^ u)) := by
        have := SpongeFrame.writeU64' (s := s) pos.toNat (view s (pos.toNat / 8) ^^^ u) (by omega)
          (SpongeFrame.refl s)
        rwa [← hpv] at this
      generalize hs1 : s.writeU64 (SP + pos) (view s (pos.toNat / 8) ^^^ u) = s1 at hl1 hf1
      -- the model: the first eight bytes are `u`'s
      have hbytes : s.readBytes (src + i) n =
          (List.range 8).map (byteOf u) ++ s.readBytes (src + i + (8 : Nat).toUInt64) (n - 8) := by
        rw [show n = 8 + (n - 8) by omega, readBytes_add, readBytes_eight, hu]
        simp
      have hmodel := absorbS_word rate.toNat st u (by omega)
      have hlen := len.toNat_lt
      have hi8 : (i + 8).toNat = i.toNat + 8 := toNat_add_lit (k := 8) (by decide) (by omega)
      have hp8 : (pos + 8).toNat = pos.toNat + 8 := toNat_add_lit (k := 8) (by decide) (by omega)
      have haddr : src + i + (8 : Nat).toUInt64 = src + (i + 8) := by
        rw [UInt64.add_assoc]; rfl
      by_cases he : pos + 8 == rate
      · have he' : pos.toNat + 8 = rate.toNat := by
          have := congrArg UInt64.toNat (beq_iff_eq.mp he)
          rw [hp8] at this; exact this
        rw [ite_pos' he]
        obtain ⟨s2, e2, hl2, hp2, hf2⟩ := keccakF_spec s1
        rw [bind_ok e2]
        obtain ⟨s3, e3, hA⟩ := ih (n - 8) (by omega) s2 ⟨Shake.keccakF (xorWord st.lanes st.pos u), 0⟩
          0 (i + 8) (by rw [hi8]; omega) (by rw [hi8]; omega) (by rw [hl2, hl1]) rfl
          (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
        refine ⟨s3, e3, ?_⟩
        rw [hbytes]; unfold Absorbed; rw [← absorbS_append, hmodel, ite_pos' (by omega), haddr]
        have hrb : s2.readBytes (src + (i + 8)) (n - 8) = s.readBytes (src + (i + 8)) (n - 8) := by
          apply (hf1.trans hf2).readBytes
          · rw [UInt64.toNat_add, hi8]; unfold SPONGE_REGION at hout; omega
          · rw [UInt64.toNat_add, hi8]; unfold SPONGE_REGION at hout ⊢; omega
        rw [← hrb]
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hf1.trans (hf2.trans hA.2.2.2)⟩
      · rw [ite_neg' he]
        have he' : pos.toNat + 8 ≠ rate.toNat := by
          intro h; apply he; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
          rw [hp8]; exact h
        clear he
        have a1 : len.toNat - (i + 8).toNat = n - 8 := by rw [hi8]; omega
        have a2 : (i + 8).toNat ≤ len.toNat := by rw [hi8]; omega
        have a3 : st.pos + 8 = (pos + 8).toNat := by rw [hp8, hp]
        have a4 : (pos + 8).toNat < rate.toNat := by rw [hp8]; omega
        have a0 : n - 8 < n := by omega
        generalize hpos' : pos + 8 = pos' at a3 a4
        generalize hi' : i + 8 = i' at a1 a2
        obtain ⟨s3, e3, hA⟩ := ih (n - 8) a0 s1 (Stream.mk (xorWord st.lanes st.pos u) (st.pos + 8))
          pos' i' a1 a2 (by rw [hl1]) a3 a4
        subst hpos' hi'
        refine ⟨s3, e3, ?_⟩
        rw [hbytes]; unfold Absorbed; rw [← absorbS_append, hmodel, ite_neg' (by omega), haddr]
        have hrb : s1.readBytes (src + (i + 8)) (n - 8) = s.readBytes (src + (i + 8)) (n - 8) := by
          apply hf1.readBytes
          · rw [UInt64.toNat_add, hi8]; unfold SPONGE_REGION at hout; omega
          · rw [UInt64.toNat_add, hi8]; unfold SPONGE_REGION at hout ⊢; omega
        rw [← hrb]
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hf1.trans hA.2.2.2⟩
    · -- a byte at a time
      rw [ite_neg' hc, bind_loadU8, bind_loadU8, bind_storeU8]
      have hlen := len.toNat_lt
      have hp200 : pos.toNat < 200 := by omega
      have hpv : pos = (pos.toNat).toUInt64 := u64_eq_of_toNat rfl
      have hr8 : s.readU8 (SP + pos) = s.mem (SP + pos) := rfl
      rw [hr8]
      generalize hb : s.readU8 (src + i) = b
      have hl1 : lanesOf (s.writeU8 (SP + pos) (s.mem (SP + pos) ^^^ b)) = xorByte st.lanes st.pos b := by
        have := lanesOf_writeU8 s pos.toNat hp200 b
        rw [← hpv] at this; rw [this, hl, hp]
      have hf1 : SpongeFrame s (s.writeU8 (SP + pos) (s.mem (SP + pos) ^^^ b)) := by
        have := SpongeFrame.writeU8 (s := s) (s' := s) pos.toNat (s.mem (SP + pos) ^^^ b) (by omega)
          (SpongeFrame.refl s)
        rwa [← hpv] at this
      generalize hs1 : s.writeU8 (SP + pos) (s.mem (SP + pos) ^^^ b) = s1 at hl1 hf1
      have hbytes : s.readBytes (src + i) n = b :: s.readBytes (src + (i + 1)) (n - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [SvmState.readBytes, hb, Nat.add_sub_cancel, UInt64.add_assoc]
      have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
      have hp1 : (pos + 1).toNat = pos.toNat + 1 := toNat_add_lit (k := 1) (by decide) (by omega)
      have hrb : ∀ t : SvmState, SpongeFrame s t →
          t.readBytes (src + (i + 1)) (n - 1) = s.readBytes (src + (i + 1)) (n - 1) := by
        intro t ht
        apply ht.readBytes
        · rw [UInt64.toNat_add, hi1]; omega
        · rw [UInt64.toNat_add, hi1]; unfold SPONGE_REGION at hout ⊢; omega
      have a0 : n - 1 < n := by omega
      have a1 : len.toNat - (i + 1).toNat = n - 1 := by rw [hi1]; omega
      have a2 : (i + 1).toNat ≤ len.toNat := by rw [hi1]; omega
      generalize hi' : i + 1 = i' at a1 a2 hrb hbytes
      rw [hbytes]
      unfold Absorbed
      rw [show ∀ xs, absorbS rate.toNat st (b :: xs) = absorbS rate.toNat (absorbByteS rate.toNat st b) xs
        from fun _ => rfl]
      by_cases he : pos + 1 == rate
      · have he' : pos.toNat + 1 = rate.toNat := by
          have := congrArg UInt64.toNat (beq_iff_eq.mp he)
          rw [hp1] at this; exact this
        rw [ite_pos' he]
        clear he
        obtain ⟨s2, e2, hl2, hp2, hf2⟩ := keccakF_spec s1
        rw [bind_ok e2]
        obtain ⟨s3, e3, hA⟩ := ih (n - 1) a0 s2 (Stream.mk (Shake.keccakF (xorByte st.lanes st.pos b)) 0)
          0 i' a1 a2 (by rw [hl2, hl1]) rfl (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
        refine ⟨s3, e3, ?_⟩
        rw [show absorbByteS rate.toNat st b = Stream.mk (Shake.keccakF (xorByte st.lanes st.pos b)) 0
          by unfold absorbByteS; rw [ite_pos' (by omega)], ← hrb s2 (hf1.trans hf2)]
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hf1.trans (hf2.trans hA.2.2.2)⟩
      · have he' : pos.toNat + 1 ≠ rate.toNat := by
          intro h; apply he; rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
          rw [hp1]; exact h
        rw [ite_neg' he]
        clear he
        have a3 : st.pos + 1 = (pos + 1).toNat := by rw [hp1, hp]
        have a4 : (pos + 1).toNat < rate.toNat := by rw [hp1]; omega
        generalize hpos' : pos + 1 = pos' at a3 a4
        obtain ⟨s3, e3, hA⟩ := ih (n - 1) a0 s1 (Stream.mk (xorByte st.lanes st.pos b) (st.pos + 1))
          pos' i' a1 a2 (by rw [hl1]) a3 a4
        refine ⟨s3, e3, ?_⟩
        rw [show absorbByteS rate.toNat st b = Stream.mk (xorByte st.lanes st.pos b) (st.pos + 1)
          by unfold absorbByteS; rw [ite_neg' (by omega)], ← hrb s1 hf1]
        exact ⟨hA.1, hA.2.1, hA.2.2.1, hf1.trans hA.2.2.2⟩
  · have hn0 : n = 0 := by have := UInt64.not_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp this; omega
    subst hn0
    rw [dite_neg' hlt, storeU64_run]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [lanesOf_writePos, hl]; rfl
    · rw [view_writePos]; simp [SvmState.readBytes, absorbS, hp]
    · simp [SvmState.readBytes, absorbS, hp, hpr]
    · exact SpongeFrame.writeU64 400 _ (by decide) (SpongeFrame.refl s)

end MlDsaProof
