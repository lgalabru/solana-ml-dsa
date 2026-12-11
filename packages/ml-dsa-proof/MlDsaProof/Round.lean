import MlDsaProof.Run

/-!
# One Keccak round

The sponge lives on the heap at `SP`. `view s i` reads its memory as 64-bit words: words 0 to 24
are the state's lanes `A`, 25 to 49 the temporary lanes `B`, 50 the block position, 51 to 55
`θ`'s column parities and `D`. A word store is a `upd` of the view, so a straight-line program
over the sponge (`Keccak.round`) runs to a view whose every word is an expression in the
starting words; `kstep` runs it one action at a time.

`round_spec`: the round leaves lane `i` equal to lane `i` of FIPS 202's `Rnd` (`Shake.round`),
keeps the block position, and writes nothing outside the sponge.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

/-- The sponge's address: `Heap.SPONGE`. -/
abbrev SP : UInt64 := Heap.SPONGE

/-- Bytes the sponge occupies, rounded up to a word count's worth. -/
abbrev SPONGE_REGION : Nat := 512

/-- `f` with word `k` replaced by `v`. -/
def upd (f : Nat → UInt64) (k : Nat) (v : UInt64) : Nat → UInt64 := fun i => if i = k then v else f i

theorem upd_same (f : Nat → UInt64) (k : Nat) (v : UInt64) : upd f k v k = v := by simp [upd]
theorem upd_ne (f : Nat → UInt64) (k i : Nat) (v : UInt64) (h : i ≠ k) : upd f k v i = f i := by
  simp [upd, h]

/-- The sponge's memory as 64 words: word `i` is at `SP + 8i`. -/
@[irreducible] def view (s : SvmState) (i : Nat) : UInt64 :=
  if i < 64 then s.readU64 (SP + (8 * i).toUInt64) else 0

theorem SP_toNat : SP.toNat = 12884901888 := rfl

theorem ofNat_toNat (n : Nat) (h : n < 2 ^ 64) : (OfNat.ofNat n : UInt64).toNat = n := by
  show (UInt64.ofNat n).toNat = n
  simp; omega

theorem readU64_view (s : SvmState) (c : UInt64) (h : c.toNat % 8 = 0 ∧ c.toNat < 512) :
    s.readU64 (SP + c) = view s (c.toNat / 8) := by
  unfold view; rw [ite_pos' (by omega)]; congr 1; congr 1
  apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]; omega

theorem view_writeU64 (s : SvmState) (c v : UInt64) (h : c.toNat % 8 = 0 ∧ c.toNat < 512) :
    view (s.writeU64 (SP + c) v) = upd (view s) (c.toNat / 8) v := by
  funext i
  have hSP := SP_toNat
  unfold view upd
  by_cases hi : i = c.toNat / 8
  · subst hi
    have : SP + (8 * (c.toNat / 8)).toUInt64 = SP + c := by
      congr 1; apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]; omega
    dsimp only
    rw [ite_pos' (by omega), this, ite_pos' rfl]; simp
  · dsimp only; rw [ite_neg' hi]
    by_cases hi' : i < 64
    · rw [ite_pos' hi', ite_pos' hi']
      apply readU64_writeU64_disjoint_span
      · rw [UInt64.toNat_add]; simp; omega
      · rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
      · unfold spansDisjoint
        rw [UInt64.toNat_add, UInt64.toNat_add]; simp [Nat.toUInt64]
        omega
    · rw [ite_neg' hi', ite_neg' hi']

/-- `readU64_view` for a literal offset, with its side condition over `Nat`. -/
theorem readU64_view' (s : SvmState) (n : Nat) (h : n % 8 = 0 ∧ n < 512) :
    s.readU64 (SP + (no_index (OfNat.ofNat n : UInt64))) = view s (n / 8) := by
  rw [readU64_view s _ (by rw [ofNat_toNat n (by omega)]; exact h), ofNat_toNat n (by omega)]

/-- `view_writeU64` for a literal offset. -/
theorem view_writeU64' (s : SvmState) (n : Nat) (v : UInt64) (h : n % 8 = 0 ∧ n < 512) :
    view (s.writeU64 (SP + (no_index (OfNat.ofNat n : UInt64))) v) = upd (view s) (n / 8) v := by
  rw [view_writeU64 s _ v (by rw [ofNat_toNat n (by omega)]; exact h), ofNat_toNat n (by omega)]

theorem bind_load_view {β} (n : Nat) (f : UInt64 → SolanaM β) (s : SvmState)
    (h : n % 8 = 0 ∧ n < 512) :
    (loadU64 SP (no_index (OfNat.ofNat n : UInt64)) >>= f) s = f (view s (n / 8)) s := by
  rw [bind_loadU64, readU64_view' s n h]

/-- One action of a straight-line program over the sponge's words: reassociate, load (resolving
the loaded word to the starting words at once), or store. -/
macro "kstep" : tactic => `(tactic| first
  | rw [bind_assoc_run]
  | rw [bind_pure_run]
  | (rw [bind_load_view _ _ _ (by decide)];
     simp (disch := decide) only [view_writeU64', upd_same, upd_ne, Nat.reduceDiv])
  | rw [bind_storeU64]
  | rw [storeU64_run])

/-! ### Frames -/

/-- `s'` agrees with `s` everywhere outside the sponge. -/
def SpongeFrame (s s' : SvmState) : Prop :=
  ∀ a : UInt64, (a.toNat < SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat) → s'.mem a = s.mem a

theorem SpongeFrame.refl (s : SvmState) : SpongeFrame s s := fun _ _ => rfl

theorem SpongeFrame.trans {s1 s2 s3 : SvmState} (h12 : SpongeFrame s1 s2) (h23 : SpongeFrame s2 s3) :
    SpongeFrame s1 s3 := fun a ha => (h23 a ha).trans (h12 a ha)

theorem SpongeFrame.writeU64 {s s' : SvmState} (n : Nat) (v : UInt64) (h : n + 8 ≤ 512)
    (hf : SpongeFrame s s') : SpongeFrame s (s'.writeU64 (SP + (OfNat.ofNat n : UInt64)) v) := by
  intro a ha
  have hn := ofNat_toNat n (by omega)
  rw [mem_writeU64_outside_span _ _ _ _ (by rw [UInt64.toNat_add, hn, SP_toNat]; omega)
    (by unfold inSpan; rw [UInt64.toNat_add, hn]; have := SP_toNat; unfold SPONGE_REGION at ha
        simp; omega)]
  exact hf a ha

/-! ### The round -/

/-- The 25 state lanes. -/
def lanesOf (s : SvmState) : Array UInt64 := (List.range 25).toArray.map (view s)

theorem lanesOf_get (s : SvmState) (i : Nat) (h : i < 25) : (lanesOf s)[i]! = view s i :=
  getElem!_map_range _ _ _ h

theorem xor_ones (x : UInt64) : x ^^^ Keccak.ONES = ~~~x := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_not, Keccak.ONES]
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 by decide]
  exact BitVec.xor_allOnes

theorem rhoOffsets_eq : Shake.rhoOffsets = #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25,
    39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14] := by decide +kernel

/-- The offsets one by one, for rewriting. -/
theorem rho_0 : Shake.rhoOffsets[0]! = 0 := by rw [rhoOffsets_eq]; rfl
theorem rho_1 : Shake.rhoOffsets[1]! = 1 := by rw [rhoOffsets_eq]; rfl
theorem rho_2 : Shake.rhoOffsets[2]! = 62 := by rw [rhoOffsets_eq]; rfl
theorem rho_3 : Shake.rhoOffsets[3]! = 28 := by rw [rhoOffsets_eq]; rfl
theorem rho_4 : Shake.rhoOffsets[4]! = 27 := by rw [rhoOffsets_eq]; rfl
theorem rho_5 : Shake.rhoOffsets[5]! = 36 := by rw [rhoOffsets_eq]; rfl
theorem rho_6 : Shake.rhoOffsets[6]! = 44 := by rw [rhoOffsets_eq]; rfl
theorem rho_7 : Shake.rhoOffsets[7]! = 6 := by rw [rhoOffsets_eq]; rfl
theorem rho_8 : Shake.rhoOffsets[8]! = 55 := by rw [rhoOffsets_eq]; rfl
theorem rho_9 : Shake.rhoOffsets[9]! = 20 := by rw [rhoOffsets_eq]; rfl
theorem rho_10 : Shake.rhoOffsets[10]! = 3 := by rw [rhoOffsets_eq]; rfl
theorem rho_11 : Shake.rhoOffsets[11]! = 10 := by rw [rhoOffsets_eq]; rfl
theorem rho_12 : Shake.rhoOffsets[12]! = 43 := by rw [rhoOffsets_eq]; rfl
theorem rho_13 : Shake.rhoOffsets[13]! = 25 := by rw [rhoOffsets_eq]; rfl
theorem rho_14 : Shake.rhoOffsets[14]! = 39 := by rw [rhoOffsets_eq]; rfl
theorem rho_15 : Shake.rhoOffsets[15]! = 41 := by rw [rhoOffsets_eq]; rfl
theorem rho_16 : Shake.rhoOffsets[16]! = 45 := by rw [rhoOffsets_eq]; rfl
theorem rho_17 : Shake.rhoOffsets[17]! = 15 := by rw [rhoOffsets_eq]; rfl
theorem rho_18 : Shake.rhoOffsets[18]! = 21 := by rw [rhoOffsets_eq]; rfl
theorem rho_19 : Shake.rhoOffsets[19]! = 8 := by rw [rhoOffsets_eq]; rfl
theorem rho_20 : Shake.rhoOffsets[20]! = 18 := by rw [rhoOffsets_eq]; rfl
theorem rho_21 : Shake.rhoOffsets[21]! = 2 := by rw [rhoOffsets_eq]; rfl
theorem rho_22 : Shake.rhoOffsets[22]! = 61 := by rw [rhoOffsets_eq]; rfl
theorem rho_23 : Shake.rhoOffsets[23]! = 56 := by rw [rhoOffsets_eq]; rfl
theorem rho_24 : Shake.rhoOffsets[24]! = 14 := by rw [rhoOffsets_eq]; rfl

theorem shake_rotl (x : UInt64) (r : Nat) (h : 0 < r ∧ r < 64) :
    Shake.rotl x r = Keccak.rotl x (OfNat.ofNat r) := by
  unfold Shake.rotl Keccak.rotl
  rw [ite_neg' (by omega), Nat.mod_eq_of_lt h.2]
  have hr : (OfNat.ofNat r : UInt64).toNat = r := ofNat_toNat r (by omega)
  have h1 : r.toUInt64 = (OfNat.ofNat r : UInt64) := by
    apply UInt64.toNat_inj.mp; rw [hr]; simp [Nat.toUInt64]; omega
  have h2 : (64 - r).toUInt64 = 64 - (OfNat.ofNat r : UInt64) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [hr, show (64 : UInt64).toNat = 64 from rfl]; omega)), hr,
      show (64 : UInt64).toNat = 64 from rfl]
    simp [Nat.toUInt64]; omega
  rw [h1, h2]

theorem shake_rotl_zero (x : UInt64) : Shake.rotl x 0 = x := by simp [Shake.rotl]

set_option maxHeartbeats 8000000 in
/-- `Keccak.round` computes `Rnd` (FIPS 202, Section 3.3) on the lanes at `SP`. -/
theorem round_spec (s : SvmState) (ir : Nat) :
    ∃ s', Keccak.round SP (Shake.roundConstant ir) s = .ok () s' ∧
      (∀ i, i < 25 → view s' i = (Shake.round (lanesOf s) ir)[i]!) ∧
      view s' 50 = view s 50 ∧ SpongeFrame s s' := by
  simp only [Keccak.round, Keccak.column, Keccak.rhoPi, Keccak.chiRow, Keccak.B_OFFSET,
    Keccak.D_OFFSET, UInt64.reduceAdd, UInt64.reduceMul]
  repeat kstep
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
        i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (config := { decide := true }) (disch := first | decide | simp) only [view_writeU64', upd_same, upd_ne, Nat.reduceDiv,
        Shake.round, Shake.iota, Shake.chi, Shake.pi, Shake.rho, Shake.theta, Shake.lane,
        Shake.LANES, getElem!_map_range, getElem!_set!_ne, getElem!_set!_same, Nat.reduceMod,
        Nat.reduceAdd, Nat.reduceMul, lanesOf, rho_0, rho_1, rho_2, rho_3, rho_4, rho_5, rho_6, rho_7, rho_8, rho_9, rho_10, rho_11, rho_12, rho_13, rho_14, rho_15, rho_16, rho_17, rho_18, rho_19, rho_20, rho_21, rho_22, rho_23, rho_24,
        xor_ones, ite_false, ite_true, shake_rotl_zero]
      simp (disch := decide) only [shake_rotl]
  · simp (disch := decide) only [view_writeU64', upd_ne, Nat.reduceDiv]
  · repeat (first | exact SpongeFrame.refl s | apply SpongeFrame.writeU64 _ _ (by decide))

end MlDsaProof
