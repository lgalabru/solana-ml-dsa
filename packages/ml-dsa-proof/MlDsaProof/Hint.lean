import MlDsaProof.Ntt
import MlDsaProof.Memset

/-!
# Hints, `UseHint` and `w1Encode`

`hintBitUnpack` (Algorithm 21) decodes the hint into one byte per coefficient, or fails as FIPS
204's `⊥`; `useHint` is Algorithm 40 (with Algorithm 36) for ML-DSA-44; `w1Row` applies it to a
row and packs the result (Algorithm 28).

The helper lemmas live in `MlDsaProof.Hint`. The loops are run by induction on the iterations
left, one step lemma per iteration; `UseHint` is checked by `omega` after both sides are written
over `r / 2γ2` and `r mod 2γ2`; the packing of four 6-bit values into three bytes is
`BitsToBytes` of their 24 bits.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- Memory at `hint` holds the hint `h`: byte `256 i + j` is 1 where `h[i][j]` is set, else 0. -/
def HintIs (s : SvmState) (hint : UInt64) (h : Array (Array Bool)) : Prop :=
  ∀ i, i < 4 → ∀ j, j < 256 → s.mem (hint + (256 * i + j).toUInt64) = if h[i]![j]! then 1 else 0

/-- An address offset in a loop counter, as the `UInt64` of its value. -/
local macro "lin_u64" : tactic =>
  `(tactic| (apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; try omega))

namespace Hint

/-! ### Memory -/

/-- An address `a + k` that does not wrap around. -/
theorem addr_toNat (a : UInt64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + k.toUInt64).toNat = a.toNat + k := by
  rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega

/-- Two addresses `a + j`, `a + k` without wrap-around are equal exactly when `j = k`. -/
theorem addr_eq_iff (a : UInt64) (j k : Nat) (hj : a.toNat + j < 2 ^ 64) (hk : a.toNat + k < 2 ^ 64) :
    a + j.toUInt64 = a + k.toUInt64 ↔ j = k := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; rw [addr_toNat _ _ hj, addr_toNat _ _ hk] at this; omega
  · intro e; rw [e]

/-- A byte store changes only its own byte. -/
theorem mem_writeU8 (s : SvmState) (a x : UInt64) (v : UInt8) :
    (s.writeU8 a v).mem x = if x = a then v else s.mem x := by
  simp only [SvmState.writeU8, beq_iff_eq]

/-- `readBytes` byte by byte. -/
theorem readBytes_eq_map (s : SvmState) (a : UInt64) (n : Nat) :
    s.readBytes a n = (List.range n).map fun k => s.mem (a + k.toUInt64) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, SvmState.readBytes, ih, List.map_cons, List.map_map]
    congr 1
    · simp [SvmState.readU8]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    congr 1
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]; omega

/-- Byte `i` of the bytes read at `a` is the byte at `a + i`. -/
theorem readBytes_getElem! (s : SvmState) (a : UInt64) (k i : Nat) (hi : i < k) :
    (s.readBytes a k).toArray[i]! = s.mem (a + i.toUInt64) := by
  rw [readBytes_eq_map]; simp [hi]

/-- A `require` that holds hands over to the continuation. -/
theorem require_bind_pos {β} {c : Bool} (e : UInt64) (f : Unit → SolanaM β) (s : SvmState) (hc : c = true) :
    (SolanaM.require c e >>= f) s = f () s := by
  subst hc; rfl

/-- A `require` that fails fails the whole block, in the same state. -/
theorem require_bind_neg {β} {c : Bool} (e : UInt64) (f : Unit → SolanaM β) (s : SvmState) (hc : c = false) :
    (SolanaM.require c e >>= f) s = .err e s := by
  subst hc; rfl

/-- A byte widened to 64 bits is the `UInt64` of its value. -/
theorem u8_toUInt64 (b : UInt8) : b.toUInt64 = b.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]

/-- `push` keeps the entries before it. -/
theorem getElem!_push_lt {α} [Inhabited α] (A : Array α) (x : α) (r : Nat) (hr : r < A.size) :
    (A.push x)[r]! = A[r]! := by
  simp [getElem!_def, Array.getElem?_push, hr, Nat.ne_of_lt hr]

/-- `push` puts its value at the old size. -/
theorem getElem!_push_size {α} [Inhabited α] (A : Array α) (x : α) (r : Nat) (hr : r = A.size) :
    (A.push x)[r]! = x := by
  subst hr; simp

/-! ### `HintBitUnpack` (Algorithm 21) -/

/-- One position of Algorithm 21's inner loop (lines 8 to 12): positions strictly increase. -/
def rowStep (Y : Array UInt8) (first : Nat) (hi : Array Bool) (idx : Nat) : Option (Array Bool) := do
  if idx > first ∧ Y[idx - 1]! ≥ Y[idx]! then none
  pure (hi.set! (Y[idx]!).toNat true)

/-- One polynomial of Algorithm 21 (lines 4 to 13), from the running count `index`. -/
def rowsStep (Y : Array UInt8) : Array (Array Bool) × Nat → Nat → Option (Array (Array Bool) × Nat) :=
  fun (h, index) i => do
    let bound := (Y[80 + i]!).toNat
    if bound < index ∨ bound > 80 then none
    let first := index
    let hi ← (List.range' first (bound - first)).foldlM (init := Array.replicate n false) (rowStep Y first)
    pure (h.push hi, bound)

/-- Algorithm 21 for ML-DSA-44 with the loops named. -/
theorem hintBitUnpack_eq (ys : List UInt8) :
    MlDsa.hintBitUnpack ML_DSA_44 ys = (do
      let (h, index) ← (List.range 4).foldlM (init := (#[], 0)) (rowsStep ys.toArray)
      if (List.range' index (80 - index)).any (fun i => ys.toArray[i]! ≠ 0) then none
      pure h) :=
  rfl

/-- `rowStep` without the `do` notation. -/
theorem rowStep_eq (Y : Array UInt8) (first : Nat) (hi : Array Bool) (idx : Nat) :
    rowStep Y first hi idx =
      if idx > first ∧ Y[idx - 1]! ≥ Y[idx]! then none else some (hi.set! (Y[idx]!).toNat true) := by
  unfold rowStep; split <;> rfl

/-- `rowsStep` without the `do` notation. -/
theorem rowsStep_eq (Y : Array UInt8) (h : Array (Array Bool)) (index i : Nat) :
    rowsStep Y (h, index) i =
      if (Y[80 + i]!).toNat < index ∨ (Y[80 + i]!).toNat > 80 then none
      else ((List.range' index ((Y[80 + i]!).toNat - index)).foldlM (rowStep Y index)
        (Array.replicate 256 false)).bind fun hi => some (h.push hi, (Y[80 + i]!).toNat) := by
  unfold rowsStep; dsimp only; split <;> rfl

/-- Algorithm 21's last step (lines 16 to 20) as an `Option.bind`. -/
theorem hintTail_bind (o : Option (Array (Array Bool) × Nat)) (Y : Array UInt8) :
    (do
      let (h, index) ← o
      if (List.range' index (80 - index)).any (fun i => Y[i]! ≠ 0) then none
      pure h) =
    o.bind fun st => if (List.range' st.2 (80 - st.2)).any (fun i => Y[i]! ≠ 0) then none else some st.1 := by
  cases o with
  | none => rfl
  | some st => rfl

/-- Row `i` of the hint area holds `hi`. -/
def RowIs (s : SvmState) (hint : UInt64) (i : Nat) (hi : Array Bool) : Prop :=
  ∀ p, p < 256 → s.mem (hint + (256 * i + p).toUInt64) = if hi[p]! then 1 else 0

/-- A row holding no hint is a row of zero bytes. -/
theorem rowIs_replicate (s : SvmState) (hint : UInt64) (i : Nat) :
    RowIs s hint i (Array.replicate 256 false) ↔ ∀ p, p < 256 → s.mem (hint + (256 * i + p).toUInt64) = 0 := by
  unfold RowIs
  constructor
  · intro h p hp; rw [h p hp]; simp [hp]
  · intro h p hp; rw [h p hp]; simp [hp]

/-- `hintRowLoop` runs Algorithm 21's inner loop for row `i` (positions `idx … stop − 1`): it fails
exactly when the specification does, and otherwise sets the row's bytes as the specification sets
its bits, writing nothing outside the row. -/
theorem hintRowLoop_spec (y hint : UInt64) (Y : Array UInt8) (i first stop : Nat) (hi4 : i < 4)
    (hstop : stop ≤ 80) (hy : y.toNat + 84 ≤ 2 ^ 64) (hh : hint.toNat + 1024 ≤ 2 ^ 64)
    (hd : y.toNat + 84 ≤ hint.toNat ∨ hint.toNat + 1024 ≤ y.toNat) :
    ∀ m idx s1 hi, stop - idx = m → first ≤ idx → idx ≤ stop →
      (∀ j, j < 84 → s1.mem (y + j.toUInt64) = Y[j]!) → RowIs s1 hint i hi → hi.size = 256 →
      (∀ hi', (List.range' idx (stop - idx)).foldlM (rowStep Y first) hi = some hi' →
        ∃ s', hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 idx.toUInt64 s1 =
            .ok () s' ∧ RowIs s' hint i hi' ∧ hi'.size = 256 ∧
          Outside (hint + (256 * i).toUInt64) 256 s1 s') ∧
      ((List.range' idx (stop - idx)).foldlM (rowStep Y first) hi = none →
        ∃ s', hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 idx.toUInt64 s1 =
          .err MlDsaError.invalidSignature.err s') := by
  have hrow : (hint + (256 * i).toUInt64).toNat = hint.toNat + 256 * i := addr_toNat _ _ (by omega)
  intro m
  induction m with
  | zero =>
    intro idx s1 hi hm h1 h2 hY hrow1 hsize
    have e : stop - idx = 0 := hm
    rw [e]
    have hdone : hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 idx.toUInt64 s1 =
        .ok () s1 := by
      rw [hintRowLoop, dite_neg' (by rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega)]; rfl
    refine ⟨fun hi' hf => ?_, fun hf => ?_⟩
    · obtain rfl : hi = hi' := Option.some.inj hf
      exact ⟨s1, hdone, hrow1, hsize, fun _ _ => rfl⟩
    · exact absurd hf (by simp [List.range'])
  | succ m ih =>
    intro idx s1 hi hm h1 h2 hY hrow1 hsize
    rw [hm, List.range'_succ, List.foldlM_cons, rowStep_eq]
    have hidx : idx < stop := by omega
    have hlt : idx.toUInt64 < stop.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
    rw [hintRowLoop, dite_pos' hlt, bind_loadU8]
    -- the position byte and its predecessor
    have hp : s1.readU8 (y + idx.toUInt64) = Y[idx]! := hY idx (by omega)
    rw [hp]
    -- storing the position, then the rest of the row
    have hP := (Y[idx]!).toNat_lt
    have hA : hint + 256 * i.toUInt64 + (Y[idx]!).toUInt64 = hint + (256 * i + (Y[idx]!).toNat).toUInt64 := by
      rw [u8_toUInt64]; apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
    have hAn : (hint + (256 * i + (Y[idx]!).toNat).toUInt64).toNat = hint.toNat + 256 * i + (Y[idx]!).toNat :=
      by rw [addr_toNat _ _ (by omega)]; omega
    have key := ih (idx + 1) (s1.writeU8 (hint + (256 * i + (Y[idx]!).toNat).toUInt64) 1)
      (hi.set! (Y[idx]!).toNat true) (by omega) (by omega) (by omega)
      (fun j hj => by
        rw [mem_writeU8, ite_neg' (fun e => by
          have := congrArg UInt64.toNat e; rw [hAn, addr_toNat _ _ (by omega)] at this; omega), hY j hj])
      (fun p hp => by
        rw [mem_writeU8]
        by_cases e : p = (Y[idx]!).toNat
        · subst e
          rw [ite_pos' rfl, getElem!_set!_same _ _ _ (by omega)]; rfl
        · rw [ite_neg' (fun e' => e (by
              have := (addr_eq_iff hint (256 * i + p) (256 * i + (Y[idx]!).toNat) (by omega)
                (by omega)).mp e'
              omega)),
            getElem!_set!_ne _ _ _ _ e, hrow1 p hp])
      (by simp [hsize])
    have hnext : idx.toUInt64 + 1 = (idx + 1).toUInt64 := by lin_u64
    have hstore : ∀ s2 : SvmState, (storeU8 (hint + 256 * i.toUInt64) (Y[idx]!).toUInt64 1 >>= fun _ =>
        hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 (idx.toUInt64 + 1)) s2 =
        hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 (idx + 1).toUInt64
          (s2.writeU8 (hint + (256 * i + (Y[idx]!).toNat).toUInt64) 1) := by
      intro s2; rw [bind_storeU8, hA, hnext]
    -- the rest of the row, after the store
    have cont :
        (∀ hi', (List.range' (idx + 1) m).foldlM (rowStep Y first) (hi.set! (Y[idx]!).toNat true) = some hi' →
          ∃ s', hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 (idx + 1).toUInt64
              (s1.writeU8 (hint + (256 * i + (Y[idx]!).toNat).toUInt64) 1) = .ok () s' ∧
            RowIs s' hint i hi' ∧ hi'.size = 256 ∧ Outside (hint + (256 * i).toUInt64) 256 s1 s') ∧
        ((List.range' (idx + 1) m).foldlM (rowStep Y first) (hi.set! (Y[idx]!).toNat true) = none →
          ∃ s', hintRowLoop y (hint + 256 * i.toUInt64) first.toUInt64 stop.toUInt64 (idx + 1).toUInt64
              (s1.writeU8 (hint + (256 * i + (Y[idx]!).toNat).toUInt64) 1) =
            .err MlDsaError.invalidSignature.err s') := by
      rw [show m = stop - (idx + 1) by omega]
      refine ⟨fun hi' hf => ?_, key.2⟩
      obtain ⟨s', hrun, hrow', hsize', hout⟩ := key.1 hi' hf
      refine ⟨s', hrun, hrow', hsize', fun x hx => ?_⟩
      rw [hout x hx, mem_writeU8, ite_neg' (fun e => by subst e; rw [hAn] at hx; omega)]
    by_cases hgt : idx > first
    · have hgt' : idx.toUInt64 > first.toUInt64 := by
        show first.toUInt64 < idx.toUInt64
        rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
      have hprev : idx.toUInt64 - 1 = (idx - 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp [Nat.toUInt64]; omega)]
        simp [Nat.toUInt64]; omega
      rw [ite_pos' hgt', bind_loadU8, hprev,
        show s1.readU8 (y + (idx - 1).toUInt64) = Y[idx - 1]! from hY (idx - 1) (by omega)]
      by_cases hbad : Y[idx - 1]! ≥ Y[idx]!
      · rw [ite_pos' ⟨hgt, hbad⟩]
        refine ⟨fun hi' hf => absurd hf (by simp), fun _ => ⟨s1, ?_⟩⟩
        rw [require_bind_neg]
        simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
        have := UInt8.le_iff_toNat_le.mp hbad; omega
      · rw [ite_neg' (fun c => hbad c.2)]
        rw [require_bind_pos _ _ _ (by
          simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
          exact Nat.lt_of_not_le fun h => hbad (UInt8.le_iff_toNat_le.mpr h))]
        dsimp only
        rw [hstore]
        exact cont
    · have hgt' : ¬ idx.toUInt64 > first.toUInt64 := by
        show ¬ first.toUInt64 < idx.toUInt64
        rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
      rw [ite_neg' (fun c => hgt c.1), ite_neg' hgt']
      dsimp only
      rw [hstore]
      exact cont

/-- `hintTail` checks Algorithm 21's lines 16 to 19: the unused position bytes are zero. -/
theorem hintTail_spec (y : UInt64) (Y : Array UInt8) (s1 : SvmState)
    (hY : ∀ j, j < 84 → s1.mem (y + j.toUInt64) = Y[j]!) :
    ∀ m i, 80 - i = m → i ≤ 80 →
      hintTail y i.toUInt64 s1 = if (List.range' i (80 - i)).any (fun j => Y[j]! ≠ 0) then
        .err MlDsaError.invalidSignature.err s1 else .ok () s1 := by
  intro m
  induction m with
  | zero =>
    intro i hm hi
    obtain rfl : i = 80 := by omega
    rw [hintTail, dite_neg' (by decide)]; rfl
  | succ m ih =>
    intro i hm hi
    have hlt : i.toUInt64 < OMEGA := by
      show i.toUInt64 < 80
      rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
    rw [hintTail, dite_pos' hlt, bind_loadU8,
      show s1.readU8 (y + i.toUInt64) = Y[i]! from hY i (by omega), hm, List.range'_succ, List.any_cons]
    by_cases hz : Y[i]! = 0
    · rw [require_bind_pos _ _ _ (by simp [hz]), show i.toUInt64 + 1 = (i + 1).toUInt64 by lin_u64,
        ih (i + 1) (by omega) (by omega), show m = 80 - (i + 1) by omega,
        show (decide ¬Y[i]! = 0) = false by simp [hz], Bool.false_or]
    · rw [require_bind_neg _ _ _ (by simp [hz])]
      simp [hz]

/-- `hintRows` runs Algorithm 21's loop over polynomials `i … 3` (lines 3 to 15): it fails exactly
when the specification does, and otherwise fills each row of the hint area as the specification fills
`h`, writing nothing outside the area. -/
theorem hintRows_spec (y hint : UInt64) (Y : Array UInt8) (s : SvmState) (hy : y.toNat + 84 ≤ 2 ^ 64)
    (hh : hint.toNat + 1024 ≤ 2 ^ 64) (hd : y.toNat + 84 ≤ hint.toNat ∨ hint.toNat + 1024 ≤ y.toNat)
    (hYs : ∀ j, j < 84 → s.mem (y + j.toUInt64) = Y[j]!) :
    ∀ m i s1 h index, 4 - i = m → i ≤ 4 → h.size = i → index ≤ 80 →
      (i = 0 → index = 0) → (0 < i → index = (Y[80 + i - 1]!).toNat) → Outside hint 1024 s s1 →
      (∀ r, r < i → RowIs s1 hint r h[r]!) →
      (∀ r, i ≤ r → r < 4 → RowIs s1 hint r (Array.replicate 256 false)) →
      (∀ h' index', (List.range' i (4 - i)).foldlM (rowsStep Y) (h, index) = some (h', index') →
        ∃ s', hintRows y hint i.toUInt64 s1 = .ok () s' ∧ h'.size = 4 ∧
          (∀ r, r < 4 → RowIs s' hint r h'[r]!) ∧ index' = (Y[83]!).toNat ∧ index' ≤ 80 ∧
          Outside hint 1024 s s') ∧
      ((List.range' i (4 - i)).foldlM (rowsStep Y) (h, index) = none →
        ∃ s', hintRows y hint i.toUInt64 s1 = .err MlDsaError.invalidSignature.err s') := by
  intro m
  induction m with
  | zero =>
    intro i s1 h index hm hi hsize hidx h0 hpos hout hrows hzero
    obtain rfl : i = 4 := by omega
    have hdone : hintRows y hint (4 : Nat).toUInt64 s1 = .ok () s1 := by
      rw [hintRows, dite_neg' (by decide)]; rfl
    refine ⟨fun h' index' hf => ?_, fun hf => absurd hf (by simp)⟩
    simp only [Nat.sub_self, List.range'_zero, List.foldlM_nil] at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
    exact ⟨s1, hdone, hsize, hrows, hpos (by omega), hidx, hout⟩
  | succ m ih =>
    intro i s1 h index hm hi hsize hidx h0 hpos hout hrows hzero
    have hi4 : i < 4 := by omega
    have hY : ∀ j, j < 84 → s1.mem (y + j.toUInt64) = Y[j]! := fun j hj => by
      rw [hout _ (by rw [addr_toNat _ _ (by omega)]; omega), hYs j hj]
    -- the program's `first` is the running count `index`
    have hfirst : hintRows y hint i.toUInt64 s1 = (do
        let b ← loadU8 y (OMEGA + i.toUInt64)
        SolanaM.require (decide (index.toUInt64 ≤ b.toUInt64) && decide (b.toUInt64 ≤ OMEGA))
          MlDsaError.invalidSignature.err
        hintRowLoop y (hint + 256 * i.toUInt64) index.toUInt64 b.toUInt64 index.toUInt64
        hintRows y hint (i.toUInt64 + 1)) s1 := by
      rw [hintRows, dite_pos' (by
        show i.toUInt64 < 4; rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega)]
      by_cases hi0 : i = 0
      · subst hi0; rw [ite_pos' (by rfl), bind_pure_run, h0 rfl]; rfl
      · have hne : ¬ (i.toUInt64 == 0) = true := by
          simp only [beq_iff_eq]; intro e
          have := congrArg UInt64.toNat e; simp [Nat.toUInt64] at this; omega
        rw [ite_neg' hne, bind_loadU8, bind_pure_run,
          show OMEGA + i.toUInt64 - 1 = (80 + i - 1).toUInt64 by
            show (80 : UInt64) + i.toUInt64 - 1 = _
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_sub_of_le _ _ (by
              rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp [Nat.toUInt64]; omega)]
            simp [UInt64.toNat_add, Nat.toUInt64]; omega,
          show s1.readU8 (y + (80 + i - 1).toUInt64) = Y[80 + i - 1]! from hY _ (by omega),
          hpos (by omega), u8_toUInt64]
    rw [hfirst, bind_loadU8, show OMEGA + i.toUInt64 = (80 + i).toUInt64 by
        show (80 : UInt64) + i.toUInt64 = (80 + i).toUInt64; lin_u64,
      show s1.readU8 (y + (80 + i).toUInt64) = Y[80 + i]! from hY _ (by omega),
      hm, List.range'_succ, List.foldlM_cons, rowsStep_eq, u8_toUInt64]
    have hB := (Y[80 + i]!).toNat_lt
    by_cases hbad : (Y[80 + i]!).toNat < index ∨ (Y[80 + i]!).toNat > 80
    · rw [ite_pos' hbad]
      refine ⟨fun _ _ hf => absurd hf (by simp), fun _ => ⟨s1, ?_⟩⟩
      rw [require_bind_neg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
        show OMEGA.toNat = 80 from rfl]
      simp [Nat.toUInt64]; omega
    rw [ite_neg' hbad, require_bind_pos _ _ _ (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        show OMEGA.toNat = 80 from rfl]
      simp [Nat.toUInt64]; omega)]
    have inner := hintRowLoop_spec y hint Y i index (Y[80 + i]!).toNat hi4 (by omega) hy hh hd
      ((Y[80 + i]!).toNat - index) index s1 (Array.replicate 256 false) rfl (Nat.le_refl _) (by omega) hY
      (hzero i (Nat.le_refl _) hi4) (by simp)
    cases hrow : (List.range' index ((Y[80 + i]!).toNat - index)).foldlM (rowStep Y index)
        (Array.replicate 256 false) with
    | none =>
      refine ⟨fun _ _ hf => absurd hf (by simp), fun _ => ?_⟩
      obtain ⟨s', hs'⟩ := inner.2 hrow
      exact ⟨s', bind_err hs' _⟩
    | some hi' =>
      obtain ⟨s2, hrun, hrow', hsize', hout'⟩ := inner.1 hi' hrow
      rw [bind_ok hrun, show i.toUInt64 + 1 = (i + 1).toUInt64 by lin_u64]
      have hrowBase : (hint + (256 * i).toUInt64).toNat = hint.toNat + 256 * i := addr_toNat _ _ (by omega)
      have hcell : ∀ r p, r < 4 → p < 256 →
          (hint + (256 * r + p).toUInt64).toNat = hint.toNat + (256 * r + p) :=
        fun r p hr hp => addr_toNat _ _ (by omega)
      have := ih (i + 1) s2 (h.push hi') (Y[80 + i]!).toNat (by omega) (by omega) (by simp [hsize])
        (by omega) (by omega) (fun _ => by rw [show 80 + (i + 1) - 1 = 80 + i by omega])
        (fun x hx => by rw [hout' x (by omega), hout x hx])
        (fun r hr p hp => by
          by_cases hri : r = i
          · subst hri
            rw [hrow' p hp, getElem!_push_size _ _ _ hsize.symm]
          · rw [hout' _ (by rw [hcell r p (by omega) hp]; omega), hrows r (by omega) p hp,
              getElem!_push_lt _ _ _ (by omega)])
        (fun r hr hr4 p hp => by
          rw [hout' _ (by rw [hcell r p hr4 hp]; omega)]
          exact hzero r (by omega) hr4 p hp)
      rw [show m = 4 - (i + 1) by omega]
      exact this

end Hint

open Hint

theorem hintBitUnpack_spec (y hint : UInt64) (hy : y.toNat + 84 ≤ 2 ^ 64)
    (hh : hint.toNat + 1024 ≤ 2 ^ 64)
    (hd : y.toNat + 84 ≤ hint.toNat ∨ hint.toNat + 1024 ≤ y.toNat) (s : SvmState) :
    match MlDsa.hintBitUnpack ML_DSA_44 (s.readBytes y 84) with
    | some h => ∃ s', MlDsaProgram.hintBitUnpack y hint s = .ok () s' ∧ HintIs s' hint h ∧
        Outside hint 1024 s s'
    | none => ∃ s', MlDsaProgram.hintBitUnpack y hint s = .err MlDsaError.invalidSignature.err s' := by
  have hYs : ∀ j, j < 84 → s.mem (y + j.toUInt64) = (s.readBytes y 84).toArray[j]! :=
    fun j hj => (readBytes_getElem! s y 84 j hj).symm
  rw [hintBitUnpack_eq, hintTail_bind]
  generalize (s.readBytes y 84).toArray = Y at hYs ⊢
  -- line 1: the hint area starts zeroed
  obtain ⟨s0, hms, hmem⟩ := memset_run hint 0 (K * 256) s (by rw [show (K * 256).toNat = 1024 from rfl]; omega)
  rw [show (K * 256).toNat = 1024 from rfl] at hmem
  have hcell : ∀ r p, r < 4 → p < 256 → (hint + (256 * r + p).toUInt64).toNat = hint.toNat + (256 * r + p) :=
    fun r p hr hp => addr_toNat _ _ (by omega)
  have hout0 : Outside hint 1024 s s0 := fun x hx => by rw [hmem x, ite_neg' (by omega)]
  have hzero0 : ∀ r, 0 ≤ r → r < 4 → RowIs s0 hint r (Array.replicate 256 false) := fun r _ hr =>
    (rowIs_replicate _ _ _).mpr fun p hp => by rw [hmem _, hcell r p hr hp, ite_pos' (by omega)]; rfl
  have outer := hintRows_spec y hint Y s hy hh hd hYs 4 0 s0 #[] 0 rfl (by omega) rfl (by omega)
    (fun _ => rfl) (fun h => absurd h (by omega)) hout0 (fun r hr => absurd hr (by omega)) hzero0
  rw [← List.range_eq_range'] at outer
  have hprog : MlDsaProgram.hintBitUnpack y hint s = (do
      hintRows y hint 0
      hintTail y (← loadU8 y (OMEGA + K - 1)).toUInt64) s0 := by
    rw [MlDsaProgram.hintBitUnpack, bind_ok hms]
  rw [hprog]
  cases hf : (List.range 4).foldlM (rowsStep Y) (#[], 0) with
  | none =>
    obtain ⟨s', hs'⟩ := outer.2 hf
    exact ⟨s', bind_err hs' _⟩
  | some st =>
    obtain ⟨h', index'⟩ := st
    obtain ⟨s1, hrun, hsize, hrows, hlast, hle, hout⟩ := outer.1 h' index' hf
    have hY1 : ∀ j, j < 84 → s1.mem (y + j.toUInt64) = Y[j]! := fun j hj => by
      rw [hout _ (by rw [addr_toNat _ _ (by omega)]; omega), hYs j hj]
    have hrun' : hintRows y hint 0 s0 = .ok () s1 := hrun
    rw [bind_ok hrun', bind_loadU8, show OMEGA + K - 1 = (83 : Nat).toUInt64 from rfl,
      show s1.readU8 (y + (83 : Nat).toUInt64) = Y[83]! from hY1 83 (by omega), u8_toUInt64, ← hlast,
      hintTail_spec y Y s1 hY1 _ index' rfl hle]
    rw [Option.bind_some]
    dsimp only
    by_cases hany : ((List.range' index' (80 - index')).any fun i => Y[i]! ≠ 0) = true
    · rw [ite_pos' hany, ite_pos' hany]
      exact ⟨s1, rfl⟩
    · rw [ite_neg' hany, ite_neg' hany]
      exact ⟨s1, rfl, fun r hr j hj => hrows r hr j hj, hout⟩

/-! ### `UseHint` (Algorithms 36 and 40) -/

namespace Hint

/-- `Decompose` for ML-DSA-44 in terms of `r / 2γ2` and `r mod 2γ2`. -/
theorem decompose_44 (n : Nat) (hn : n < q) :
    decompose ML_DSA_44 n =
      let b := n % 190464
      let H := if b > 95232 then n / 190464 + 1 else n / 190464
      let r0 : Int := if b > 95232 then (b : Int) - 190464 else b
      if H = 44 then (0, r0 - 1) else ((H : Int), r0) := by
  have hg : ML_DSA_44.gamma2 = 95232 := rfl
  have hq : q = 8380417 := rfl
  have c1 : ((2 * 95232 : Nat) : Int) = 190464 := rfl
  have c2 : ((8380417 : Nat) : Int) = 8380417 := rfl
  simp only [decompose, modPm, hg, hq, c1, c2] at hn ⊢
  have e : (n : Int) % 8380417 = n := by omega
  simp only [e]
  by_cases hb : n % 190464 > 95232
  · have hb' : (n : Int) % 190464 > 190464 / 2 := by omega
    simp only [hb, hb', ite_true]
    by_cases hw : n / 190464 + 1 = 44
    · rw [ite_pos' hw, ite_pos' (by omega)]; simp only [Prod.mk.injEq]; constructor <;> first | trivial | omega
    · rw [ite_neg' hw, ite_neg' (by omega)]; simp only [Prod.mk.injEq]; constructor <;> first | trivial | omega
  · have hb' : ¬ (n : Int) % 190464 > 190464 / 2 := by omega
    simp only [hb, hb', ite_false]
    by_cases hw : n / 190464 = 44
    · rw [ite_pos' hw, ite_pos' (by omega)]; simp only [Prod.mk.injEq]; constructor <;> first | trivial | omega
    · rw [ite_neg' hw, ite_neg' (by omega)]; simp only [Prod.mk.injEq]; constructor <;> first | trivial | omega

/-- The program's `useHint`, over `r / 2γ2` and `r mod 2γ2` as numbers. -/
theorem useHint_toNat (h r : UInt64) (hr : r.toNat < q) :
    (MlDsaProgram.useHint h r).toNat =
      let b := r.toNat % 190464
      let H := if b > 95232 then r.toNat / 190464 + 1 else r.toNat / 190464
      let r1 := if H = 44 then 0 else H
      if h = 0 then r1 else if H ≠ 44 ∧ b ≠ 0 ∧ b ≤ 95232 then (r1 + 1) % 44 else (r1 + 43) % 44 := by
  have hq : q = 8380417 := rfl
  rw [hq] at hr
  unfold MlDsaProgram.useHint
  dsimp only
  generalize hR : r % (2 * GAMMA2) = rem
  have hrem : rem.toNat = r.toNat % 190464 := by rw [← hR, UInt64.toNat_mod]; rfl
  have hsub : ((r - rem) / (2 * GAMMA2)).toNat = r.toNat / 190464 := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
    show (r.toNat - rem.toNat) / 190464 = _
    omega
  generalize hHi : (if rem > GAMMA2 then (r - rem) / (2 * GAMMA2) + 1 else (r - rem) / (2 * GAMMA2)) = high
  have hhigh : high.toNat = if r.toNat % 190464 > 95232 then r.toNat / 190464 + 1 else r.toNat / 190464 := by
    rw [← hHi]
    by_cases hb : r.toNat % 190464 > 95232
    · rw [ite_pos' (by show GAMMA2 < rem; rw [UInt64.lt_iff_toNat_lt]; show 95232 < rem.toNat; omega), ite_pos' hb,
        UInt64.toNat_add, hsub]
      show (r.toNat / 190464 + 1) % 2 ^ 64 = _
      omega
    · rw [ite_neg' (by show ¬ GAMMA2 < rem; rw [UInt64.lt_iff_toNat_lt]; show ¬ 95232 < rem.toNat; omega), ite_neg' hb, hsub]
  generalize hHN : (if r.toNat % 190464 > 95232 then r.toNat / 190464 + 1 else r.toNat / 190464) = H at hhigh ⊢
  have hH : H ≤ 44 := by rw [← hHN]; split <;> omega
  have hw : (high == M) = decide (H = 44) := by
    rw [← hhigh]; by_cases e : high = 44
    · subst e; rfl
    · rw [beq_eq_false_iff_ne.mpr e]; symm; simp only [decide_eq_false_iff_not]; intro e'
      apply e; apply UInt64.toNat_inj.mp; rw [e']; rfl
  rw [hw]
  have hr1 : (if decide (H = 44) = true then (0 : UInt64) else high).toNat = if H = 44 then 0 else H := by
    by_cases e : H = 44
    · rw [ite_pos' (decide_eq_true e), ite_pos' e]; rfl
    · rw [ite_neg' (by simpa using e), ite_neg' e, hhigh]
  generalize (if decide (H = 44) = true then (0 : UInt64) else high) = r1 at hr1
  generalize hR1' : (if H = 44 then 0 else H) = R1 at hr1 ⊢
  have hR1 : R1 < 45 := by rw [← hR1']; split <;> omega
  by_cases h0 : h = 0
  · rw [ite_pos' (by simp [h0]), ite_pos' h0, hr1]
  · rw [ite_neg' (by simpa using h0), ite_neg' h0]
    have hc : ((!decide (H = 44) && rem != 0 && decide (rem ≤ GAMMA2)) = true) ↔
        (H ≠ 44 ∧ r.toNat % 190464 ≠ 0 ∧ r.toNat % 190464 ≤ 95232) := by
      rw [← hrem]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq,
        decide_eq_true_eq, UInt64.le_iff_toNat_le]
      have hz : rem = 0 ↔ rem.toNat = 0 := ⟨fun e => by subst e; rfl, fun e => UInt64.toNat_inj.mp e⟩
      rw [hz]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    by_cases c : H ≠ 44 ∧ r.toNat % 190464 ≠ 0 ∧ r.toNat % 190464 ≤ 95232
    · rw [ite_pos' (hc.mpr c), ite_pos' c, UInt64.toNat_mod, UInt64.toNat_add, hr1]
      show (R1 + 1) % 2 ^ 64 % 44 = _
      omega
    · rw [ite_neg' (fun e => c (hc.mp e)), ite_neg' c, UInt64.toNat_mod, UInt64.toNat_sub_of_le,
        UInt64.toNat_add, hr1]
      · show ((R1 + 44) % 2 ^ 64 - 1) % 44 = _
        omega
      · rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hr1]; show 1 ≤ (R1 + 44) % 2 ^ 64; omega

end Hint

theorem useHint_eq (h r : UInt64) (hh : h = 0 ∨ h = 1) (hr : r.toNat < q) :
    (MlDsaProgram.useHint h r).toNat = MlDsa.useHint ML_DSA_44 (h == 1) r.toNat := by
  have hm : ML_DSA_44.m = 44 := rfl
  rw [useHint_toNat h r hr]
  unfold MlDsa.useHint
  rw [decompose_44 _ hr, hm]
  dsimp only
  generalize hb : r.toNat % 190464 = b
  generalize hH : (if b > 95232 then r.toNat / 190464 + 1 else r.toNat / 190464) = H
  have hb' : b < 190464 := by omega
  have hH' : H ≤ 44 := by have : r.toNat < 8380417 := hr; rw [← hH]; split <;> omega
  generalize hr0 : (if b > 95232 then (b : Int) - 190464 else b) = r0
  have hpos : r0 > 0 ↔ b ≠ 0 ∧ b ≤ 95232 := by rw [← hr0]; split <;> omega
  have hpos' : H = 44 → r0 ≤ 0 := by
    intro e; rw [← hr0]; rw [← hH] at e; have : r.toNat < 8380417 := hr
    by_cases c : b > 95232
    · rw [ite_pos' c]; omega
    · rw [ite_neg' c]; rw [ite_neg' c] at e; omega
  rcases hh with rfl | rfl
  · rw [ite_pos' rfl]
    by_cases e : H = 44
    · rw [ite_pos' e, ite_pos' e]; rfl
    · rw [ite_neg' e, ite_neg' e]; simp
  · rw [ite_neg' (by decide)]
    by_cases e : H = 44
    · rw [ite_pos' e, ite_neg' (by omega), ite_pos' e]
      simp only [beq_self_eq_true, true_and]
      rw [ite_neg' (by omega), ite_pos' (by omega)]; rfl
    · rw [ite_neg' e, ite_neg' e]
      simp only [beq_self_eq_true, true_and]
      by_cases c : b ≠ 0 ∧ b ≤ 95232
      · rw [ite_pos' ⟨e, c⟩, ite_pos' (hpos.mpr c)]; omega
      · rw [ite_neg' (fun x => c x.2), ite_neg' (fun x => c (hpos.mp x)), ite_pos' (by omega)]; omega

/-! ### `w1Encode` of one row (Algorithms 16 and 28) -/

namespace Hint

/-- `UseHint` for ML-DSA-44 is below `m = 44`. -/
theorem useHint_lt (h : Bool) (r : Nat) (hr : r < q) : MlDsa.useHint ML_DSA_44 h r < 44 := by
  have hq : q < 2 ^ 64 := by decide
  have hr' : r.toUInt64.toNat = r := by simp [Nat.toUInt64]; omega
  have e := useHint_eq (if h then 1 else 0) r.toUInt64 (by cases h <;> simp) (by rw [hr']; exact hr)
  rw [show ((if h then (1 : UInt64) else 0) == 1) = h by cases h <;> rfl, hr'] at e
  rw [← e, useHint_toNat _ _ (by rw [hr']; exact hr)]
  dsimp only
  have : r < 8380417 := hr
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- The first `m + k` bits of `x` are its first `m` bits, then the first `k` bits of `x / 2^m`. -/
theorem integerToBits_add (x m k : Nat) :
    integerToBits x (m + k) = integerToBits x m ++ integerToBits (x / 2 ^ m) k := by
  unfold integerToBits
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The first `k` bits of `a + 2^k t` are those of `a`. -/
theorem integerToBits_add_mul (a t k : Nat) : integerToBits (a + 2 ^ k * t) k = integerToBits a k := by
  unfold integerToBits
  apply List.map_congr_left
  intro i hi
  have hi : i < k := List.mem_range.mp hi
  have e0 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
  have e1 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e : 2 ^ k * t = 2 ^ i * (2 * (2 ^ (k - i - 1) * t)) := by
    rw [e0, e1, Nat.mul_assoc, Nat.mul_assoc]
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  congr 1
  omega

/-- `BitsToInteger` undoes `IntegerToBits`. -/
theorem bitsToInteger_integerToBits (x k : Nat) : bitsToInteger (integerToBits x k) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [integerToBits, bitsToInteger, Nat.mod_one]
  | succ k ih =>
    rw [Nat.add_comm k 1, integerToBits_add, Nat.add_comm 1 k]
    have h1 : integerToBits x 1 = [x % 2 == 1] := by simp [integerToBits]
    rw [h1]
    simp only [bitsToInteger, List.singleton_append, List.foldr_cons] at ih ⊢
    rw [ih, show x / (2 * 2 ^ 0) = x / 2 by simp, show 2 ^ (k + 1) = 2 * 2 ^ k from Nat.pow_succ',
      Nat.mod_mul]
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [h] <;> omega

/-- `IntegerToBits(x, k)` has `k` bits. -/
theorem length_integerToBits (x k : Nat) : (integerToBits x k).length = k := by
  simp [integerToBits]

/-- `BitsToBytes` of `8m` bits of `v`: the `m` little-endian bytes of `v`. -/
theorem bitsToBytes_integerToBits (v m : Nat) :
    bitsToBytes (integerToBits v (8 * m)) = (List.range m).map fun i => (v / 256 ^ i % 256).toUInt8 := by
  unfold bitsToBytes
  rw [length_integerToBits, show (8 * m + 7) / 8 = m by omega]
  apply List.map_congr_left
  intro i hi
  have hi : i < m := List.mem_range.mp hi
  rw [show 8 * m = 8 * i + (8 + (8 * m - 8 * i - 8)) by omega, integerToBits_add, integerToBits_add,
    List.drop_left' (length_integerToBits _ _), List.take_left' (length_integerToBits _ _),
    bitsToInteger_integerToBits, Nat.pow_mul]

/-- Four values below 64 on six bits each are the 24 bits of their little-endian sum. -/
theorem integerToBits_six (a b c d : Nat) (ha : a < 64) (hb : b < 64) (hc : c < 64) :
    integerToBits a 6 ++ integerToBits b 6 ++ integerToBits c 6 ++ integerToBits d 6 =
      integerToBits (a + 64 * b + 4096 * c + 262144 * d) 24 := by
  have s1 : integerToBits (a + 64 * b + 4096 * c + 262144 * d) 24 =
      integerToBits a 6 ++ integerToBits (b + 64 * c + 4096 * d) 18 := by
    rw [show (24 : Nat) = 6 + 18 from rfl, integerToBits_add,
      show (a + 64 * b + 4096 * c + 262144 * d) / 2 ^ 6 = b + 64 * c + 4096 * d by omega,
      show a + 64 * b + 4096 * c + 262144 * d = a + 2 ^ 6 * (b + 64 * c + 4096 * d) by omega,
      integerToBits_add_mul]
  have s2 : integerToBits (b + 64 * c + 4096 * d) 18 =
      integerToBits b 6 ++ integerToBits (c + 64 * d) 12 := by
    rw [show (18 : Nat) = 6 + 12 from rfl, integerToBits_add,
      show (b + 64 * c + 4096 * d) / 2 ^ 6 = c + 64 * d by omega,
      show b + 64 * c + 4096 * d = b + 2 ^ 6 * (c + 64 * d) by omega, integerToBits_add_mul]
  have s3 : integerToBits (c + 64 * d) 12 = integerToBits c 6 ++ integerToBits d 6 := by
    rw [show (12 : Nat) = 6 + 6 from rfl, integerToBits_add, show (c + 64 * d) / 2 ^ 6 = d by omega,
      show c + 64 * d = c + 2 ^ 6 * d by omega, integerToBits_add_mul]
  rw [s1, s2, s3]
  simp only [List.append_assoc]

/-- `BitsToBytes` of a whole number of bytes followed by more bits. -/
theorem bitsToBytes_append (l1 l2 : List Bool) (a : Nat) (h : l1.length = 8 * a) :
    bitsToBytes (l1 ++ l2) = bitsToBytes l1 ++ bitsToBytes l2 := by
  unfold bitsToBytes
  rw [List.length_append, h, show (8 * a + l2.length + 7) / 8 = a + (l2.length + 7) / 8 by omega,
    show (8 * a + 7) / 8 = a by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < a := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h,
      show 8 * (a + i) - 8 * a = 8 * i by omega]

/-- Values on 24 bits each, packed: three little-endian bytes per value. -/
theorem bitsToBytes_flatMap24 (L : List Nat) :
    bitsToBytes (L.flatMap fun v => integerToBits v 24) =
      L.flatMap fun v => (List.range 3).map fun i => (v / 256 ^ i % 256).toUInt8 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, bitsToBytes_append _ _ 3 (length_integerToBits _ _), ih,
      bitsToBytes_integerToBits]

/-- The 24-bit group `g` of four 6-bit values of `f`. -/
def group4 (f : Nat → Nat) (g : Nat) : Nat :=
  f (4 * g) + 64 * f (4 * g + 1) + 4096 * f (4 * g + 2) + 262144 * f (4 * g + 3)

/-- `4m` values on six bits each are `m` groups on 24 bits. -/
theorem flatMap_six (f : Nat → Nat) (m : Nat) (hf : ∀ j, j < 4 * m → f j < 64) :
    ((List.range (4 * m)).map f).flatMap (fun c => integerToBits c 6) =
      ((List.range m).map (group4 f)).flatMap (fun v => integerToBits v 24) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, List.range_add, show List.range 4 = [0, 1, 2, 3] from rfl,
      List.map_append, List.flatMap_append, ih (fun j hj => hf j (by omega)), List.range_succ (n := m),
      List.map_append, List.flatMap_append]
    simp only [List.map, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero, group4]
    rw [← integerToBits_six _ _ _ _ (hf _ (by omega)) (hf _ (by omega)) (hf _ (by omega))]
    simp only [List.append_assoc]

/-- Three bytes per group, in order, are the bytes `0 … 3m − 1`. -/
theorem flatMap_three {α} (F : Nat → α) (m : Nat) :
    (List.range m).flatMap (fun g => (List.range 3).map fun r => F (3 * g + r)) =
      (List.range (3 * m)).map F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ (n := m), List.flatMap_append, ih, show 3 * (m + 1) = 3 * m + 3 by omega,
      List.range_add, List.map_append]
    simp [show List.range 3 = [0, 1, 2] from rfl]

/-- The packed value: four values below 64 or-ed at bit offsets 0, 6, 12, 18 are their sum. -/
theorem pack_toNat (u0 u1 u2 u3 : UInt64) (h0 : u0.toNat < 64) (h1 : u1.toNat < 64)
    (h2 : u2.toNat < 64) (h3 : u3.toNat < 64) :
    (u0 ||| u1 <<< 6 ||| u2 <<< 12 ||| u3 <<< 18).toNat =
      u0.toNat + 64 * u1.toNat + 4096 * u2.toNat + 262144 * u3.toNat := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [show (6 : UInt64).toNat % 64 = 6 from rfl, show (12 : UInt64).toNat % 64 = 12 from rfl,
    show (18 : UInt64).toNat % 64 = 18 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, or_shl_add _ _ 6 (by omega), ← Nat.shiftLeft_eq u2.toNat,
    or_shl_add _ _ 12 (by omega), ← Nat.shiftLeft_eq u3.toNat, or_shl_add _ _ 18 (by omega)]
  omega

/-- Byte `k` of the packed `w1` row: byte `k mod 3` of group `k / 3`. -/
def w1Byte (u : Nat → Nat) (k : Nat) : UInt8 := (group4 u (k / 3) / 256 ^ (k % 3) % 256).toUInt8

/-- `SimpleBitPack(w, 43)` of 256 values below 64, byte by byte. -/
theorem simpleBitPack_w1 (u : Nat → Nat) (hu : ∀ j, j < 256 → u j < 64) :
    simpleBitPack ((List.range n).toArray.map u) 43 = (List.range 192).map (w1Byte u) := by
  unfold simpleBitPack
  rw [show bitlen 43 = 6 by decide, Array.toList_map, List.toList_toArray,
    show n = 4 * 64 from rfl, flatMap_six u 64 hu, bitsToBytes_flatMap24, List.flatMap_map,
    show 192 = 3 * 64 from rfl, ← flatMap_three]
  congr 1; funext g
  apply List.map_congr_left
  intro r hr
  have hr : r < 3 := List.mem_range.mp hr
  unfold w1Byte
  rw [show (3 * g + r) / 3 = g by omega, show (3 * g + r) % 3 = r by omega]

/-- Coefficient `j` of `w1′` as the program computes it from the hint byte and `w′_approx`. -/
def w1Coef (acc hint : UInt64) (s : SvmState) (j : Nat) : UInt64 :=
  MlDsaProgram.useHint (s.readU8 (hint + j.toUInt64)).toUInt64 (s.readU32 (acc + (4 * j).toUInt64)).toUInt64

/-- The four coefficients of group `g`, packed into 24 bits. -/
def w1Pack (acc hint : UInt64) (s : SvmState) (g : Nat) : UInt64 :=
  w1Coef acc hint s (4 * g) ||| w1Coef acc hint s (4 * g + 1) <<< 6 |||
    w1Coef acc hint s (4 * g + 2) <<< 12 ||| w1Coef acc hint s (4 * g + 3) <<< 18

/-- One iteration of `w1Row`: group `g` is packed into bytes `3g … 3g + 2`. -/
theorem w1Row_step (acc hint out : UInt64) (G : Nat) (hG : G < 64) (s : SvmState) :
    w1Row acc hint out G.toUInt64 s = w1Row acc hint out (G + 1).toUInt64
      (((s.writeU8 (out + (3 * G).toUInt64) (w1Pack acc hint s G).toUInt8).writeU8
        (out + (3 * G + 1).toUInt64) (w1Pack acc hint s G >>> 8).toUInt8).writeU8
        (out + (3 * G + 2).toUInt64) (w1Pack acc hint s G >>> 16).toUInt8) := by
  have hg : G.toUInt64 < 64 := by
    rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
  rw [w1Row, dite_pos' hg]
  simp only [bind_loadU8, bind_loadU32, bind_storeU8]
  have a1 : 4 * G.toUInt64 + 1 = (4 * G + 1).toUInt64 := by lin_u64
  have a2 : 4 * G.toUInt64 + 2 = (4 * G + 2).toUInt64 := by lin_u64
  have a3 : 4 * G.toUInt64 + 3 = (4 * G + 3).toUInt64 := by lin_u64
  have a0 : 4 * G.toUInt64 = (4 * G).toUInt64 := by lin_u64
  have b1 : 16 * G.toUInt64 + 4 = (4 * (4 * G + 1)).toUInt64 := by lin_u64
  have b2 : 16 * G.toUInt64 + 8 = (4 * (4 * G + 2)).toUInt64 := by lin_u64
  have b3 : 16 * G.toUInt64 + 12 = (4 * (4 * G + 3)).toUInt64 := by lin_u64
  have b0 : 16 * G.toUInt64 = (4 * (4 * G)).toUInt64 := by lin_u64
  have c1 : 3 * G.toUInt64 + 1 = (3 * G + 1).toUInt64 := by lin_u64
  have c2 : 3 * G.toUInt64 + 2 = (3 * G + 2).toUInt64 := by lin_u64
  have c0 : 3 * G.toUInt64 = (3 * G).toUInt64 := by lin_u64
  have d : G.toUInt64 + 1 = (G + 1).toUInt64 := by lin_u64
  rw [a1, a2, a3, a0, b1, b2, b3, b0, c1, c2, c0, d]
  rfl

/-- `w1Row` stops after group 63. -/
theorem w1Row_done (acc hint out : UInt64) (s : SvmState) : w1Row acc hint out 64 s = .ok () s := by
  rw [w1Row, dite_neg' (by decide)]; rfl

/-- The value of byte `k` of the packed row. -/
theorem w1Byte_toNat (u : Nat → Nat) (k : Nat) :
    (w1Byte u k).toNat = group4 u (k / 3) / 256 ^ (k % 3) % 256 := by
  simp [w1Byte, Nat.toUInt8]

/-- The three bytes `w1Row` stores for group `G` are bytes `3G … 3G + 2` of the packed row. -/
theorem w1Pack_bytes (v : UInt64) (u : Nat → Nat) (G : Nat) (hv : v.toNat = group4 u G) :
    v.toUInt8 = w1Byte u (3 * G) ∧ (v >>> 8).toUInt8 = w1Byte u (3 * G + 1) ∧
      (v >>> 16).toUInt8 = w1Byte u (3 * G + 2) := by
  have d0 : 3 * G / 3 = G ∧ 3 * G % 3 = 0 := by omega
  have d1 : (3 * G + 1) / 3 = G ∧ (3 * G + 1) % 3 = 1 := by omega
  have d2 : (3 * G + 2) / 3 = G ∧ (3 * G + 2) % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [w1Byte_toNat, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hv,
      show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, d0.1, d0.2, d1.1, d1.2, d2.1, d2.2] <;> omega

/-- `w1Row` from group `G` on: with bytes `0 … 3G − 1` already packed, it packs all 192 and
writes nothing else. -/
theorem w1Row_loop (acc hint out : UInt64) (ho : out.toNat + 192 ≤ 2 ^ 64) (s : SvmState)
    (u : Nat → Nat) (hu : ∀ j, j < 256 → u j < 64)
    (hcoef : ∀ s1, Outside out 192 s s1 → ∀ j, j < 256 → (w1Coef acc hint s1 j).toNat = u j) :
    ∀ m G s1, G + m = 64 → Outside out 192 s s1 →
      (∀ k, k < 3 * G → s1.mem (out + k.toUInt64) = w1Byte u k) →
      ∃ s', w1Row acc hint out G.toUInt64 s1 = .ok () s' ∧ Outside out 192 s s' ∧
        ∀ k, k < 192 → s'.mem (out + k.toUInt64) = w1Byte u k := by
  intro m
  induction m with
  | zero =>
    intro G s1 hG hout hk
    obtain rfl : G = 64 := hG
    exact ⟨s1, w1Row_done _ _ _ _, hout, hk⟩
  | succ m ih =>
    intro G s1 hG hout hk
    rw [w1Row_step _ _ _ G (by omega)]
    have hv : (w1Pack acc hint s1 G).toNat = group4 u G := by
      have e := fun i (hi : i < 4) => hcoef s1 hout (4 * G + i) (by omega)
      have e0 := e 0 (by omega); have e1 := e 1 (by omega)
      have e2 := e 2 (by omega); have e3 := e 3 (by omega)
      rw [Nat.add_zero] at e0
      unfold w1Pack group4
      rw [pack_toNat _ _ _ _ (by rw [e0]; exact hu _ (by omega)) (by rw [e1]; exact hu _ (by omega))
        (by rw [e2]; exact hu _ (by omega)) (by rw [e3]; exact hu _ (by omega)), e0, e1, e2, e3]
    obtain ⟨y0, y1, y2⟩ := w1Pack_bytes _ u G hv
    rw [y0, y1, y2]
    have at3 : ∀ i, i < 3 → (out + (3 * G + i).toUInt64).toNat = out.toNat + (3 * G + i) :=
      fun i hi => addr_toNat _ _ (by omega)
    apply ih (G + 1) _ (by omega)
    · intro x hx
      have at0 := at3 0 (by omega); have at1 := at3 1 (by omega); have at2 := at3 2 (by omega)
      rw [Nat.add_zero] at at0
      rw [mem_writeU8, mem_writeU8, mem_writeU8, ite_neg' (fun e => by subst e; omega),
        ite_neg' (fun e => by subst e; omega), ite_neg' (fun e => by subst e; omega), hout x hx]
    · intro k hk'
      rw [mem_writeU8, mem_writeU8, mem_writeU8]
      have ne : ∀ i, i < 3 → (out + k.toUInt64 = out + (3 * G + i).toUInt64 ↔ k = 3 * G + i) :=
        fun i hi => addr_eq_iff _ _ _ (by omega) (by omega)
      have ne0 := ne 0 (by omega); rw [Nat.add_zero] at ne0
      by_cases k2 : k = 3 * G + 2
      · rw [ite_pos' ((ne 2 (by omega)).mpr k2), k2]
      · rw [ite_neg' (fun e => k2 ((ne 2 (by omega)).mp e))]
        by_cases k1 : k = 3 * G + 1
        · rw [ite_pos' ((ne 1 (by omega)).mpr k1), k1]
        · rw [ite_neg' (fun e => k1 ((ne 1 (by omega)).mp e))]
          by_cases k0 : k = 3 * G
          · rw [ite_pos' (ne0.mpr k0), k0]
          · rw [ite_neg' (fun e => k0 (ne0.mp e))]
            exact hk k (by omega)

end Hint

theorem w1Row_spec (acc hint out : UInt64) (hacc : acc.toNat + 1024 ≤ 2 ^ 64)
    (hh : hint.toNat + 256 ≤ 2 ^ 64) (ho : out.toNat + 192 ≤ 2 ^ 64)
    (hd1 : out.toNat + 192 ≤ acc.toNat ∨ acc.toNat + 1024 ≤ out.toNat)
    (hd2 : out.toNat + 192 ≤ hint.toNat ∨ hint.toNat + 256 ≤ out.toNat)
    (s : SvmState) (W : Poly) (hW : PolyIs s acc W) (hr : Reduced W) (H : Array Bool)
    (hH : ∀ j, j < 256 → s.mem (hint + j.toUInt64) = if H[j]! then 1 else 0) :
    ∃ s', w1Row acc hint out 0 s = .ok () s' ∧
      s'.readBytes out 192 = simpleBitPack ((List.range n).toArray.map fun j =>
        MlDsa.useHint ML_DSA_44 H[j]! W[j]!) (ML_DSA_44.m - 1) ∧
      Outside out 192 s s' := by
  let u : Nat → Nat := fun j => MlDsa.useHint ML_DSA_44 H[j]! W[j]!
  have hu : ∀ j, j < 256 → u j < 64 := fun j hj => Nat.lt_trans (useHint_lt _ _ (hr.2 j hj)) (by decide)
  have hcoef : ∀ s1, Outside out 192 s s1 → ∀ j, j < 256 → (w1Coef acc hint s1 j).toNat = u j := by
    intro s1 hout j hj
    have hb : s1.readU8 (hint + j.toUInt64) = if H[j]! then 1 else 0 := by
      unfold SvmState.readU8
      rw [hout _ (by rw [addr_toNat _ _ (by omega)]; omega), hH j hj]
    have ha := addr_toNat acc (4 * j) (by omega)
    have hw : (s1.readU32 (acc + (4 * j).toUInt64)).toNat = W[j]! := by
      rw [readU32_congr (by omega) (fun x h1 h2 => hout x (by omega))]
      exact hW j hj
    unfold w1Coef
    rw [hb]
    have e := useHint_eq ((if H[j]! then (1 : UInt8) else 0).toUInt64)
      (s1.readU32 (acc + (4 * j).toUInt64)).toUInt64 (by cases H[j]! <;> simp)
      (by rw [UInt32.toNat_toUInt64, hw]; exact hr.2 j hj)
    rw [e, UInt32.toNat_toUInt64, hw]
    show _ = MlDsa.useHint ML_DSA_44 H[j]! W[j]!
    cases H[j]! <;> rfl
  obtain ⟨s', hrun, hout, hbytes⟩ :=
    w1Row_loop acc hint out ho s u hu hcoef 64 0 s rfl (fun _ _ => rfl) (fun k hk => by omega)
  refine ⟨s', hrun, ?_, hout⟩
  rw [show ML_DSA_44.m - 1 = 43 from rfl, simpleBitPack_w1 u hu, readBytes_eq_map]
  exact List.map_congr_left fun k hk => hbytes k (List.mem_range.mp hk)

end MlDsaProof
