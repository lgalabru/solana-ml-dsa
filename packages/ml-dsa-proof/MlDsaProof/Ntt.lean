import MlDsaProof.Poly

/-!
# NTT and NTT⁻¹ in place

The program's `ntt` and `invNtt` (`MlDsaProgram.Poly`) transform the polynomial at `w` in place,
reading `zetas` from a table at `Z` that `initZetas` fills. They compute FIPS 204's Algorithms 41
and 42 (`MlDsa.ntt`, `MlDsa.invNtt`).
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- The zetas table (Appendix B) at `Z`. -/
def ZetasIs (s : SvmState) (Z : UInt64) : Prop := ∀ k, k < 256 → coeff s Z k = zetas[k]!

/-- A polynomial of 256 coefficients, each below `q`. -/
def Reduced (P : Poly) : Prop := P.size = 256 ∧ ∀ j, j < 256 → P[j]! < q

/-- `s'` agrees with `s` outside `[a, a + n)`. -/
def Outside (a : UInt64) (n : Nat) (s s' : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat) → s'.mem x = s.mem x

/-! ### Arithmetic on `u64` values that stay small -/

/-- The program's `Q` is `q`. -/
theorem Q_toNat : Q.toNat = q := rfl
/-- `q` as a literal, for `omega`. -/
theorem q_val : q = 8380417 := rfl

/-- A `u64` below `2^32` survives the cast to `u32`. -/
theorem toUInt32_toNat {x : UInt64} (h : x.toNat < 2 ^ 32) : x.toUInt32.toNat = x.toNat := by
  rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt h]

/-- A value reduced modulo `Q` and stored as a `u32` is the value modulo `q`. -/
theorem modQ_toUInt32 (x : UInt64) : (x % Q).toUInt32.toNat = x.toNat % q := by
  have h : (x % Q).toNat = x.toNat % q := UInt64.toNat_mod _ _
  have := Nat.mod_lt x.toNat (show q > 0 by decide); have := q_val
  rw [toUInt32_toNat (by omega), h]

/-- Multiplication without wrap. -/
theorem u64_mul_toNat {x y : UInt64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-- Addition without wrap. -/
theorem u64_add_toNat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- The product of two `u32` values as `u64`s does not wrap. -/
theorem mul32_toNat {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat :=
  u64_mul_toNat (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by decide))

/-- `x + Q - y` without wrap, for `x < 2^32` and `y ≤ q`. -/
theorem addQ_sub_toNat {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat ≤ q) :
    (x + Q - y).toNat = x.toNat + q - y.toNat := by
  have := q_val
  have h1 : (x + Q).toNat = x.toNat + q := u64_add_toNat (by rw [Q_toNat]; omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]

/-- The two values a forward butterfly stores. -/
theorem ntt_vals (a u : UInt32) (z : UInt64) (hz : z.toNat < 2 ^ 32) :
    ((a.toUInt64 + Q - z * u.toUInt64 % Q) % Q).toUInt32.toNat =
        (a.toNat + q - z.toNat * u.toNat % q) % q ∧
      ((a.toUInt64 + z * u.toUInt64 % Q) % Q).toUInt32.toNat =
        (a.toNat + z.toNat * u.toNat % q) % q := by
  have ht : (z * u.toUInt64 % Q).toNat = z.toNat * u.toNat % q := by
    rw [UInt64.toNat_mod, mul32_toNat hz (by rw [UInt32.toNat_toUInt64]; exact u.toNat_lt),
      UInt32.toNat_toUInt64, Q_toNat]
  have hlt := Nat.mod_lt (z.toNat * u.toNat) (show q > 0 by decide)
  have ha := a.toNat_lt; have := q_val
  refine ⟨?_, ?_⟩
  · rw [modQ_toUInt32, addQ_sub_toNat (by rw [UInt32.toNat_toUInt64]; exact ha) (by omega), ht,
      UInt32.toNat_toUInt64]
  · rw [modQ_toUInt32, u64_add_toNat (by rw [ht, UInt32.toNat_toUInt64]; omega), ht,
      UInt32.toNat_toUInt64]

/-- The two values an inverse butterfly stores. -/
theorem invNtt_vals (t u : UInt32) (z : UInt64) (hz : z.toNat ≤ q) (hu : u.toNat < q) :
    ((t.toUInt64 + u.toUInt64) % Q).toUInt32.toNat = (t.toNat + u.toNat) % q ∧
      (z * ((t.toUInt64 + Q - u.toUInt64) % Q) % Q).toUInt32.toNat =
        z.toNat * ((t.toNat + q - u.toNat) % q) % q := by
  have ht := t.toNat_lt; have := q_val
  have hd : ((t.toUInt64 + Q - u.toUInt64) % Q).toNat = (t.toNat + q - u.toNat) % q := by
    rw [UInt64.toNat_mod, addQ_sub_toNat (by rw [UInt32.toNat_toUInt64]; exact ht)
      (by rw [UInt32.toNat_toUInt64]; omega), UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]; rfl
  have hlt := Nat.mod_lt (t.toNat + q - u.toNat) (show q > 0 by decide)
  refine ⟨?_, ?_⟩
  · rw [modQ_toUInt32, u64_add_toNat (by simp only [UInt32.toNat_toUInt64]; omega),
      UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  · rw [modQ_toUInt32, mul32_toNat (by omega) (by rw [hd]; omega), hd]


/-! ### Memory -/

/-- `Outside` composes. -/
theorem outside_trans {a : UInt64} {n : Nat} {s1 s2 s3 : SvmState} (h1 : Outside a n s1 s2)
    (h2 : Outside a n s2 s3) : Outside a n s1 s3 :=
  fun x hx => (h2 x hx).trans (h1 x hx)

/-- The address of coefficient `i` as a number. -/
theorem offset_toNat {p : UInt64} (hp : p.toNat + 1024 ≤ 2 ^ 64) {i : Nat} (hi : i < 256) :
    (p + (4 * i).toUInt64).toNat = p.toNat + 4 * i := by
  rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega

/-- A coefficient store changes nothing outside the polynomial. -/
theorem outside_coeffWrite {p : UInt64} (hp : p.toNat + 1024 ≤ 2 ^ 64) (s : SvmState) {i : Nat}
    (hi : i < 256) (v : UInt32) : Outside p 1024 s (s.writeU32 (p + (4 * i).toUInt64) v) :=
  fun x hx => mem_writeU32_outside s _ x v (by rw [offset_toNat hp hi]; omega)
    (by rw [offset_toNat hp hi]; omega)

/-- The zetas table survives changes outside it. -/
theorem zetasIs_outside {s s' : SvmState} {w Z : UInt64} (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat) (hz : ZetasIs s Z)
    (ho : Outside w 1024 s s') : ZetasIs s' Z := fun k hk => by
  rw [← hz k hk]; exact coeff_congr hZ (fun x h1 h2 => ho x (by omega)) k hk

/-- `zetas` entries are reduced. -/
theorem zetas_lt {k : Nat} (hk : k < 256) : zetas[k]! < q := by
  unfold zetas; rw [getElem!_map_range _ _ _ hk]; exact Nat.mod_lt _ (by decide)

/-- Memory at `w` holds the reduced `P`, and nothing else changed since `s0`. -/
def InPlace (s0 s : SvmState) (w : UInt64) (P : Poly) : Prop :=
  PolyIs s w P ∧ Reduced P ∧ Outside w 1024 s0 s

/-- Storing a reduced coefficient keeps `InPlace`. -/
theorem inPlace_write {s0 s : SvmState} {w : UInt64} {P : Poly} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    (h : InPlace s0 s w P) {i : Nat} (hi : i < 256) (v : UInt32) (hv : v.toNat < q) :
    InPlace s0 (s.writeU32 (w + (4 * i).toUInt64) v) w (P.set! i v.toNat) := by
  obtain ⟨hP, ⟨hs, hr⟩, ho⟩ := h
  refine ⟨fun j hj => ?_, ⟨by simp [Array.set!, hs], fun j hj => ?_⟩,
    outside_trans ho (outside_coeffWrite hw s hi v)⟩
  · rw [coeff_writeU32 s w hw i j hi hj v]
    by_cases e : j = i
    · subst e; rw [ite_pos' rfl, getElem!_set!_same _ _ _ (by omega)]
    · rw [ite_neg' e, getElem!_set!_ne _ _ _ _ e]; exact hP j hj
  · by_cases e : j = i
    · subst e; rw [getElem!_set!_same _ _ _ (by omega)]; exact hv
    · rw [getElem!_set!_ne _ _ _ _ e]; exact hr j hj

/-- The second of two stores at one index wins. -/
theorem poly_set!_set! (A : Poly) (k a b : Nat) : (A.set! k a).set! k b = A.set! k b :=
  Array.setIfInBounds_setIfInBounds _

/-! ### Loops -/

/-- An `svm_for` loop `f` run from `j` for `k` steps. If each step from a state related to `a`
reaches the next call in a state related to `g a j`, the loop ends in a state related to the left
fold of `g` over `j, …, j + k − 1`. -/
theorem loop_run {α : Type} (f : UInt64 → SolanaM Unit) (bound : UInt64)
    (R : SvmState → α → Prop) (g : α → Nat → α) (hstop : ∀ s, f bound s = .ok () s)
    (hstep : ∀ j, j < bound → ∀ s a, R s a →
      ∃ s', f j s = f (j + 1) s' ∧ R s' (g a j.toNat)) :
    ∀ k j s a, j.toNat + k = bound.toNat → R s a →
      ∃ s', f j s = .ok () s' ∧ R s' ((List.range' j.toNat k).foldl g a) := by
  intro k
  induction k with
  | zero =>
    intro j s a hk hR
    have : j = bound := UInt64.toNat_inj.mp (by omega)
    subst this
    exact ⟨s, hstop s, hR⟩
  | succ k ih =>
    intro j s a hk hR
    have hj : j < bound := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hj1 := LeanSVM.Loop.toNat_succ_of_lt hj
    obtain ⟨s1, e1, h1⟩ := hstep j hj s a hR
    obtain ⟨s2, e2, h2⟩ := ih (j + 1) s1 _ (by omega) h1
    rw [hj1] at h2
    exact ⟨s2, e1.trans e2, h2⟩

/-! ### The zetas table -/

set_option maxRecDepth 4000 in
/-- `BitRev8` on `[0, 256)`: the program's bit operations agree with the specification's bit
lists, and the permutation is its own inverse. A closed check of 256 cases. -/
theorem bitRev8_facts : ∀ m, m < 256 →
    (MlDsaProgram.bitRev8 m.toUInt64).toNat = MlDsa.bitRev8 m ∧ MlDsa.bitRev8 m < 256 ∧
      MlDsa.bitRev8 (MlDsa.bitRev8 m) = m := by
  decide

/-- The program's `bitRev8` is the specification's on a `u64` below 256. -/
theorem prog_bitRev8 {i : UInt64} (hi : i.toNat < 256) :
    (MlDsaProgram.bitRev8 i).toNat = MlDsa.bitRev8 i.toNat := by
  have := (bitRev8_facts i.toNat hi).1
  rwa [show i.toNat.toUInt64 = i from UInt64.toNat_inj.mp (by simp [Nat.toUInt64])] at this

/-- `ζ^i mod q · ζ mod q = ζ^(i+1) mod q`, computed in `u64`. -/
theorem power_step {power : UInt64} {i : Nat} (hp : power.toNat = zeta ^ i % q) :
    (power * ZETA % Q).toNat = zeta ^ (i + 1) % q := by
  have hlt := Nat.mod_lt (zeta ^ i) (show q > 0 by decide)
  have := q_val
  rw [UInt64.toNat_mod, u64_mul_toNat (by rw [hp, show ZETA.toNat = 1753 from rfl]; omega), hp,
    Q_toNat,     show ZETA.toNat = zeta from rfl, Nat.pow_succ, Nat.mod_mul_mod]

/-- `zetasLoop` from `i`: entry `BitRev8(m)` holds `ζ^m mod q` for every `m ≥ i`, the others
keep their value, and nothing outside the table changes. -/
theorem zetasLoop_run {Z : UInt64} (hZ : Z.toNat + 1024 ≤ 2 ^ 64) :
    ∀ (k : Nat) (i power : UInt64) (s : SvmState), i.toNat + k = 256 →
      power.toNat = zeta ^ i.toNat % q →
      ∃ s', zetasLoop Z power i s = .ok () s' ∧ Outside Z 1024 s s' ∧
        ∀ m, m < 256 → coeff s' Z (MlDsa.bitRev8 m) =
          if m < i.toNat then coeff s Z (MlDsa.bitRev8 m) else zeta ^ m % q := by
  intro k
  induction k with
  | zero =>
    intro i power s hk _
    have hi : ¬ i < 256 := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega
    refine ⟨s, by rw [zetasLoop.eq_1, dite_neg' hi]; rfl, fun _ _ => rfl, fun m hm => ?_⟩
    rw [ite_pos' (by omega)]
  | succ k ih =>
    intro i power s hk hp
    have hi' : i.toNat < 256 := by omega
    have hi : i < 256 := UInt64.lt_iff_toNat_lt.mpr hi'
    obtain ⟨_, hbr, hinv⟩ := bitRev8_facts i.toNat hi'
    have hpq : power.toNat < 2 ^ 32 := by
      have := Nat.mod_lt (zeta ^ i.toNat) (show q > 0 by decide); have := q_val; omega
    rw [zetasLoop.eq_1, dite_pos' hi, bind_storeU32,
      four_mul_eq _ (by rw [prog_bitRev8 hi']; omega), prog_bitRev8 hi']
    obtain ⟨s', e, ho, hv⟩ := ih (i + 1) (power * ZETA % Q)
      (s.writeU32 (Z + (4 * MlDsa.bitRev8 i.toNat).toUInt64) power.toUInt32)
      (by rw [LeanSVM.Loop.toNat_succ_of_lt hi]; omega)
      (by rw [LeanSVM.Loop.toNat_succ_of_lt hi]; exact power_step hp)
    refine ⟨s', e, outside_trans (outside_coeffWrite hZ s hbr _) ho, fun m hm => ?_⟩
    rw [hv m hm, LeanSVM.Loop.toNat_succ_of_lt hi, coeff_writeU32 s Z hZ _ _ hbr
      (bitRev8_facts m hm).2.1]
    by_cases e1 : m < i.toNat
    · have : MlDsa.bitRev8 m ≠ MlDsa.bitRev8 i.toNat := fun h => by
        have := congrArg MlDsa.bitRev8 h; rw [(bitRev8_facts m hm).2.2, hinv] at this; omega
      rw [ite_pos' (by omega), ite_neg' this, ite_pos' e1]
    · rw [ite_neg' e1]
      by_cases e2 : m = i.toNat
      · subst e2; rw [ite_pos' (by omega), ite_pos' rfl, toUInt32_toNat hpq, hp]
      · rw [ite_neg' (by omega)]

theorem initZetas_spec (Z : UInt64) (hZ : Z.toNat + 1024 ≤ 2 ^ 64) (s : SvmState) :
    ∃ s', initZetas Z s = .ok () s' ∧ ZetasIs s' Z ∧ Outside Z 1024 s s' := by
  obtain ⟨s', e, ho, hv⟩ := zetasLoop_run hZ 256 0 1 s rfl rfl
  refine ⟨s', e, fun k hk => ?_, ho⟩
  obtain ⟨_, hlt, hinv⟩ := bitRev8_facts k hk
  have := hv (MlDsa.bitRev8 k) hlt
  rw [show (0 : UInt64).toNat = 0 from rfl, hinv, ite_neg' (Nat.not_lt_zero _)] at this
  unfold zetas
  rw [getElem!_map_range _ _ _ hk]
  exact this

/-! ### Butterflies -/

/-- One forward butterfly (lines 12 to 14 of Algorithm 41) in memory. -/
theorem nttButterflies_step {w : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64) {z len stop : UInt64}
    (hz : z.toNat < 2 ^ 32) (hL : 0 < len.toNat) (hb : stop.toNat + len.toNat ≤ 256)
    (j : UInt64) (hj : j < stop) (s0 s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', nttButterflies w z len stop j s = nttButterflies w z len stop (j + 1) s' ∧
      InPlace s0 s' w (nttButterfly z.toNat len.toNat P j.toNat) := by
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  have hjl : (j + len).toNat = j.toNat + len.toNat := u64_add_toNat (by omega)
  rw [nttButterflies.eq_1 w z len stop j, dite_pos' hj]
  refine ⟨_, rfl, ?_⟩
  rw [four_mul_eq j (by omega), four_mul_eq (j + len) (by omega), hjl]
  have ha := h.1 j.toNat (by omega)
  have hu := h.1 (j.toNat + len.toNat) (by omega)
  unfold coeff at ha hu
  obtain ⟨v1, v2⟩ := ntt_vals (s.readU32 (w + (4 * j.toNat).toUInt64))
    (s.readU32 (w + (4 * (j.toNat + len.toNat)).toUInt64)) z hz
  rw [ha, hu] at v1 v2
  have h1 := inPlace_write hw h (i := j.toNat + len.toNat) (by omega) _
    (by rw [v1]; exact Nat.mod_lt _ (by decide))
  have h2 := inPlace_write hw h1 (i := j.toNat) (by omega) _
    (by rw [v2]; exact Nat.mod_lt _ (by decide))
  rw [v1, v2] at h2
  unfold nttButterfly
  dsimp only
  rw [getElem!_set!_ne _ _ _ _ (by omega)]
  exact h2

/-- One inverse butterfly (lines 12 to 15 of Algorithm 42) in memory. -/
theorem invNttButterflies_step {w : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64) {z len stop : UInt64}
    (hz : z.toNat ≤ q) (hL : 0 < len.toNat) (hb : stop.toNat + len.toNat ≤ 256)
    (j : UInt64) (hj : j < stop) (s0 s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', invNttButterflies w z len stop j s = invNttButterflies w z len stop (j + 1) s' ∧
      InPlace s0 s' w (invNttButterfly z.toNat len.toNat P j.toNat) := by
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  have hjl : (j + len).toNat = j.toNat + len.toNat := u64_add_toNat (by omega)
  rw [invNttButterflies.eq_1 w z len stop j, dite_pos' hj]
  refine ⟨_, rfl, ?_⟩
  rw [four_mul_eq j (by omega), four_mul_eq (j + len) (by omega), hjl]
  have ht := h.1 j.toNat (by omega)
  have hu := h.1 (j.toNat + len.toNat) (by omega)
  have hus := h.2.1.2 (j.toNat + len.toNat) (by omega)
  have hsz := h.2.1.1
  unfold coeff at ht hu
  obtain ⟨v1, v2⟩ := invNtt_vals (s.readU32 (w + (4 * j.toNat).toUInt64))
    (s.readU32 (w + (4 * (j.toNat + len.toNat)).toUInt64)) z hz (by rw [hu]; exact hus)
  rw [ht, hu] at v1 v2
  have h1 := inPlace_write hw h (i := j.toNat) (by omega) _
    (by rw [v1]; exact Nat.mod_lt _ (by decide))
  have h2 := inPlace_write hw h1 (i := j.toNat + len.toNat) (by omega) _
    (by rw [v2]; exact Nat.mod_lt _ (by decide))
  rw [v1, v2] at h2
  unfold invNttButterfly
  dsimp only
  rw [getElem!_set!_ne _ _ _ _ (by omega), poly_set!_set!,
    getElem!_set!_same _ _ _ (by simp [Array.set!, hsz]; omega)]
  exact h2


/-- Forward butterflies `start, …, stop − 1` in memory. -/
theorem nttButterflies_run {w : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64) {z len start stop : UInt64}
    (hz : z.toNat < 2 ^ 32) (hL : 0 < len.toNat) (hb : stop.toNat + len.toNat ≤ 256)
    (hk : start.toNat + len.toNat = stop.toNat) (s0 s : SvmState) (P : Poly)
    (h : InPlace s0 s w P) :
    ∃ s', nttButterflies w z len stop start s = .ok () s' ∧
      InPlace s0 s' w
        ((List.range' start.toNat len.toNat).foldl (nttButterfly z.toNat len.toNat) P) :=
  loop_run (nttButterflies w z len stop) stop (fun s P => InPlace s0 s w P) _
    (fun s => by
      rw [nttButterflies.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (fun j hj s P h => nttButterflies_step hw hz hL hb j hj s0 s P h) len.toNat start s P hk h

/-- Inverse butterflies `start, …, stop − 1` in memory. -/
theorem invNttButterflies_run {w : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    {z len start stop : UInt64} (hz : z.toNat ≤ q) (hL : 0 < len.toNat)
    (hb : stop.toNat + len.toNat ≤ 256) (hk : start.toNat + len.toNat = stop.toNat)
    (s0 s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', invNttButterflies w z len stop start s = .ok () s' ∧
      InPlace s0 s' w
        ((List.range' start.toNat len.toNat).foldl (invNttButterfly z.toNat len.toNat) P) :=
  loop_run (invNttButterflies w z len stop) stop (fun s P => InPlace s0 s w P) _
    (fun s => by
      rw [invNttButterflies.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (fun j hj s P h => invNttButterflies_step hw hz hL hb j hj s0 s P h) len.toNat start s P hk h

/-! ### Layer arithmetic -/

/-- `1 <<< l = 2^l` for `l < 8`. -/
theorem one_shl_toNat {l : UInt64} (hl : l.toNat < 8) :
    ((1 : UInt64) <<< l).toNat = 2 ^ l.toNat := by
  have : 2 ^ l.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show l.toNat < 64 by omega)]
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]; exact Nat.mod_eq_of_lt this

/-- `c >>> l = c / 2^l` for `l < 8`. -/
theorem shr_toNat (c : UInt64) {l : UInt64} (hl : l.toNat < 8) :
    (c >>> l).toNat = c.toNat / 2 ^ l.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show l.toNat < 64 by omega)]

/-- In layer `l`, block length times block count is 128. -/
theorem len_mul_pow {l : Nat} (hl : l < 8) : 128 / 2 ^ l * 2 ^ l = 128 :=
  Nat.div_mul_cancel (show 2 ^ l ∣ 2 ^ 7 from Nat.pow_dvd_pow 2 (by omega))

/-- Blocks of length `L`, `B < M`, `L · M = 128`: block `B` ends by coefficient 256. -/
theorem block_bound {L M B : Nat} (hm : L * M = 128) (hB : B < M) : 2 * L * B + 2 * L ≤ 256 := by
  have := Nat.mul_le_mul_left (2 * L) (show B + 1 ≤ M by omega)
  rw [Nat.mul_assoc 2 L M, hm, Nat.mul_succ] at this; exact this

/-- `2 · len · b` without wrap. -/
theorem start_toNat {len b : UInt64} (h : 2 * len.toNat * b.toNat + 2 * len.toNat ≤ 256) :
    (2 * len * b).toNat = 2 * len.toNat * b.toNat := by
  have h2 : (2 * len).toNat = 2 * len.toNat :=
    u64_mul_toNat (by rw [show (2 : UInt64).toNat = 2 from rfl]; omega)
  rw [u64_mul_toNat (by rw [h2]; omega), h2]


/-! ### Blocks and layers of the NTT -/

/-- Layer `l` of Algorithm 41: block `b` runs its butterflies with `zetas[2^l + b]`. -/
def nttLayer (P : Poly) (l : Nat) : Poly :=
  (List.range (2 ^ l)).foldl (fun w b =>
    (List.range' (2 * (128 / 2 ^ l) * b) (128 / 2 ^ l)).foldl
      (nttButterfly zetas[2 ^ l + b]! (128 / 2 ^ l)) w) P

/-- `2^l ≤ 128` and `0 < 128 / 2^l` for a layer `l < 8`. -/
theorem layer_bounds {l : Nat} (hl : l < 8) : 2 ^ l ≤ 128 ∧ 0 < 128 / 2 ^ l := by
  have : 2 ^ l ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨this, Nat.div_pos this (Nat.two_pow_pos _)⟩

/-- One block of a forward layer in memory: load `zetas[2^l + b]`, run the block's butterflies. -/
theorem nttBlocks_step {w Z : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat)
    {layer : UInt64} (hl : layer.toNat < 8) (s0 : SvmState) (hz : ZetasIs s0 Z) (b : UInt64)
    (hb : b < 1 <<< layer) (s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', nttBlocks w Z layer (128 >>> layer) b s =
        nttBlocks w Z layer (128 >>> layer) (b + 1) s' ∧
      InPlace s0 s' w ((List.range' (2 * (128 / 2 ^ layer.toNat) * b.toNat)
        (128 / 2 ^ layer.toNat)).foldl
          (nttButterfly zetas[2 ^ layer.toNat + b.toNat]! (128 / 2 ^ layer.toNat)) P) := by
  have hB : b.toNat < 2 ^ layer.toNat := by
    rw [← one_shl_toNat hl]; exact UInt64.lt_iff_toNat_lt.mp hb
  have hlen : ((128 : UInt64) >>> layer).toNat = 128 / 2 ^ layer.toNat := shr_toNat 128 hl
  have hbnd := block_bound (len_mul_pow hl) hB
  have ⟨hp, hpos⟩ := layer_bounds hl
  have hk : (1 <<< layer + b).toNat = 2 ^ layer.toNat + b.toNat := by
    rw [u64_add_toNat (by rw [one_shl_toNat hl]; omega), one_shl_toNat hl]
  have hzv := zetasIs_outside hZ hd hz h.2.2 (2 ^ layer.toNat + b.toNat) (by omega)
  have hst := start_toNat (len := 128 >>> layer) (b := b) (by rw [hlen]; omega)
  unfold coeff at hzv
  rw [nttBlocks.eq_1 w Z layer _ b, dite_pos' hb, bind_loadU32, four_mul_eq _ (by omega), hk]
  obtain ⟨s', e, h'⟩ := nttButterflies_run hw
    (z := (s.readU32 (Z + (4 * (2 ^ layer.toNat + b.toNat)).toUInt64)).toUInt64)
    (start := (2 : UInt64) * (128 >>> layer) * b)
    (stop := (2 : UInt64) * (128 >>> layer) * b + 128 >>> layer)
    (by rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _) (by rw [hlen]; exact hpos)
    (by rw [u64_add_toNat (by rw [hst, hlen]; omega), hst, hlen]; omega)
    (u64_add_toNat (by rw [hst, hlen]; omega)).symm s0 s P h
  rw [bind_ok e]
  refine ⟨s', rfl, ?_⟩
  rw [UInt32.toNat_toUInt64, hzv, hst, hlen] at h'
  exact h'


/-- One forward layer in memory. -/
theorem nttLayers_step {w Z : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat)
    (s0 : SvmState) (hz : ZetasIs s0 Z) (layer : UInt64) (hl : layer < 8) (s : SvmState)
    (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', nttLayers w Z layer s = nttLayers w Z (layer + 1) s' ∧
      InPlace s0 s' w (nttLayer P layer.toNat) := by
  have hl' : layer.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hl
  obtain ⟨s', e, h'⟩ := loop_run (nttBlocks w Z layer (128 >>> layer)) (1 <<< layer)
    (fun s P => InPlace s0 s w P) (fun P b => (List.range' (2 * (128 / 2 ^ layer.toNat) * b)
      (128 / 2 ^ layer.toNat)).foldl
        (nttButterfly zetas[2 ^ layer.toNat + b]! (128 / 2 ^ layer.toNat)) P)
    (fun s => by
      rw [nttBlocks.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (nttBlocks_step hw hZ hd hl' s0 hz) (2 ^ layer.toNat) 0 s P
    (by rw [one_shl_toNat hl']; exact Nat.zero_add _) h
  rw [nttLayers.eq_1 w Z layer, dite_pos' hl, bind_ok e]
  refine ⟨s', rfl, ?_⟩
  unfold nttLayer
  rw [List.range_eq_range']
  exact h'

/-- `ntt` as a fold of `nttLayer` over the eight layers. -/
theorem ntt_eq (P : Poly) : MlDsa.ntt P = (List.range' 0 8).foldl nttLayer P := by
  rw [← List.range_eq_range']; rfl


theorem ntt_spec (w Z : UInt64) (hw : w.toNat + 1024 ≤ 2 ^ 64) (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat) (s : SvmState) (P : Poly)
    (hP : PolyIs s w P) (hr : Reduced P) (hz : ZetasIs s Z) :
    ∃ s', MlDsaProgram.ntt w Z s = .ok () s' ∧ PolyIs s' w (MlDsa.ntt P) ∧
      Reduced (MlDsa.ntt P) ∧ Outside w 1024 s s' := by
  obtain ⟨s', e, h'⟩ := loop_run (nttLayers w Z) 8 (fun s' P => InPlace s s' w P) nttLayer
    (fun s => by
      rw [nttLayers.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (nttLayers_step hw hZ hd s hz) 8 0 s P rfl ⟨hP, hr, fun _ _ => rfl⟩
  rw [ntt_eq]
  exact ⟨s', e, h'⟩


/-! ### Blocks and layers of the inverse NTT -/

/-- Layer `l` of Algorithm 42: block `b` runs its butterflies with
`−zetas[256/2^l − 1 − b]`. -/
def invNttLayer (P : Poly) (l : Nat) : Poly :=
  (List.range (128 / 2 ^ l)).foldl (fun w b =>
    (List.range' (2 * 2 ^ l * b) (2 ^ l)).foldl
      (invNttButterfly (q - zetas[256 / 2 ^ l - 1 - b]!) (2 ^ l)) w) P

/-- The zetas index of inverse block `b` in layer `l`, computed in `u64`. -/
theorem invIndex_toNat {l b : UInt64} (hl : l.toNat < 8) (hb : b.toNat < 128 / 2 ^ l.toNat) :
    ((256 >>> l) - 1 - b).toNat = 256 / 2 ^ l.toNat - 1 - b.toNat := by
  have h2 : 256 / 2 ^ l.toNat = 2 * (128 / 2 ^ l.toNat) :=
    Nat.mul_div_assoc 2 (show 2 ^ l.toNat ∣ 2 ^ 7 from Nat.pow_dvd_pow 2 (by omega))
  have hs : ((256 : UInt64) >>> l).toNat = 256 / 2 ^ l.toNat := shr_toNat 256 hl
  have h1 : ((256 : UInt64) >>> l - 1).toNat = 256 / 2 ^ l.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by rw [hs, show (1 : UInt64).toNat = 1 from rfl]; omega)), hs]; rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]

/-- One block of an inverse layer in memory: load `zetas[256/2^l − 1 − b]`, negate it, run the
block's butterflies. -/
theorem invNttBlocks_step {w Z : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat)
    {layer : UInt64} (hl : layer.toNat < 8) (s0 : SvmState) (hz : ZetasIs s0 Z) (b : UInt64)
    (hb : b < 128 >>> layer) (s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', invNttBlocks w Z layer (1 <<< layer) b s =
        invNttBlocks w Z layer (1 <<< layer) (b + 1) s' ∧
      InPlace s0 s' w ((List.range' (2 * 2 ^ layer.toNat * b.toNat) (2 ^ layer.toNat)).foldl
          (invNttButterfly (q - zetas[256 / 2 ^ layer.toNat - 1 - b.toNat]!)
            (2 ^ layer.toNat)) P) := by
  have hB : b.toNat < 128 / 2 ^ layer.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp hb
    rwa [show ((128 : UInt64) >>> layer).toNat = 128 / 2 ^ layer.toNat from
      shr_toNat 128 hl] at this
  have hlen : ((1 : UInt64) <<< layer).toNat = 2 ^ layer.toNat := one_shl_toNat hl
  have hbnd := block_bound (by rw [Nat.mul_comm]; exact len_mul_pow hl) hB
  have hpos := Nat.two_pow_pos layer.toNat
  have hk := invIndex_toNat hl hB
  have hK : 256 / 2 ^ layer.toNat - 1 - b.toNat < 256 := by
    have := Nat.div_le_self 256 (2 ^ layer.toNat); omega
  have hzv := zetasIs_outside hZ hd hz h.2.2 _ hK
  have hzl := zetas_lt hK
  have hst := start_toNat (len := 1 <<< layer) (b := b) (by rw [hlen]; omega)
  unfold coeff at hzv
  rw [invNttBlocks.eq_1 w Z layer _ b, dite_pos' hb, bind_loadU32, four_mul_eq _ (by omega), hk]
  have hzn :
      (Q - (s.readU32 (Z + (4 * (256 / 2 ^ layer.toNat - 1 - b.toNat)).toUInt64)).toUInt64).toNat
        = q - zetas[256 / 2 ^ layer.toNat - 1 - b.toNat]! := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt32.toNat_toUInt64, hzv, Q_toNat]; omega)), UInt32.toNat_toUInt64, hzv, Q_toNat]
  obtain ⟨s', e, h'⟩ := invNttButterflies_run hw
    (z := Q - (s.readU32 (Z + (4 * (256 / 2 ^ layer.toNat - 1 - b.toNat)).toUInt64)).toUInt64)
    (start := (2 : UInt64) * (1 <<< layer) * b)
    (stop := (2 : UInt64) * (1 <<< layer) * b + 1 <<< layer)
    (by rw [hzn]; omega) (by rw [hlen]; exact hpos)
    (by rw [u64_add_toNat (by rw [hst, hlen]; omega), hst, hlen]; omega)
    (u64_add_toNat (by rw [hst, hlen]; omega)).symm s0 s P h
  rw [bind_ok e]
  refine ⟨s', rfl, ?_⟩
  rw [hzn, hst, hlen] at h'
  exact h'


/-- One inverse layer in memory. -/
theorem invNttLayers_step {w Z : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64)
    (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat)
    (s0 : SvmState) (hz : ZetasIs s0 Z) (layer : UInt64) (hl : layer < 8) (s : SvmState)
    (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', invNttLayers w Z layer s = invNttLayers w Z (layer + 1) s' ∧
      InPlace s0 s' w (invNttLayer P layer.toNat) := by
  have hl' : layer.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hl
  obtain ⟨s', e, h'⟩ := loop_run (invNttBlocks w Z layer (1 <<< layer)) (128 >>> layer)
    (fun s P => InPlace s0 s w P) (fun P b => (List.range' (2 * 2 ^ layer.toNat * b)
      (2 ^ layer.toNat)).foldl
        (invNttButterfly (q - zetas[256 / 2 ^ layer.toNat - 1 - b]!) (2 ^ layer.toNat)) P)
    (fun s => by
      rw [invNttBlocks.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (invNttBlocks_step hw hZ hd hl' s0 hz) (128 / 2 ^ layer.toNat) 0 s P
    (by rw [show ((128 : UInt64) >>> layer).toNat = 128 / 2 ^ layer.toNat from shr_toNat 128 hl'];
        exact Nat.zero_add _) h
  rw [invNttLayers.eq_1 w Z layer, dite_pos' hl, bind_ok e]
  refine ⟨s', rfl, ?_⟩
  unfold invNttLayer
  rw [List.range_eq_range']
  exact h'

/-- One coefficient scaled by `f = 256⁻¹` (line 23 of Algorithm 42) in memory. -/
theorem scale_step {w : UInt64} (hw : w.toNat + 1024 ≤ 2 ^ 64) (s0 : SvmState) (j : UInt64)
    (hj : j < 256) (s : SvmState) (P : Poly) (h : InPlace s0 s w P) :
    ∃ s', scale w j s = scale w (j + 1) s' ∧
      InPlace s0 s' w (P.set! j.toNat (MlDsa.NTT_INV_F * P[j.toNat]! % q)) := by
  have hj' : j.toNat < 256 := UInt64.lt_iff_toNat_lt.mp hj
  rw [scale.eq_1 w j, dite_pos' hj]
  refine ⟨_, rfl, ?_⟩
  rw [four_mul_eq j (by omega)]
  have ha := h.1 j.toNat hj'
  unfold coeff at ha
  have hv : (MlDsaProgram.NTT_INV_F * (s.readU32 (w + (4 * j.toNat).toUInt64)).toUInt64 %
      Q).toUInt32.toNat = MlDsa.NTT_INV_F * P[j.toNat]! % q := by
    rw [modQ_toUInt32,
      mul32_toNat (by decide) (by rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _),
      UInt32.toNat_toUInt64, ha]; rfl
  have h1 := inPlace_write hw h (i := j.toNat) hj' _ (by rw [hv]; exact Nat.mod_lt _ (by decide))
  rw [hv] at h1
  exact h1

/-- Setting each coefficient `m ∈ [i, i + k)` to `f` of itself, one at a time. -/
theorem foldl_set_get (f : Nat → Nat) : ∀ (k i : Nat) (A : Poly),
    ((List.range' i k).foldl (fun A j => A.set! j (f A[j]!)) A).size = A.size ∧
    ∀ m, m < A.size → ((List.range' i k).foldl (fun A j => A.set! j (f A[j]!)) A)[m]! =
      if i ≤ m ∧ m < i + k then f A[m]! else A[m]! := by
  intro k
  induction k with
  | zero => intro i A; exact ⟨rfl, fun m _ => by rw [ite_neg' (by omega)]; rfl⟩
  | succ k ih =>
    intro i A
    rw [List.range'_succ, List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (i + 1) (A.set! i (f A[i]!))
    have hs : (A.set! i (f A[i]!)).size = A.size := by simp [Array.set!]
    refine ⟨h1.trans hs, fun m hm => ?_⟩
    rw [h2 m (by omega)]
    by_cases e : m = i
    · subst e; rw [ite_neg' (by omega), ite_pos' (by omega), getElem!_set!_same _ _ _ hm]
    · rw [getElem!_set!_ne _ _ _ _ e]
      by_cases c : i + 1 ≤ m ∧ m < i + 1 + k
      · rw [ite_pos' c, ite_pos' (by omega)]
      · rw [ite_neg' c, ite_neg' (by omega)]

/-- Scaling every coefficient one at a time is `Array.map`. -/
theorem foldl_set_map (f : Nat → Nat) (A : Poly) :
    (List.range' 0 A.size).foldl (fun A j => A.set! j (f A[j]!)) A = A.map f := by
  obtain ⟨h1, h2⟩ := foldl_set_get f A.size 0 A
  apply Array.ext (by rw [h1, Array.size_map])
  intro m hm1 _
  have hm : m < A.size := by rw [h1] at hm1; exact hm1
  rw [← getElem!_pos _ m hm1, h2 m hm, ite_pos' (by omega), Array.getElem_map,
    getElem!_pos A m hm]

/-- `invNtt` as the eight inverse layers, then the scaling. -/
theorem invNtt_eq (P : Poly) : MlDsa.invNtt P =
    ((List.range' 0 8).foldl invNttLayer P).map fun c => MlDsa.NTT_INV_F * c % q := by
  rw [← List.range_eq_range']; rfl

theorem invNtt_spec (w Z : UInt64) (hw : w.toNat + 1024 ≤ 2 ^ 64) (hZ : Z.toNat + 1024 ≤ 2 ^ 64)
    (hd : w.toNat + 1024 ≤ Z.toNat ∨ Z.toNat + 1024 ≤ w.toNat) (s : SvmState) (P : Poly)
    (hP : PolyIs s w P) (hr : Reduced P) (hz : ZetasIs s Z) :
    ∃ s', MlDsaProgram.invNtt w Z s = .ok () s' ∧ PolyIs s' w (MlDsa.invNtt P) ∧
      Reduced (MlDsa.invNtt P) ∧ Outside w 1024 s s' := by
  obtain ⟨s1, e1, h1⟩ :=
    loop_run (invNttLayers w Z) 8 (fun s' P => InPlace s s' w P) invNttLayer
    (fun s => by
      rw [invNttLayers.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (invNttLayers_step hw hZ hd s hz) 8 0 s P rfl ⟨hP, hr, fun _ _ => rfl⟩
  obtain ⟨s2, e2, h2⟩ := loop_run (scale w) 256 (fun s' P => InPlace s s' w P)
    (fun A j => A.set! j (MlDsa.NTT_INV_F * A[j]! % q))
    (fun s => by rw [scale.eq_1, dite_neg' (Nat.lt_irrefl _ ∘ UInt64.lt_iff_toNat_lt.mp)]; rfl)
    (scale_step hw s) 256 0 s1 _ rfl h1
  rw [show (0 : UInt64).toNat = 0 from rfl] at h1 h2
  have hmap := foldl_set_map (fun c => MlDsa.NTT_INV_F * c % q)
    ((List.range' 0 8).foldl invNttLayer P)
  rw [h1.2.1.1] at hmap
  rw [hmap] at h2
  unfold MlDsaProgram.invNtt
  rw [bind_ok e1, invNtt_eq]
  exact ⟨s2, e2, h2⟩

end MlDsaProof
