import MlDsaProof.Verify

/-!
# Preparing a key

`prepareRow key r` fills row `r` of a key account: `Â[r][s] = RejNTTPoly(ρ ‖ s ‖ r)` for each
`s` (Algorithm 32's inner loop) and `t̂[r] = NTT(t1[r] · 2^d)`, then sets bit `r` of the rows
word. `prepareRow_spec` states what it leaves; `expandA_rows` links the rows to `ExpandA`; with
all four rows prepared, the key satisfies `verify_spec`'s hypotheses.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- Row `r` of `ExpandA(ρ)` (Algorithm 32, lines 2 to 5). -/
def expandRow (rho : Shake.Bytes) (r : Nat) : Option (List Poly) :=
  (List.range ML_DSA_44.l).mapM fun t => MlDsa.rejNTTPoly (rho ++ [t.toUInt8, r.toUInt8])

/-- What `prepareRow key r` may change outside the heap: row `r`'s 5,120 bytes and the rows word
at `key`. -/
def PrepFrame (key : UInt64) (r : Nat) (s s' : SvmState) : Prop :=
  ∀ x : UInt64, 12884911472 ≤ x.toNat →
    (x.toNat < (rowPtr key r).toNat ∨ (rowPtr key r).toNat + 5120 ≤ x.toNat) →
    (x.toNat < key.toNat ∨ key.toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x

/-- A four-step `Option` traversal succeeds exactly when each step does. -/
theorem mapM_four {α} [Inhabited α] (f : Nat → Option α) (A : List α) :
    [0, 1, 2, 3].mapM f = some A ↔ A.length = 4 ∧ ∀ r, r < 4 → f r = some A[r]! := by
  constructor
  · intro h
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
      simp [List.mapM_cons, h0, h1, h2, h3] at h
    subst h
    refine ⟨rfl, fun r hr => ?_⟩
    match r, hr with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro ⟨hl, h⟩
    match A, hl with
    | [a, b, c, d], _ =>
      simp [List.mapM_cons, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- A four-step `Option` traversal fails exactly when some step does. -/
theorem mapM_four_none {α} (f : Nat → Option α) :
    [0, 1, 2, 3].mapM f = none → ∃ u, u < 4 ∧ f u = none := by
  intro h
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp [List.mapM_cons, h0, h1, h2, h3] at h
  all_goals first
    | exact ⟨0, by decide, h0⟩ | exact ⟨1, by decide, h1⟩ | exact ⟨2, by decide, h2⟩
    | exact ⟨3, by decide, h3⟩

/-- `ExpandA` succeeds exactly when every row does, and its rows are theirs. -/
theorem expandA_rows (rho : Shake.Bytes) (A : List (List Poly)) :
    expandA ML_DSA_44 rho = some A ↔
      A.length = 4 ∧ ∀ r, r < 4 → expandRow rho r = some A[r]! :=
  mapM_four (expandRow rho) A

/-- Accepted coefficients are below `q`. -/
theorem coeffFromThreeBytes_lt {b0 b1 b2 : UInt8} {z : Nat}
    (h : coeffFromThreeBytes b0 b1 b2 = some z) : z < q := by
  unfold coeffFromThreeBytes at h
  dsimp only at h
  split at h <;> split at h
  all_goals cases h <;> assumption

/-- `rejNTTLoop` keeps every coefficient below `q`, and returns 256 of them. -/
theorem rejNTTLoop_reduced (s : Array UInt8) :
    ∀ (fuel pos : Nat) (a P : Poly), (∀ x ∈ a, x < q) → rejNTTLoop s fuel pos a = some P →
      Reduced P := by
  have done : ∀ a P : Poly, (∀ x ∈ a, x < q) → a.size = n → a = P → Reduced P := by
    intro a P ha hs he
    subst he
    refine ⟨hs, fun j hj => ?_⟩
    have hj' : j < a.size := by rw [hs]; exact hj
    rw [getElem!_pos a j hj']
    exact ha _ (Array.getElem_mem hj')
  intro fuel
  induction fuel with
  | zero =>
    intro pos a P ha h
    rw [rejNTTLoop] at h
    split at h
    · exact done a P ha (by assumption) (Option.some.inj h)
    · cases h
  | succ f ih =>
    intro pos a P ha h
    rw [rejNTTLoop] at h
    split at h
    · exact done a P ha (by assumption) (Option.some.inj h)
    · split at h
      · rename_i z hz
        refine ih _ _ P (fun x hx => ?_) h
        rcases Array.mem_push.mp hx with hx | hx
        · exact ha x hx
        · subst hx; exact coeffFromThreeBytes_lt hz
      · exact ih _ _ P ha h

/-- RejNTTPoly's coefficients are below `q`. -/
theorem rejNTTPoly_reduced (rho : Shake.Bytes) (P : Poly) (h : MlDsa.rejNTTPoly rho = some P) :
    Reduced P :=
  rejNTTLoop_reduced _ _ _ #[] P (fun x hx => by simp at hx) h

/-- `FrameExcept` for a range is one for any wider range. -/
theorem FrameExcept.widen {lo hi lo' hi' : Nat} {s s' : SvmState} (h : FrameExcept lo' hi' s s')
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : FrameExcept lo hi s s' :=
  fun a ha hb => h a ha (by omega)

/-- The byte cast of a `u64` is that of its number. -/
theorem u64_toNat_toUInt8 (x : UInt64) : x.toNat.toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp; simp

/-- Bytes past `key + 8` survive writing the rows word at `key`. -/
theorem keeps_writeU64 {a key : UInt64} {n : Nat} (s : SvmState) (v : UInt64)
    (hk : key.toNat + 8 ≤ 2 ^ 64) (hd : key.toNat + 8 ≤ a.toNat) :
    Keeps a n s (s.writeU64 key v) :=
  fun x h1 _ => LeanSVM.Verify.mem_writeU64_outside_span s key x v hk (fun hx => by
    unfold LeanSVM.Verify.inSpan at hx; rw [show (8 : UInt64).toNat = 8 from rfl] at hx; omega)

/-- Polynomial `t` of row `r`: `RejNTTPoly(ρ ‖ t ‖ r)`. -/
def rowPoly (rho : Shake.Bytes) (r t : Nat) : Option Poly :=
  MlDsa.rejNTTPoly (rho ++ [t.toUInt8, r.toUInt8])

/-- `expandRow` is a traversal of `[0, 1, 2, 3]`. -/
theorem expandRow_eq (rho : Shake.Bytes) (r : Nat) :
    expandRow rho r = [0, 1, 2, 3].mapM (rowPoly rho r) :=
  rfl

/-- Row `r` of a key starts `1384 + 5120 r` bytes in. -/
theorem rowPtr_toNat' {key : UInt64} (hkey : Far key 21864) {r : Nat} (hr : r < 4) :
    (rowPtr key r).toNat = key.toNat + 1384 + 5120 * r := by
  have := hkey.2
  unfold rowPtr
  rw [UInt64.toNat_add, toNat_small (by omega)]
  omega

/-- Offsets into row `r`, up to `t̂[r]`. -/
theorem rowPtr_toNat {key : UInt64} (hkey : Far key 21864) {r : Nat} (hr : r < 4) {c : Nat}
    (hc : c ≤ 4096) : (rowPtr key r + c.toUInt64).toNat = key.toNat + 1384 + 5120 * r + c := by
  have := hkey.2
  unfold rowPtr
  rw [UInt64.toNat_add, UInt64.toNat_add, toNat_small (by omega), toNat_small (by omega)]
  omega

/-- `expandRow` from polynomial `i` on: it fails with `samplingLimit` when some polynomial of the
row does, and otherwise leaves the row's four polynomials, changing only the sponge and the row. -/
theorem expandRow_loop (key : UInt64) (hkey : Far key 21864) (r : UInt64) (hr : r.toNat < 4)
    (s0 : SvmState) :
    ∀ (m : Nat) (s : SvmState) (i : UInt64), 4 - i.toNat = m → i.toNat ≤ 4 →
      FrameExcept (rowPtr key r.toNat).toNat ((rowPtr key r.toNat).toNat + 4096) s0 s →
      (∀ u, u < i.toNat → ∃ P, rowPoly (s0.readBytes (key + 8) 32) r.toNat u = some P ∧
        PolyIs s (rowPtr key r.toNat + (1024 * u).toUInt64) P) →
      (∃ s', MlDsaProgram.expandRow key (rowPtr key r.toNat) r i s =
          .err MlDsaError.samplingLimit.err s' ∧
        ∃ u, u < 4 ∧ rowPoly (s0.readBytes (key + 8) 32) r.toNat u = none) ∨
      (∃ s', MlDsaProgram.expandRow key (rowPtr key r.toNat) r i s = .ok () s' ∧
        (∀ u, u < 4 → ∃ P, rowPoly (s0.readBytes (key + 8) 32) r.toNat u = some P ∧
          PolyIs s' (rowPtr key r.toNat + (1024 * u).toUInt64) P) ∧
        FrameExcept (rowPtr key r.toNat).toNat ((rowPtr key r.toNat).toNat + 4096) s0 s') := by
  have hk1 := hkey.1; have hk2 := hkey.2
  have hSP := SP_toNat
  have hR0 := rowPtr_toNat' hkey hr
  intro m
  induction m with
  | zero =>
    intro s i hm hi hf hp
    rw [MlDsaProgram.expandRow, dite_neg' (by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; simp [L] at this; omega)]
    exact Or.inr ⟨s, rfl, fun u hu => hp u (by omega), hf⟩
  | succ m ih =>
    intro s i hm hi hf hp
    have hi4 : i.toNat < 4 := by omega
    rw [MlDsaProgram.expandRow, dite_pos' (UInt64.lt_iff_toNat_lt.mpr (by simp [L]; omega))]
    have hoff : rowPtr key r.toNat + i * POLY_BYTES =
        rowPtr key r.toNat + (1024 * i.toNat).toUInt64 := by
      congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, toNat_small (by omega), show POLY_BYTES.toNat = 1024 from rfl]; omega
    rw [hoff]
    have hoN := rowPtr_toNat hkey hr (c := 1024 * i.toNat) (by omega)
    have hkp : (key + KEY_PK).toNat = key.toNat + 8 := by
      rw [UInt64.toNat_add, show KEY_PK.toNat = 8 from rfl]; omega
    have hrho : s.readBytes (key + KEY_PK) 32 = s0.readBytes (key + 8) 32 :=
      (keeps_frameExcept hf (Or.inr (by rw [hkp, hSP]; unfold SPONGE_REGION; omega))
        (Or.inl (by rw [hkp, hR0]; omega))).readBytes (by rw [hkp]; omega)
    have spec := rejNTTPoly_spec (key + KEY_PK) (rowPtr key r.toNat + (1024 * i.toNat).toUInt64)
      (by rw [hkp]; omega) (Or.inr (by rw [hkp, hSP]; unfold SPONGE_REGION; omega))
      (by rw [hoN]; omega) (Or.inr (by rw [hoN, hSP]; unfold SPONGE_REGION; omega)) i r s
    rw [hrho, ← u64_toNat_toUInt8 i, ← u64_toNat_toUInt8 r] at spec
    change match rowPoly (s0.readBytes (key + 8) 32) r.toNat i.toNat with
      | some P => _ | none => _ at spec
    revert spec
    cases hg : rowPoly (s0.readBytes (key + 8) 32) r.toNat i.toNat with
    | none =>
      intro ⟨s', e'⟩
      exact Or.inl ⟨s', by rw [bind_err e'], i.toNat, hi4, hg⟩
    | some P =>
      intro ⟨s', e', hP, hf'⟩
      rw [bind_ok e']
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      refine ih s' (i + 1) (by omega) (by omega)
        (hf.trans (hf'.widen (by rw [hoN, hR0]; omega) (by rw [hoN, hR0]; omega))) ?_
      intro u hu
      by_cases hui : u = i.toNat
      · subst hui; exact ⟨P, hg, hP⟩
      · obtain ⟨Q, hQ, hPQ⟩ := hp u (by omega)
        have huN := rowPtr_toNat hkey hr (c := 1024 * u) (by omega)
        refine ⟨Q, hQ, Keeps.polyIs ?_ (by rw [huN]; omega) hPQ⟩
        exact keeps_frameExcept hf' (Or.inr (by rw [huN, hSP]; unfold SPONGE_REGION; omega))
          (by rw [huN, hoN]; omega)


/-- `t̂[i]` from the bytes of `t1[i]`, where the key stores them. -/
theorem tRow_eq (s : SvmState) (key : UInt64) (i : Nat) (hi : i < 4) :
    tRow (s.readBytes (key + 8) 1312) i = MlDsa.ntt ((simpleBitUnpack
      (s.readBytes (key + 8 + (32 + i * 320).toUInt64) 320) (2 ^ t1Bits - 1)).map
        fun c => c * 2 ^ d % q) := by
  unfold tRow
  rw [show 32 * t1Bits = 320 from rfl, show ML_DSA_44.k = 4 from rfl,
    pieces_readBytes _ _ _ _ _ _ (by decide)]
  simp [hi]

/-- `t1[i] · 2^d mod q` is reduced. -/
theorem reduced_t1 (bs : Shake.Bytes) :
    Reduced ((simpleBitUnpack bs (2 ^ t1Bits - 1)).map fun c => c * 2 ^ d % q) := by
  have hs : ((simpleBitUnpack bs (2 ^ t1Bits - 1)).map fun c => c * 2 ^ d % q).size = 256 := by
    simp [simpleBitUnpack, n]
  refine ⟨hs, fun j hj => ?_⟩
  rw [getElem!_pos _ j (by rw [hs]; exact hj), Array.getElem_map]
  exact Nat.mod_lt _ (by decide)


/-- `prepareRow key r` fills row `r` with `Â[r]` and `t̂[r]` and sets bit `r` of the rows
word, or fails with `samplingLimit` when RejNTTPoly does. -/
theorem prepareRow_spec (key : UInt64) (hkey : Far key 21864) (r : UInt64) (hr : r.toNat < 4)
    (s : SvmState) :
    match expandRow ((s.readBytes (key + 8) 1312).take 32) r.toNat with
    | some row => ∃ s', prepareRow key r s = .ok () s' ∧
        (∀ t, t < 4 → PolyIs s' (rowPtr key r.toNat + (1024 * t).toUInt64) row[t]! ∧ Reduced row[t]!) ∧
        PolyIs s' (rowPtr key r.toNat + (4096 : Nat).toUInt64) (tRow (s.readBytes (key + 8) 1312) r.toNat) ∧
        Reduced (tRow (s.readBytes (key + 8) 1312) r.toNat) ∧
        s'.readU64 key = s.readU64 key ||| ((1 : UInt64) <<< r) ∧
        PrepFrame key r.toNat s s'
    | none => ∃ s', prepareRow key r s = .err MlDsaError.samplingLimit.err s' := by
  have hk1 := hkey.1; have hk2 := hkey.2
  have hSP := SP_toNat
  have hZe : Heap.ZETAS.toNat = 12884902400 := by decide
  have hR0 := rowPtr_toNat' hkey hr
  have hrow : key + KEY_POLYS + r * ROW_BYTES = rowPtr key r.toNat := by
    unfold rowPtr; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_small (by omega)]
    simp [KEY_POLYS, KEY_TR, KEY_PK, PK64, ROW_BYTES, L, POLY_BYTES]; omega
  rw [prepareRow]
  -- the zetas table
  obtain ⟨s1, e1, z1, f1⟩ := initZetas_spec Heap.ZETAS (by decide) s
  rw [bind_ok e1]
  dsimp only
  rw [hrow]
  -- the row of `Â`
  have hrho : s1.readBytes (key + 8) 32 = (s.readBytes (key + 8) 1312).take 32 := by
    have h8 : (key + 8).toNat = key.toNat + 8 := by
      rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl]; omega
    rw [readBytes_take' _ _ _ _ (by decide)]
    exact (keeps_outside f1 (Or.inr (by rw [h8, hZe]; omega))).readBytes (by rw [h8]; omega)
  have loop := expandRow_loop key hkey r hr s1 4 s1 0 rfl (by decide) (fun _ _ _ => rfl)
    (fun u hu => absurd hu (Nat.not_lt_zero _))
  rw [hrho] at loop
  rw [expandRow_eq]
  cases hA : [0, 1, 2, 3].mapM (rowPoly ((s.readBytes (key + 8) 1312).take 32) r.toNat) with
  | none =>
    obtain ⟨u, hu, hgu⟩ := mapM_four_none _ hA
    rcases loop with ⟨s2, e2, _⟩ | ⟨s2, e2, hall, _⟩
    · exact ⟨s2, by rw [bind_err e2]⟩
    · obtain ⟨P, hP, _⟩ := hall u hu; rw [hgu] at hP; cases hP
  | some row =>
    obtain ⟨_, hrowg⟩ := (mapM_four _ row).mp hA
    rcases loop with ⟨s2, e2, u, hu, hgu⟩ | ⟨s2, e2, hall, f2⟩
    · rw [hrowg u hu] at hgu; cases hgu
    rw [bind_ok e2]
    -- `t̂[r] = NTT(t1[r] · 2^d)`
    have hT : rowPtr key r.toNat + L * POLY_BYTES =
        rowPtr key r.toNat + (4096 : Nat).toUInt64 := rfl
    have hTN := rowPtr_toNat hkey hr (c := 4096) (Nat.le_refl _)
    have hsrc : key + KEY_PK + 32 + r * T1_POLY_BYTES =
        key + 8 + (32 + r.toNat * 320).toUInt64 := by
      have e : (32 : UInt64) + r * T1_POLY_BYTES = (32 + r.toNat * 320).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_mul, toNat_small (by omega),
          show T1_POLY_BYTES.toNat = 320 from rfl, show (32 : UInt64).toNat = 32 from rfl]; omega
      rw [UInt64.add_assoc, e]
    have hsrcN : (key + 8 + (32 + r.toNat * 320).toUInt64).toNat =
        key.toNat + 40 + 320 * r.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, toNat_small (by omega),
        show (8 : UInt64).toNat = 8 from rfl]; omega
    rw [hT, hsrc]
    obtain ⟨s3, e3, hP3, f3⟩ := decodeT1_spec (key + 8 + (32 + r.toNat * 320).toUInt64)
      (rowPtr key r.toNat + (4096 : Nat).toUInt64) (by rw [hsrcN]; omega) (by rw [hTN]; omega)
      (Or.inl (by rw [hsrcN, hTN]; omega)) s2
    rw [bind_ok e3]
    have hz3 : ZetasIs s3 Heap.ZETAS := Keeps.zetas
      ((keeps_frameExcept f2 (Or.inr (by rw [hZe, hSP]; decide))
        (Or.inl (by rw [hZe, hR0]; omega))).trans
        (keeps_outside f3 (Or.inl (by rw [hZe, hTN]; omega)))) z1
    obtain ⟨s4, e4, hP4, hr4, f4⟩ :=
      ntt_spec (rowPtr key r.toNat + (4096 : Nat).toUInt64) Heap.ZETAS
      (by rw [hTN]; omega) (by decide) (Or.inr (by rw [hTN, hZe]; omega)) s3 _ hP3 (reduced_t1 _)
      hz3
    rw [bind_ok e4]
    have ht1 : s2.readBytes (key + 8 + (32 + r.toNat * 320).toUInt64) 320 =
        s.readBytes (key + 8 + (32 + r.toNat * 320).toUInt64) 320 :=
      ((keeps_outside f1 (Or.inr (by rw [hsrcN, hZe]; omega))).trans
        (keeps_frameExcept f2 (Or.inr (by rw [hsrcN, hSP]; unfold SPONGE_REGION; omega))
          (Or.inl (by rw [hsrcN, hR0]; omega)))).readBytes (by rw [hsrcN]; omega)
    rw [ht1, ← tRow_eq s key r.toNat hr] at hP4 hr4
    -- the rows word
    rw [bind_loadU64, storeU64_run, show key + KEY_ROWS = key from UInt64.add_zero key]
    have k4 : Keeps key 8 s s4 :=
      (keeps_outside f1 (Or.inr (by rw [hZe]; omega))).trans
        ((keeps_frameExcept f2 (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))
          (Or.inl (by rw [hR0]; omega))).trans
        ((keeps_outside f3 (Or.inl (by rw [hTN]; omega))).trans
          (keeps_outside f4 (Or.inl (by rw [hTN]; omega)))))
    have hw : s4.readU64 key = s.readU64 key :=
      LeanSVM.Verify.readU64_eq_of_memEqRange (by omega) (fun x hx => k4 x hx.1 hx.2)
    rw [hw]
    refine ⟨_, rfl, fun t ht => ⟨?_, rejNTTPoly_reduced _ _ (hrowg t ht)⟩,
      Keeps.polyIs (keeps_writeU64 _ _ (by omega) (by rw [hTN]; omega)) (by rw [hTN]; omega) hP4,
      hr4, LeanSVM.Verify.readU64_writeU64_same' _ _ _, ?_⟩
    · obtain ⟨P, hP, hPs⟩ := hall t ht
      rw [hrowg t ht] at hP; cases hP
      have htN := rowPtr_toNat hkey hr (c := 1024 * t) (by omega)
      refine Keeps.polyIs ?_ (by rw [htN]; omega) hPs
      exact (keeps_outside f3 (Or.inl (by rw [htN, hTN]; omega))).trans
        ((keeps_outside f4 (Or.inl (by rw [htN, hTN]; omega))).trans
          (keeps_writeU64 _ _ (by omega) (by rw [htN]; omega)))
    · intro x hx hxr hxk
      rw [LeanSVM.Verify.mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => by
          unfold LeanSVM.Verify.inSpan at h; rw [show (8 : UInt64).toNat = 8 from rfl] at h; omega),
        f4 x (by rw [hTN]; omega), f3 x (by rw [hTN]; omega),
        f2 x (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega)) (by omega),
        f1 x (Or.inr (by rw [hZe]; omega))]


end MlDsaProof

namespace MlDsaProof

/-- info: 'MlDsaProof.prepareRow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepareRow_spec

end MlDsaProof
