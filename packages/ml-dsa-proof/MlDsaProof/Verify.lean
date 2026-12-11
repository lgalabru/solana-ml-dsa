import MlDsaProof.Keeps

/-!
# The equivalence: the on-chain verifier computes FIPS 204

`verify_spec`: for a key account prepared from a public key `pk` (its rows hold `ExpandA(ρ)` and
`NTT(t1 · 2^d)`, its `tr` is `H(pk, 64)`) and for inputs in account or instruction memory, the
program's `verify` succeeds exactly when `MlDsa.verify ML_DSA_44` accepts the public key, message,
signature and context it reads, and fails with `invalidSignature` otherwise.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- Memory past the program's heap (account data and instruction data), not wrapping. -/
def Far (p : UInt64) (n : Nat) : Prop := 12884911472 ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64

/-- `t̂[i] = NTT(t1[i] · 2^d)` for the public key `pk` (Algorithm 8, line 9). -/
def tRow (pk : Shake.Bytes) (i : Nat) : Poly :=
  MlDsa.ntt (((pieces pk 32 (32 * t1Bits) ML_DSA_44.k).map fun z => simpleBitUnpack z (2 ^ t1Bits - 1))[i]!.map
    fun c => c * 2 ^ d % q)

/-- The sponge's rates, as the program names them. -/
theorem rate256 : Keccak.RATE_256.toNat = 136 := rfl
theorem rate256_ok : Keccak.RATE_256.toNat = 136 ∨ Keccak.RATE_256.toNat = 168 := Or.inl rfl

theorem heapEnd : Heap.END.toNat = 12884911472 := by decide
theorem heapMU : Heap.MU.toNat = 12884910336 := by decide
theorem heapW1 : Heap.W1.toNat = 12884909568 := by decide
theorem heapCT : Heap.C_TILDE.toNat = 12884911424 := by decide

/-- `μ`: the program's first hash, as the model sees it. -/
theorem mu_stream (tr ctxAll M : Shake.Bytes) :
    absorbS 136 (absorbS 136 (absorbByteS 136 (absorbS 136 initS tr) 0) ctxAll) M =
      absorbS 136 initS (tr ++ [0] ++ ctxAll ++ M) := by
  simp only [absorbS, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The response polynomials of a signature (Algorithm 27, line 3). -/
def zsOf (sigB : Shake.Bytes) : List (Array Int) :=
  (pieces sigB 32 (32 * ML_DSA_44.zBits) ML_DSA_44.l).map fun x =>
    bitUnpack x (ML_DSA_44.gamma1 - 1) ML_DSA_44.gamma1

/-- `w′ = NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ NTT(t1 · 2^d))`, row by row (Algorithm 8, line 9). -/
def wApproxOf (pk sigB : Shake.Bytes) (aHat : List (List Poly)) (c : Poly) : List Poly :=
  (List.range ML_DSA_44.k).map fun i =>
    MlDsa.invNtt (subNtt
      ((List.range ML_DSA_44.l).foldl (fun acc t =>
        addNtt acc (mulNtt aHat[i]![t]! ((zsOf sigB).map fun zi =>
          MlDsa.ntt (zi.map fun coeff => (coeff % (q : Int)).toNat))[t]!)) (Array.replicate n 0))
      (mulNtt (MlDsa.ntt c) (tRow pk i)))

/-- `w1′ = UseHint(h, w′)` (Algorithm 8, line 10). -/
def w1Of (pk sigB : Shake.Bytes) (h : Array (Array Bool)) (aHat : List (List Poly)) (c : Poly) :
    List Poly :=
  (List.range ML_DSA_44.k).map fun i =>
    (List.range n).toArray.map fun j => MlDsa.useHint ML_DSA_44 h[i]![j]! (wApproxOf pk sigB aHat c)[i]![j]!

/-- `ML-DSA.Verify` for ML-DSA-44 with its parts named. -/
theorem spec_verify (pk M sigB ctxB : Shake.Bytes) (hpk : pk.length = 1312) (hsig : sigB.length = 2420)
    (hctx : ctxB.length ≤ 255) :
    MlDsa.verify ML_DSA_44 pk M sigB ctxB =
      match hintBitUnpack ML_DSA_44 (sigB.drop 2336), expandA ML_DSA_44 (pk.take 32),
        sampleInBall ML_DSA_44 (sigB.take 32) with
      | some h, some aHat, some c =>
        normBelow (zsOf sigB) (ML_DSA_44.gamma1 - ML_DSA_44.beta) &&
          sigB.take 32 == H (H (H pk 64 ++ ([0, ctxB.length.toUInt8] ++ ctxB ++ M)) 64 ++
            w1Encode ML_DSA_44 (w1Of pk sigB h aHat c)) 32
      | _, _, _ => false := by
  simp only [MlDsa.verify, verifyInternal, verifyMu, sigDecode, pkDecode,
    show ¬ ctxB.length > 255 by omega, ite_false, hpk, hsig,
    show ML_DSA_44.pkBytes = 1312 from rfl, show ML_DSA_44.sigBytes = 2420 from rfl,
    ne_eq, not_true_eq_false, or_self]
  rfl

/-- `pieces` of bytes read from memory are reads at the pieces' offsets. -/
theorem pieces_readBytes (s : SvmState) (a : UInt64) (N skip size count : Nat)
    (h : skip + count * size ≤ N) :
    pieces (s.readBytes a N) skip size count =
      (List.range count).map fun t => s.readBytes (a + (skip + t * size).toUInt64) size := by
  unfold pieces
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  have h1 : skip + t * size + size ≤ N := by
    have : t * size + size ≤ count * size := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    omega
  rw [readBytes_drop' _ _ _ _ (by omega), readBytes_take' _ _ _ _ (by omega)]

/-- The response polynomials, read where the program decodes them. -/
theorem zsOf_eq (s : SvmState) (sig : UInt64) :
    zsOf (s.readBytes sig 2420) = (List.range 4).map (zAt s sig) := by
  unfold zsOf
  rw [pieces_readBytes _ _ _ _ _ _ (by decide), List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp, zAt, zOf]
  rw [show 32 + t * (32 * ML_DSA_44.zBits) = 32 + 576 * t by
    rw [show ML_DSA_44.zBits = 18 from rfl]; omega]
  rfl

/-- `‖z‖∞ < γ1 − β` is each response polynomial's check. -/
theorem normBelow_eq (s : SvmState) (sig : UInt64) :
    normBelow (zsOf (s.readBytes sig 2420)) (ML_DSA_44.gamma1 - ML_DSA_44.beta) = true ↔
      ∀ t, t < 4 → zOk s sig t = true := by
  rw [zsOf_eq]
  unfold normBelow zOk
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp]

/-- An invariant every step of an `Option` fold keeps holds of its result. -/
theorem foldlM_option_inv {α β : Type} (P : α → Prop) (f : α → β → Option α) :
    ∀ (l : List β) (a r : α), P a → (∀ a b x, P a → f a x = some b → P b) →
      l.foldlM f a = some r → P r := by
  intro l
  induction l with
  | nil => intro a r ha _ h; simp at h; rw [← h]; exact ha
  | cons x xs ih =>
    intro a r ha hf h
    simp only [List.foldlM_cons] at h
    cases hb : f a x with
    | none => rw [hb] at h; simp at h
    | some b => rw [hb] at h; exact ih b r (hf a b x ha hb) hf h

theorem reduced_get {c : Poly} (h : Reduced c) (j : Nat) : c[j]! < q := by
  by_cases hj : j < 256
  · exact h.2 j hj
  · rw [getElem!_neg _ _ (by rw [h.1]; omega)]; decide

theorem reduced_set {c : Poly} (h : Reduced c) (i v : Nat) (hv : v < q) : Reduced (c.set! i v) := by
  refine ⟨by simp [Array.set!, h.1], fun k hk => ?_⟩
  by_cases hki : k = i
  · subst hki; rw [getElem!_set!_same _ _ _ (by rw [h.1]; exact hk)]; exact hv
  · rw [getElem!_set!_ne _ _ _ _ hki]; exact h.2 k hk

/-- SampleInBall's polynomial has 256 coefficients, each `0`, `1` or `q − 1`. -/
theorem sampleInBall_reduced (rho : Shake.Bytes) (C : Poly)
    (h : MlDsa.sampleInBall ML_DSA_44 rho = some C) : Reduced C := by
  unfold MlDsa.sampleInBall at h
  simp only [bind, Option.bind] at h
  split at h
  · simp at h
  · rename_i r hr
    obtain ⟨c, pos⟩ := r
    simp only [pure, Option.some.injEq] at h
    subst h
    apply foldlM_option_inv (fun (st : Poly × Nat) => Reduced st.1) _ _ _ _ _ _ hr
    · refine ⟨by simp, fun j hj => ?_⟩
      simp [show j < n from hj]
    · intro a b x ha hab
      obtain ⟨c0, p0⟩ := a
      simp only [] at hab
      split at hab
      · simp at hab
      · rename_i jp _
        obtain ⟨j, p1⟩ := jp
        simp only [pure, Option.some.injEq] at hab
        subst hab
        exact reduced_set (reduced_set ha _ _ (reduced_get ha j)) _ _ (by split <;> decide)

/-- A prepared key survives runs that keep its account bytes. -/
theorem keyRows_keep {s t : SvmState} {key : UInt64} {Ar : Nat → List Poly} {Tr : Nat → Poly}
    (hk : Far key 21864) (h : Keeps key 21864 s t) (hR : KeyRows s key Ar Tr) : KeyRows t key Ar Tr := by
  have hk1 := hk.1; have hk2 := hk.2
  intro i hi
  have hrow : ∀ c : Nat, c ≤ 4096 → (rowPtr key i + c.toUInt64).toNat = key.toNat + 1384 + 5120 * i + c :=
    fun c hc => by
      unfold rowPtr; rw [UInt64.toNat_add, UInt64.toNat_add, toNat_small (by omega), toNat_small (by omega)]
      omega
  refine ⟨fun t ht => ⟨?_, ((hR i hi).1 t ht).2⟩, ?_, (hR i hi).2.2⟩
  · exact (h.sub ⟨by rw [hrow _ (by omega)]; omega, by rw [hrow _ (by omega)]; omega⟩).polyIs
      (by rw [hrow _ (by omega)]; omega) ((hR i hi).1 t ht).1
  · exact (h.sub ⟨by rw [hrow _ (by omega)]; omega, by rw [hrow _ (by omega)]; omega⟩).polyIs
      (by rw [hrow _ (by omega)]; omega) (hR i hi).2.1

theorem keeps_far_sponge {p : UInt64} {n : Nat} {s s' : SvmState} (hp : Far p n) (h : SpongeFrame s s') :
    Keeps p n s s' :=
  keeps_sponge h (Or.inr (by have := hp.1; rw [SP_toNat]; unfold SPONGE_REGION; omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Algorithm 3, `ML-DSA.Verify(pk, M, σ, ctx)`, for ML-DSA-44 and a prepared key: `verify`
succeeds exactly when the specification accepts. -/
theorem verify_spec (s : SvmState) (key ctx msg msgLen sig : UInt64)
    (hkey : Far key 21864) (hctx : Far ctx 256) (hmsg : Far msg msgLen.toNat) (hsig : Far sig 2420)
    (A : List (List Poly))
    (hA : expandA ML_DSA_44 ((s.readBytes (key + 8) 1312).take 32) = some A)
    (htr : s.readBytes (key + 1320) 64 = H (s.readBytes (key + 8) 1312) 64)
    (hrows : KeyRows s key (fun i => A[i]!) (tRow (s.readBytes (key + 8) 1312))) :
    ∃ s', MlDsaProgram.verify key ctx msg msgLen sig s =
      if MlDsa.verify ML_DSA_44 (s.readBytes (key + 8) 1312) (s.readBytes msg msgLen.toNat)
          (s.readBytes sig 2420) (s.readBytes (ctx + 1) (s.readU8 ctx).toNat)
      then .ok () s' else .err MlDsaError.invalidSignature.err s' := by
  have hE := heapEnd
  obtain ⟨hk1, hk2⟩ := hkey; obtain ⟨hc1, hc2⟩ := hctx; obtain ⟨hm1, hm2⟩ := hmsg
  obtain ⟨hs1, hs2⟩ := hsig
  generalize hpk : s.readBytes (key + 8) 1312 = pk at hA htr hrows
  generalize hM : s.readBytes msg msgLen.toNat = M
  generalize hsigB : s.readBytes sig 2420 = sigB
  generalize hL : (s.readU8 ctx).toNat = L
  generalize hctxB : s.readBytes (ctx + 1) L = ctxB
  rw [MlDsaProgram.verify]
  -- the zetas table
  obtain ⟨t1, e1, z1, f1⟩ := initZetas_spec Heap.ZETAS (by decide) s
  rw [bind_ok e1]
  -- μ = H(tr ‖ M′, 64)
  obtain ⟨t2, e2, sp2, f2⟩ := init_spec Keccak.RATE_256.toNat t1
  rw [bind_ok e2]
  have hSP := SP_toNat
  have hZe : Heap.ZETAS.toNat = 12884902400 := by decide
  -- every far region survives the heap work: one lemma per kind of frame
  have farZ : ∀ {p : UInt64} {n : Nat}, Far p n → ∀ {a b : SvmState}, Outside Heap.ZETAS 1024 a b →
      Keeps p n a b := fun hp _ _ h => keeps_outside h (Or.inr (by have := hp.1; rw [hZe]; omega))
  have farS : ∀ {p : UInt64} {n : Nat}, Far p n → ∀ {a b : SvmState}, SpongeFrame a b →
      Keeps p n a b := fun hp _ _ h => keeps_far_sponge hp h
  have hktr : key + KEY_TR = key + (1320 : Nat).toUInt64 := rfl
  have hktrN : (key + KEY_TR).toNat = key.toNat + 1320 := by
    rw [UInt64.toNat_add, show KEY_TR.toNat = 1320 from rfl]; omega
  have ftr : Far (key + KEY_TR) 64 := ⟨by rw [hktrN]; omega, by rw [hktrN]; omega⟩
  have rtr : t2.readBytes (key + KEY_TR) 64 = H pk 64 := by
    rw [((farZ ftr f1).trans (farS ftr f2)).readBytes ftr.2]
    exact htr
  obtain ⟨t3, e3, sp3, l3, f3⟩ := absorb_spec Keccak.RATE_256 rate256_ok (key + KEY_TR) 64 ftr.2
    (Or.inr (by have := ftr.1; rw [hSP]; unfold SPONGE_REGION; omega)) t2 initS sp2 (by rw [rate256]; decide)
  rw [bind_ok e3]
  obtain ⟨t4, e4, sp4, l4, f4⟩ := absorbByte_spec Keccak.RATE_256 rate256_ok t3 _ sp3 l3 0
  rw [bind_ok e4, bind_loadU8, UInt64.add_zero]
  have fctx : Far ctx 256 := ⟨hc1, hc2⟩
  have k04 : Keeps ctx 256 s t4 :=
    (farZ fctx f1).trans ((farS fctx f2).trans ((farS fctx f3).trans (farS fctx f4)))
  have hb : t4.readU8 ctx = s.readU8 ctx := k04 ctx (by omega) (by omega)
  rw [hb]
  have hLlt : L < 256 := by rw [← hL]; exact (s.readU8 ctx).toNat_lt
  have hlen : (1 + (s.readU8 ctx).toUInt64).toNat = 1 + L := by
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64, hL]; simp; omega
  obtain ⟨t5, e5, sp5, l5, f5⟩ := absorb_spec Keccak.RATE_256 rate256_ok ctx (1 + (s.readU8 ctx).toUInt64)
    (by rw [hlen]; omega) (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega)) t4 _ sp4 l4
  rw [bind_ok e5]
  have fmsg : Far msg msgLen.toNat := ⟨hm1, hm2⟩
  obtain ⟨t6, e6, sp6, l6, f6⟩ := absorb_spec Keccak.RATE_256 rate256_ok msg msgLen hm2
    (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega)) t5 _ sp5 l5
  rw [bind_ok e6]
  obtain ⟨t7, e7, sp7, f7⟩ := finish_spec Keccak.RATE_256 rate256_ok t6 _ sp6 l6
  rw [bind_ok e7]
  have hmu : (Heap.MU).toNat = 12884910336 := heapMU
  obtain ⟨t8, e8, rb8, sp8, f8⟩ := squeeze_spec Keccak.RATE_256 rate256_ok Heap.MU 64
    (by rw [hmu]; decide) (Or.inr (by rw [hmu, hSP]; decide)) 64 t7 _ 0 rfl (by decide) sp7
  rw [bind_ok e8]
  -- the bytes μ was computed from
  have rctx : t4.readBytes ctx (1 + L) = (s.readU8 ctx) :: ctxB := by
    rw [(k04.sub (b := ctx) (n := 1 + L) ⟨Nat.le_refl _, by omega⟩).readBytes (by omega)]
    rw [Nat.add_comm, ← hctxB]; rfl
  have rmsg : t5.readBytes msg msgLen.toNat = M := by
    rw [← hM]
    exact ((farZ fmsg f1).trans ((farS fmsg f2).trans ((farS fmsg f3).trans ((farS fmsg f4).trans
      (farS fmsg f5))))).readBytes hm2
  rw [show UInt64.toNat 64 = 64 from rfl, rtr, hlen, rctx, rmsg, rate256] at rb8
  rw [show Heap.MU + (0 : UInt64) = Heap.MU from UInt64.add_zero _, mu_stream,
    squeeze_absorb 136 (Or.inl rfl)] at rb8
  -- the specification, in parts
  have hpkl : pk.length = 1312 := by rw [← hpk]; exact readBytes_len _ _ _
  have hsigl : sigB.length = 2420 := by rw [← hsigB]; exact readBytes_len _ _ _
  have hctxl : ctxB.length = L := by rw [← hctxB]; exact readBytes_len _ _ _
  rw [spec_verify pk M sigB ctxB hpkl hsigl (by omega)]
  have hbyte : (s.readU8 ctx) = ctxB.length.toUInt8 := by
    rw [hctxl, ← hL]; apply UInt8.toNat_inj.mp; simp
  rw [hbyte] at rb8
  -- the signature survives the heap work
  have fsig : Far sig 2420 := ⟨hs1, hs2⟩
  have k08sig : Keeps sig 2420 s t8 := (farZ fsig f1).trans ((farS fsig f2).trans ((farS fsig f3).trans
    ((farS fsig f4).trans ((farS fsig f5).trans ((farS fsig f6).trans ((farS fsig f7).trans
    (keeps_frameExcept f8 (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))
      (Or.inr (by rw [hmu, show UInt64.toNat 64 = 64 from rfl]; omega)))))))))
  -- line 2 and 3: the hint
  have hhoff : sig + HINT_OFFSET = sig + (2336 : Nat).toUInt64 := rfl
  have hhN : (sig + HINT_OFFSET).toNat = sig.toNat + 2336 := by
    rw [hhoff, UInt64.toNat_add, toNat_small (by decide)]; omega
  have hH0 : Heap.HINT.toNat = 12884910400 := by decide
  have rhint : t8.readBytes (sig + HINT_OFFSET) 84 = sigB.drop 2336 := by
    rw [← hsigB, readBytes_drop' _ _ _ _ (by decide), ← hhoff]
    exact (k08sig.sub ⟨by rw [hhN]; omega, by rw [hhN]; omega⟩).readBytes (by rw [hhN]; omega)
  have hspec9 := hintBitUnpack_spec (sig + HINT_OFFSET) Heap.HINT (by rw [hhN]; omega)
    (by rw [hH0]; decide) (Or.inr (by rw [hhN, hH0]; omega)) t8
  rw [rhint] at hspec9
  revert hspec9
  cases hintBitUnpack ML_DSA_44 (sigB.drop 2336) with
  | none =>
    intro ⟨t9, e9⟩
    exact ⟨t9, by rw [bind_err e9]; rfl⟩
  | some h =>
  intro ⟨t9, e9, hh9, f9⟩
  rw [bind_ok e9, hA]
  have k09sig : Keeps sig 2420 s t9 :=
    k08sig.trans (keeps_outside f9 (Or.inr (by rw [hH0]; omega)))
  have hsigB9 : t9.readBytes sig 2420 = sigB := by rw [← hsigB]; exact k09sig.readBytes hs2
  have kz : ∀ {a b : SvmState}, SpongeFrame a b → Keeps Heap.ZETAS 1024 a b := fun h =>
    keeps_sponge h (Or.inr (by rw [hSP, hZe]; decide))
  have hz9 : ZetasIs t9 Heap.ZETAS := by
    apply Keeps.zetas _ z1
    exact (kz f2).trans ((kz f3).trans ((kz f4).trans ((kz f5).trans ((kz f6).trans ((kz f7).trans
      ((keeps_frameExcept f8 (Or.inr (by rw [hSP, hZe]; decide))
        (Or.inl (by rw [hZe, hmu]; decide))).trans
      (keeps_outside f9 (Or.inl (by rw [hZe, hH0]; decide)))))))))
  -- line 9's `NTT(z)`, with line 13's norm check
  obtain ⟨hgood, hbad⟩ := responses_loop sig (by rw [hE]; exact hs1) hs2 t9 4 t9 0 rfl (by decide)
    (fun _ _ => rfl) hz9 (fun u hu => by simp at hu)
  by_cases hall : ∀ t, t < 4 → zOk t9 sig t = true
  case neg =>
    have hu : ∃ u, (0 : UInt64).toNat ≤ u ∧ u < 4 ∧ zOk t9 sig u = false := by
      apply Classical.byContradiction; intro hn; apply hall
      intro t ht
      cases hz : zOk t9 sig t
      · exact absurd ⟨t, by simp, ht, hz⟩ hn
      · rfl
    obtain ⟨t10, e10⟩ := hbad hu
    refine ⟨t10, ?_⟩
    rw [bind_err e10]
    have hnorm : normBelow (zsOf sigB) (ML_DSA_44.gamma1 - ML_DSA_44.beta) = false := by
      rw [← hsigB9]
      cases h : normBelow (zsOf (t9.readBytes sig 2420)) (ML_DSA_44.gamma1 - ML_DSA_44.beta)
      · rfl
      · exact absurd ((normBelow_eq t9 sig).mp h) hall
    cases sampleInBall ML_DSA_44 (sigB.take 32) <;> simp [hnorm]
  case pos =>
  obtain ⟨t10, e10, hZ10, f10⟩ := hgood (fun u _ hu => hall u hu)
  rw [bind_ok e10]
  have hnorm : normBelow (zsOf sigB) (ML_DSA_44.gamma1 - ML_DSA_44.beta) = true := by
    rw [← hsigB9]; exact (normBelow_eq t9 sig).mpr hall
  rw [hnorm]
  -- line 8: c = SampleInBall(c̃), then NTT(c)
  have hCH : Heap.C_HAT.toNat = 12884903424 := by decide
  have hSG : Heap.SIGNS.toNat = 12884911456 := by decide
  have hZH : Heap.Z_HAT.toNat = 12884904448 := by decide
  have hsig10 : t10.readBytes sig 32 = sigB.take 32 := by
    rw [← hsigB, readBytes_take' _ _ _ _ (by decide)]
    exact ((k09sig.trans (keeps_outside f10 (Or.inr (by rw [hZH]; omega)))).sub
      ⟨Nat.le_refl _, by omega⟩).readBytes (by omega)
  have hball := sampleInBall_spec sig Heap.C_HAT (by omega) (Or.inr (by rw [hE]; omega))
    (by rw [hCH]; decide) (Or.inr (by rw [hCH, hSP]; decide)) (Or.inl (by rw [hCH, hSG]; decide)) t10
  rw [hsig10] at hball
  revert hball
  cases hsb : MlDsa.sampleInBall ML_DSA_44 (sigB.take 32) with
  | none =>
    intro ⟨t11, e11⟩
    exact ⟨t11, by rw [bind_err e11]; rfl⟩
  | some C =>
  intro ⟨t11, e11, hC11, f11⟩
  rw [bind_ok e11]
  simp only [Bool.true_and]
  have hAC : Heap.ACC.toNat = 12884908544 := by decide
  -- regions and the frames of steps 10 and 11
  have kb : ∀ {a : UInt64} {n : Nat}, (a.toNat + n ≤ Heap.C_HAT.toNat ∨ Heap.C_HAT.toNat + 1024 ≤ a.toNat) →
      (a.toNat + n ≤ Heap.SIGNS.toNat ∨ Heap.SIGNS.toNat + 16 ≤ a.toNat) →
      (a.toNat + n ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat) → Keeps a n t10 t11 :=
    fun h1 h2 h3 => keeps_ball f11 h3 h1 h2
  have hz11 : ZetasIs t11 Heap.ZETAS := by
    apply Keeps.zetas _ hz9
    exact (keeps_outside f10 (Or.inl (by rw [hZe, hZH]; decide))).trans
      (kb (Or.inl (by rw [hZe, hCH]; decide)) (Or.inl (by rw [hZe, hSG]; decide))
        (Or.inr (by rw [hZe, hSP]; decide)))
  obtain ⟨t12, e12, hC12, hR12, f12⟩ := ntt_spec Heap.C_HAT Heap.ZETAS (by rw [hCH]; decide) (by decide)
    (by rw [hCH, hZe]; decide) t11 C hC11 (sampleInBall_reduced _ _ hsb) hz11
  rw [bind_ok e12]
  -- lines 9 and 10, row by row
  have fkey : Far key 21864 := ⟨hk1, hk2⟩
  have k012key : Keeps key 21864 s t12 := by
    refine (farZ fkey f1).trans ((farS fkey f2).trans ((farS fkey f3).trans ((farS fkey f4).trans
      ((farS fkey f5).trans ((farS fkey f6).trans ((farS fkey f7).trans ?_))))))
    refine (keeps_frameExcept f8 (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))
      (Or.inr (by rw [hmu, show UInt64.toNat 64 = 64 from rfl]; omega))).trans ?_
    refine (keeps_outside f9 (Or.inr (by rw [hH0]; omega))).trans ?_
    refine (keeps_outside f10 (Or.inr (by rw [hZH]; omega))).trans ?_
    refine (kb (Or.inr (by rw [hCH]; omega)) (Or.inr (by rw [hSG]; omega))
      (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))).trans ?_
    exact keeps_outside f12 (Or.inr (by rw [hCH]; omega))
  let Zs : List Poly := (List.range 4).map (zHatAt t9 sig)
  have hZs : ∀ t, t < 4 → Zs[t]! = zHatAt t9 sig t := fun t ht => by
    simp only [Zs]; rw [getElem!_pos _ _ (by simp; exact ht)]; simp
  have hin : RowInputs t12 key (fun i => A[i]!) (tRow pk) Zs (MlDsa.ntt C) h := by
    refine ⟨keyRows_keep fkey k012key hrows, fun t ht => ?_, ⟨hC12, hR12⟩,
      (keeps_outside f12 (Or.inl (by rw [hZe, hCH]; decide))).zetas hz11, ?_⟩
    · have htN : (Heap.Z_HAT + (1024 * t).toUInt64).toNat = Heap.Z_HAT.toNat + 1024 * t := by
        rw [UInt64.toNat_add Heap.Z_HAT, toNat_small (by omega)]; omega
      rw [hZs t ht]
      refine ⟨?_, (hZ10 t ht).2⟩
      apply Keeps.polyIs _ (by rw [htN, hZH]; omega) (hZ10 t ht).1
      exact (kb (Or.inr (by rw [htN, hZH, hCH]; omega)) (Or.inl (by rw [htN, hZH, hSG]; omega))
        (Or.inr (by rw [htN, hZH, hSP]; unfold SPONGE_REGION; omega))).trans
        (keeps_outside f12 (Or.inr (by rw [htN, hZH, hCH]; omega)))
    · apply Keeps.hint _ hh9
      exact (keeps_outside f10 (Or.inr (by rw [hH0, hZH]; decide))).trans
        ((kb (Or.inr (by rw [hH0, hCH]; decide)) (Or.inl (by rw [hH0, hSG]; decide))
          (Or.inr (by rw [hH0, hSP]; decide))).trans
        (keeps_outside f12 (Or.inr (by rw [hH0, hCH]; decide))))
  obtain ⟨t13, e13, hw13, f13⟩ := rows_loop key (by rw [hE]; exact hk1) hk2 _ _ Zs (MlDsa.ntt C) h t12
    hin 4 t12 0 rfl (by decide) (fun _ _ => rfl) (fun u hu => by simp at hu)
  rw [bind_ok e13]
  -- line 12: c̃′ = H(μ ‖ w1Encode(w1′), λ/4)
  have hCT := heapCT
  have hW := heapW1
  obtain ⟨t14, e14, sp14, f14⟩ := init_spec Keccak.RATE_256.toNat t13
  rw [bind_ok e14]
  obtain ⟨t15, e15, sp15, l15, f15⟩ := absorb_spec Keccak.RATE_256 rate256_ok Heap.MU 64
    (by rw [hmu]; decide) (Or.inr (by rw [hmu, hSP]; decide)) t14 initS sp14 (by rw [rate256]; decide)
  rw [bind_ok e15]
  have hw768 : (K * W1_POLY_BYTES).toNat = 768 := rfl
  obtain ⟨t16, e16, sp16, l16, f16⟩ := absorb_spec Keccak.RATE_256 rate256_ok Heap.W1 (K * W1_POLY_BYTES)
    (by rw [hw768, hW]; decide) (Or.inr (by rw [hW, hSP]; decide)) t15 _ sp15 l15
  rw [bind_ok e16]
  obtain ⟨t17, e17, sp17, f17⟩ := finish_spec Keccak.RATE_256 rate256_ok t16 _ sp16 l16
  rw [bind_ok e17]
  obtain ⟨t18, e18, rb18, sp18, f18⟩ := squeeze_spec Keccak.RATE_256 rate256_ok Heap.C_TILDE C_TILDE_BYTES
    (by rw [hCT]; decide) (Or.inr (by rw [hCT, hSP]; decide)) 32 t17 _ 0 rfl (by decide) sp17
  rw [bind_ok e18]
  -- μ, as the second hash reads it
  have kmu : Keeps Heap.MU 64 t8 t14 := by
    refine (keeps_outside f9 (Or.inl (by rw [hmu, hH0]; decide))).trans ?_
    refine (keeps_outside f10 (Or.inr (by rw [hmu, hZH]; decide))).trans ?_
    refine (keeps_ball f11 (Or.inr (by rw [hmu, hSP]; decide)) (Or.inr (by rw [hmu, hCH]; decide))
      (Or.inl (by rw [hmu, hSG]; decide))).trans ?_
    refine (keeps_outside f12 (Or.inr (by rw [hmu, hCH]; decide))).trans ?_
    refine (keeps_outside f13 (Or.inr (by rw [hmu, hAC]; decide))).trans ?_
    exact keeps_sponge f14 (Or.inr (by rw [hmu, hSP]; decide))
  have rmu : t14.readBytes Heap.MU 64 =
      H (H pk 64 ++ ([0, ctxB.length.toUInt8] ++ ctxB ++ M)) 64 := by
    rw [kmu.readBytes (by rw [hmu]; decide), rb8]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  -- w1Encode(w1′), as the second hash reads it
  have kw : Keeps Heap.W1 768 t13 t15 :=
    (keeps_sponge f14 (Or.inr (by rw [hW, hSP]; decide))).trans
      (keeps_sponge f15 (Or.inr (by rw [hW, hSP]; decide)))
  have rw1 : t15.readBytes Heap.W1 768 = w1Encode ML_DSA_44 (w1Of pk sigB h A C) := by
    rw [kw.readBytes (by rw [hW]; decide)]
    -- the four rows, one after another
    have split : t13.readBytes Heap.W1 768 =
        t13.readBytes (Heap.W1 + (192 * 0).toUInt64) 192 ++ t13.readBytes (Heap.W1 + (192 * 1).toUInt64) 192 ++
        t13.readBytes (Heap.W1 + (192 * 2).toUInt64) 192 ++ t13.readBytes (Heap.W1 + (192 * 3).toUInt64) 192 := by
      rw [show (768 : Nat) = 192 + (192 + (192 + 192)) from rfl, readBytes_add, readBytes_add, readBytes_add]
      simp only [List.append_assoc, UInt64.add_assoc]
      rfl
    rw [split, hw13 0 (by decide), hw13 1 (by decide), hw13 2 (by decide), hw13 3 (by decide)]
    -- the specification's rows
    have hZsEq : (zsOf sigB).map (fun zi => MlDsa.ntt (zi.map fun coeff => (coeff % (q : Int)).toNat)) =
        Zs := by
      rw [← hsigB9, zsOf_eq, List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp, zHatAt]
    have hwa : ∀ i, i < 4 → (wApproxOf pk sigB A C)[i]! =
        MlDsa.invNtt (rowSpec A[i]! Zs (MlDsa.ntt C) (tRow pk i)) := by
      intro i hi
      unfold wApproxOf
      rw [getElem!_pos _ _ (by simp [show ML_DSA_44.k = 4 from rfl]; exact hi), List.getElem_map,
        List.getElem_range, hZsEq]
      rfl
    unfold w1Encode w1Of rowBytes
    simp only [show ML_DSA_44.k = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [hwa 0 (by decide), hwa 1 (by decide), hwa 2 (by decide), hwa 3 (by decide)]
  rw [show UInt64.toNat 64 = 64 from rfl, rmu, hw768, rw1, rate256,
    show Heap.C_TILDE + (0 : UInt64) = Heap.C_TILDE from UInt64.add_zero _] at rb18
  rw [absorbS_append] at rb18
  rw [squeeze_absorb 136 (Or.inl rfl)] at rb18
  -- line 13: c̃ = c̃′
  have ksig : Keeps sig 32 t10 t18 := by
    have fs : Far sig 32 := ⟨hs1, by omega⟩
    refine (keeps_ball f11 (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))
      (Or.inr (by rw [hCH]; omega)) (Or.inr (by rw [hSG]; omega))).trans ?_
    refine (keeps_outside f12 (Or.inr (by rw [hCH]; omega))).trans ?_
    refine (keeps_outside f13 (Or.inr (by rw [hAC]; omega))).trans ?_
    refine (farS fs f14).trans ((farS fs f15).trans ((farS fs f16).trans ((farS fs f17).trans ?_)))
    exact keeps_frameExcept f18 (Or.inr (by rw [hSP]; unfold SPONGE_REGION; omega))
      (Or.inr (by rw [hCT, show UInt64.toNat 32 = 32 from rfl]; omega))
  have rsig : t18.readBytes sig 32 = sigB.take 32 := by
    rw [ksig.readBytes (by omega), hsig10]
  refine ⟨t18, ?_⟩
  rw [compare_loop sig 32 t18 0 rfl (by decide), UInt64.add_zero, UInt64.add_zero, rsig, rb18,
    show Shake.shake 136 = H from rfl]
  by_cases heq : sigB.take 32 = H (H (H pk 64 ++ ([0, ctxB.length.toUInt8] ++ ctxB ++ M)) 64 ++
      w1Encode ML_DSA_44 (w1Of pk sigB h A C)) 32
  · rw [ite_pos' heq, ite_pos' (by simp [heq])]
  · rw [ite_neg' heq, ite_neg' (by simpa using heq)]

end MlDsaProof
