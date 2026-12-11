import MlDsaProof.Round
import MlDsaProof.Bytes
import MlDsaProof.Stream

/-!
# The sponge's bytes

The state's byte `p` (`stateByte`, little-endian in lane `p / 8`) is the heap byte at `SP + p`.
A byte store into the state is `xorByte` of the model; a word store of `lane ⊕ u` XORs `u`'s
eight bytes in.
-/

open LeanSVM LeanSVM.Verify MlDsa MlDsaProgram

namespace MlDsaProof

theorem view_eq (s : SvmState) (i : Nat) (h : i < 64) :
    view s i = s.readU64 (SP + (8 * i).toUInt64) := by
  unfold view; rw [ite_pos' h]

theorem SP_add_toNat (p : Nat) (h : p < 2 ^ 32) : (SP + p.toUInt64).toNat = SP.toNat + p := by
  rw [UInt64.toNat_add, SP_toNat]; simp [Nat.toUInt64]; omega

/-- Byte `k` of word `i` of the sponge is the heap byte at `SP + 8i + k`. -/
theorem byteOf_view (s : SvmState) (i k : Nat) (hi : i < 64) (hk : k < 8) :
    byteOf (view s i) k = s.mem (SP + (8 * i + k).toUInt64) := by
  rw [view_eq s i hi, byteOf_readU64 _ _ _ hk]
  congr 1
  apply UInt64.toNat_inj.mp
  have := SP_toNat
  rw [UInt64.toNat_add, UInt64.toNat_add]; simp [Nat.toUInt64]; omega

/-- The state's byte `p` is the heap byte at `SP + p`. -/
theorem stateByte_lanesOf (s : SvmState) (p : Nat) (hp : p < 200) :
    stateByte (lanesOf s) p = s.mem (SP + p.toUInt64) := by
  unfold stateByte
  rw [lanesOf_get s _ (by omega)]
  have := byteOf_view s (p / 8) (p % 8) (by omega) (by omega)
  unfold byteOf at this
  rw [this, show 8 * (p / 8) + p % 8 = p by omega]

theorem SP_add_inj {m n : Nat} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) :
    (SP + m.toUInt64 = SP + n.toUInt64) ↔ m = n := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [SP_add_toNat m hm, SP_add_toNat n hn] at this; omega
  · intro h; rw [h]

theorem mem_writeU8_SP (s : SvmState) (p n : Nat) (hp : p < 2 ^ 32) (hn : n < 2 ^ 32) (v : UInt8) :
    (s.writeU8 (SP + p.toUInt64) v).mem (SP + n.toUInt64) =
      if n = p then v else s.mem (SP + n.toUInt64) := by
  unfold SvmState.writeU8
  by_cases h : n = p
  · subst h; simp
  · simp only [ite_neg' h]
    have : (SP + n.toUInt64 == SP + p.toUInt64) = false := by
      rw [beq_eq_false_iff_ne]; intro e; exact h ((SP_add_inj hn hp).mp e)
    simp [this]

theorem lanesOf_size' (s : SvmState) : (lanesOf s).size = 25 := by simp [lanesOf]

theorem xorByte_size (A : Array UInt64) (p : Nat) (b : UInt8) : (xorByte A p b).size = A.size := by
  simp [xorByte, Array.set!]

/-- Two lane arrays of size 25 are equal when their lanes are. -/
theorem lanes_ext {A B : Array UInt64} (hA : A.size = 25) (hB : B.size = 25)
    (h : ∀ j, j < 25 → A[j]! = B[j]!) : A = B := by
  apply Array.ext (by rw [hA, hB])
  intro j h1 h2
  have := h j (by omega)
  simp only [getElem!_def, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  exact this

/-- Storing `old ⊕ b` over the state's byte `p` is the model's `xorByte`. -/
theorem lanesOf_writeU8 (s : SvmState) (p : Nat) (hp : p < 200) (b : UInt8) :
    lanesOf (s.writeU8 (SP + p.toUInt64) (s.mem (SP + p.toUInt64) ^^^ b)) =
      xorByte (lanesOf s) p b := by
  apply lanes_ext (lanesOf_size' _) (by rw [xorByte_size, lanesOf_size'])
  intro j hj
  rw [lanesOf_get _ _ hj]
  unfold xorByte
  by_cases hjp : j = p / 8
  · subst hjp
    rw [getElem!_set!_same _ _ _ (by rw [lanesOf_size']; omega), lanesOf_get _ _ hj]
    apply word_ext
    intro k hk
    rw [byteOf_view _ _ _ (by omega) hk, byteOf_xor, byteOf_view _ _ _ (by omega) hk,
      byteOf_shl _ _ _ (by omega) hk, mem_writeU8_SP _ _ _ (by omega) (by omega)]
    by_cases hk' : k = p % 8
    · rw [ite_pos' (by omega), ite_pos' hk', show 8 * (p / 8) + k = p by omega]
    · rw [ite_neg' (by omega), ite_neg' hk']
      apply UInt8.toBitVec_inj.mp; simp
  · rw [getElem!_set!_ne _ _ _ _ hjp, lanesOf_get _ _ hj]
    apply word_ext
    intro k hk
    rw [byteOf_view _ _ _ (by omega) hk, byteOf_view _ _ _ (by omega) hk,
      mem_writeU8_SP _ _ _ (by omega) (by omega), ite_neg' (by omega)]

/-- A byte store into the state leaves the block position. -/
theorem view50_writeU8 (s : SvmState) (p : Nat) (hp : p < 200) (v : UInt8) :
    view (s.writeU8 (SP + p.toUInt64) v) 50 = view s 50 := by
  apply word_ext
  intro k hk
  rw [byteOf_view _ _ _ (by omega) hk, byteOf_view _ _ _ (by omega) hk,
    mem_writeU8_SP _ _ _ (by omega) (by omega), ite_neg' (by omega)]

theorem SpongeFrame.writeU8 {s s' : SvmState} (p : Nat) (v : UInt8) (hp : p < 512)
    (hf : SpongeFrame s s') : SpongeFrame s (s'.writeU8 (SP + p.toUInt64) v) := by
  intro a ha
  rw [mem_writeU8_ne _ _ _ _ (by
    intro e; subst e; rw [SP_add_toNat p (by omega)] at ha; unfold SPONGE_REGION at ha; omega)]
  exact hf a ha

/-- XOR the eight bytes of `u` into the state's bytes `p … p + 7`. -/
def xorWord (A : Array UInt64) (p : Nat) (u : UInt64) : Array UInt64 :=
  (List.range 8).foldl (fun A k => xorByte A (p + k) (byteOf u k)) A

theorem xorWord_size (A : Array UInt64) (p : Nat) (u : UInt64) : (xorWord A p u).size = A.size := by
  unfold xorWord
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp [List.foldl, xorByte_size]

/-- Byte `k` of a lane after XOR-ing a byte into byte `p` of the state. -/
theorem byteOf_xorByte (A : Array UInt64) (p q k : Nat) (b : UInt8) (hA : A.size = 25)
    (hq : q < 25) (hk : k < 8) :
    byteOf (xorByte A p b)[q]! k =
      if q = p / 8 ∧ k = p % 8 then byteOf A[q]! k ^^^ b else byteOf A[q]! k := by
  unfold xorByte
  by_cases hqp : q = p / 8
  · subst hqp
    rw [getElem!_set!_same _ _ _ (by omega), byteOf_xor, byteOf_shl _ _ _ (by omega) hk]
    by_cases hk' : k = p % 8
    · rw [ite_pos' hk', ite_pos' ⟨rfl, hk'⟩]
    · rw [ite_neg' hk', ite_neg' (fun h => hk' h.2)]
      apply UInt8.toBitVec_inj.mp; simp
  · rw [getElem!_set!_ne _ _ _ _ hqp, ite_neg' (fun h => hqp h.1)]

/-- Storing `lane ⊕ u` over word `p / 8` (with `p` word-aligned) XORs `u`'s bytes in. -/
theorem lanesOf_writeU64_xor (s : SvmState) (p : Nat) (hp : p + 8 ≤ 200) (ha : p % 8 = 0)
    (u : UInt64) :
    lanesOf (s.writeU64 (SP + p.toUInt64) (view s (p / 8) ^^^ u)) = xorWord (lanesOf s) p u := by
  have hv := view_writeU64 s p.toUInt64 (view s (p / 8) ^^^ u)
    (by simp [Nat.toUInt64]; omega)
  have hpn : p.toUInt64.toNat = p := by simp [Nat.toUInt64]; omega
  rw [hpn] at hv
  apply lanes_ext (lanesOf_size' _) (by rw [xorWord_size, lanesOf_size'])
  intro j hj
  rw [lanesOf_get _ _ hj, hv]
  apply word_ext
  intro k hk
  -- the right side, one `xorByte` at a time
  have step : ∀ (n : Nat) (A : Array UInt64), A.size = 25 → n ≤ 8 →
      byteOf ((List.range n).foldl (fun A k => xorByte A (p + k) (byteOf u k)) A)[j]! k =
        if j = p / 8 ∧ k < n then byteOf A[j]! k ^^^ byteOf u k else byteOf A[j]! k := by
    intro n
    induction n with
    | zero => intro A _ _; simp
    | succ n ih =>
      intro A hA hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        byteOf_xorByte _ _ _ _ _ (by
          have : ∀ (m : Nat) (B : Array UInt64), B.size = 25 →
              ((List.range m).foldl (fun A k => xorByte A (p + k) (byteOf u k)) B).size = 25 := by
            intro m; induction m with
            | zero => intro B hB; simpa using hB
            | succ m ihm =>
              intro B hB
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                xorByte_size, ihm B hB]
          exact this n A hA) hj hk, ih A hA (by omega)]
      by_cases h1 : j = p / 8 ∧ k < n
      · rw [ite_pos' h1, ite_neg' (by omega), ite_pos' ⟨h1.1, by omega⟩]
      · rw [ite_neg' h1]
        by_cases h2 : j = p / 8 ∧ k = n
        · rw [ite_pos' (by omega), ite_pos' ⟨h2.1, by omega⟩, h2.2]
        · rw [ite_neg' (by omega), ite_neg' (by omega)]
  unfold xorWord
  rw [step 8 _ (lanesOf_size' s) (by omega), lanesOf_get _ _ hj]
  by_cases hjp : j = p / 8
  · subst hjp; rw [upd_same, byteOf_xor, ite_pos' ⟨rfl, hk⟩]
  · rw [upd_ne _ _ _ _ hjp, ite_neg' (fun h => hjp h.1)]

end MlDsaProof
