import MlDsaProof.Ntt

/-!
# Decoding `t1` and `z`

`decodeT1` unpacks a public-key polynomial (Algorithm 18, 10-bit coefficients) and scales it by
`2^d`; `decodeZ` unpacks a response polynomial (Algorithm 19, 18-bit fields `v`, `z = γ1 − v`),
checks `‖z‖∞ < γ1 − β` (Algorithm 8, line 13) and stores `z mod q`.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

/-- The little-endian number of a byte list. -/
def leNum : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNum bs

/-- Dropping `k` bytes divides by `256^k`. -/
theorem leNum_drop (bs : List UInt8) (k : Nat) : leNum (bs.drop k) = leNum bs / 256 ^ k := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp [leNum]
    | cons b bs =>
      rw [List.drop_succ_cons, ih, leNum, Nat.pow_succ, Nat.mul_comm _ 256,
        ← Nat.div_div_eq_div_mul]
      congr 1; have := b.toNat_lt; omega

/-- Dropping `k` of the bytes read at `a` reads from `a + k`. -/
theorem drop_readBytes (s : SvmState) (a : UInt64) (n k : Nat) :
    (s.readBytes a n).drop k = s.readBytes (a + k.toUInt64) (n - k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [SvmState.readBytes]
    | succ n =>
      rw [SvmState.readBytes, List.drop_succ_cons, ih, Nat.add_sub_add_right, UInt64.add_assoc]
      congr 2
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega

/-- `readBytes` sees only its `n` bytes. -/
theorem readBytes_congr {s s' : SvmState} {a : UInt64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s.mem x = s'.mem x) :
    s.readBytes a n = s'.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [SvmState.readBytes, SvmState.readU8]
    rw [h a (Nat.le_refl _) (by omega)]
    congr 1
    by_cases hm : m = 0
    · subst hm; rfl
    have ha : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    exact ih (by omega) fun x h1 h2 => h x (by omega) (by omega)

/-- High bits beyond the field do not matter. -/
theorem div_mod_high (x R r c B : Nat) (h : r + c ≤ B) :
    (x + 2 ^ B * R) / 2 ^ r % 2 ^ c = x / 2 ^ r % 2 ^ c := by
  have e : 2 ^ B * R = 2 ^ r * (2 ^ c * (2 ^ (B - r - c) * R)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]

/-- The program's two-byte field extraction as a number. -/
theorem two_bytes_value (b0 b1 : UInt8) (r : UInt64) (hr : r.toNat < 8) :
    (((b0.toUInt64 ||| b1.toUInt64 <<< 8) >>> r) &&& 1023).toNat =
      (b0.toNat + 2 ^ 8 * b1.toNat) / 2 ^ r.toNat % 2 ^ 10 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.mod_eq_of_lt (by omega : r.toNat < 64),
    show (1023 : UInt64).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e1 : b1.toNat <<< 8 % 2 ^ 64 = b1.toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [e1, or_shl_add _ _ _ h0, Nat.mul_comm b1.toNat]

/-- The program's three-byte field extraction as a number. -/
theorem three_bytes_value (b0 b1 b2 : UInt8) (r : UInt64) (hr : r.toNat < 8) :
    (((b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16) >>> r) &&& 262143).toNat =
      (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat) / 2 ^ r.toNat % 2 ^ 18 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.mod_eq_of_lt (by omega : r.toNat < 64),
    show (262143 : UInt64).toNat = 2 ^ 18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have e1 : b1.toNat <<< 8 % 2 ^ 64 = b1.toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have e2 : b2.toNat <<< 16 % 2 ^ 64 = b2.toNat <<< 16 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [e1, e2, or_shl_add _ _ _ h0, or_shl_add _ _ _ (by omega), Nat.mul_comm b1.toNat,
    Nat.mul_comm b2.toNat]

/-- `bitsToInteger` of a cons: least significant bit first. -/
theorem bitsToInteger_cons (b : Bool) (l : List Bool) :
    bitsToInteger (b :: l) = 2 * bitsToInteger l + (if b then 1 else 0) := rfl

/-- `bitsToInteger` of a concatenation. -/
theorem bitsToInteger_append (l1 l2 : List Bool) :
    bitsToInteger (l1 ++ l2) = bitsToInteger l1 + 2 ^ l1.length * bitsToInteger l2 := by
  induction l1 with
  | nil => simp [bitsToInteger]
  | cons b l ih =>
    rw [List.cons_append, bitsToInteger_cons, bitsToInteger_cons, ih, List.length_cons,
      Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ l.length)]; omega

/-- Dropping `a` bits divides by `2^a`. -/
theorem bitsToInteger_drop (l : List Bool) (a : Nat) :
    bitsToInteger (l.drop a) = bitsToInteger l / 2 ^ a := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp [bitsToInteger]
    | cons b l =>
      rw [List.drop_succ_cons, ih, bitsToInteger_cons, Nat.pow_succ, Nat.mul_comm _ 2,
        ← Nat.div_div_eq_div_mul]
      congr 1; split <;> omega

/-- Taking `c` bits reduces modulo `2^c`. -/
theorem bitsToInteger_take (l : List Bool) (c : Nat) :
    bitsToInteger (l.take c) = bitsToInteger l % 2 ^ c := by
  induction c generalizing l with
  | zero => simp [bitsToInteger, Nat.mod_one]
  | succ c ih =>
    cases l with
    | nil => simp [bitsToInteger]
    | cons b l =>
      rw [List.take_succ_cons, bitsToInteger_cons, bitsToInteger_cons, ih, Nat.pow_succ]
      generalize bitsToInteger l = x
      have hm : 0 < 2 ^ c := Nat.pow_pos (by decide)
      generalize 2 ^ c = m at *
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < m ∧ x = m * q + r :=
        ⟨x / m, x % m, Nat.mod_lt x hm, (Nat.div_add_mod x m).symm⟩
      have e : 2 * (m * q + r) + (if b then 1 else 0) =
          (m * 2) * q + (2 * r + (if b then 1 else 0)) := by
        rw [Nat.mul_comm m 2, Nat.mul_assoc]; omega
      rw [e, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt]
      split <;> omega

/-- `BitsToInteger ∘ IntegerToBits` is reduction modulo `2^k`. -/
theorem bitsToInteger_integerToBits (x k : Nat) : bitsToInteger (integerToBits x k) = x % 2 ^ k := by
  induction k with
  | zero => simp [integerToBits, bitsToInteger, Nat.mod_one]
  | succ k ih =>
    unfold integerToBits at *
    rw [List.range_succ, List.map_append, bitsToInteger_append, ih, List.length_map,
      List.length_range, Nat.mod_pow_succ]
    simp only [List.map_cons, List.map_nil, bitsToInteger]
    congr 2
    have := Nat.mod_lt (x / 2 ^ k) (by decide : 2 > 0)
    by_cases h : x / 2 ^ k % 2 = 1 <;> simp [h] <;> omega

/-- The bits of a byte string encode its little-endian number. -/
theorem bitsToInteger_bytesToBits (bs : List UInt8) :
    bitsToInteger (bytesToBits bs).toList = leNum bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bytesToBits, List.flatMap_cons, List.toList_toArray] at *
    rw [bitsToInteger_append, bitsToInteger_integerToBits, ih, leNum]
    simp [integerToBits, Nat.mod_eq_of_lt b.toNat_lt]

/-- A `c`-bit field is the number shifted right and masked. -/
theorem field_eq (z : Array Bool) (c i : Nat) :
    field z c i = bitsToInteger z.toList / 2 ^ (i * c) % 2 ^ c := by
  unfold field
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
    bitsToInteger_take, bitsToInteger_drop]


/-- One iteration of `decodeT1`. -/
theorem decodeT1_step (src out i : UInt64) (h : i < 256) (s : SvmState) :
    decodeT1 src out i s = decodeT1 src out (i + 1) (s.writeU32 (out + 4 * i)
      ((((s.readU8 (src + ((10 * i) >>> 3))).toUInt64 |||
        (s.readU8 (src + (((10 * i) >>> 3) + 1))).toUInt64 <<< 8) >>> (10 * i &&& 7) &&& 1023) *
        TWO_POW_D % Q).toUInt32) := by
  rw [decodeT1, dite_pos' h]; rfl

/-- `decodeT1` stops at 256. -/
theorem decodeT1_done (src out : UInt64) (s : SvmState) : decodeT1 src out 256 s = .ok () s := by
  rw [decodeT1, dite_neg' (UInt64.lt_irrefl _)]; rfl

/-- The 18-bit field `decodeZ` extracts at index `i`. -/
def zWord (s : SvmState) (src i : UInt64) : UInt64 :=
  ((s.readU8 (src + ((18 * i) >>> 3))).toUInt64 |||
    (s.readU8 (src + (((18 * i) >>> 3) + 1))).toUInt64 <<< 8 |||
    (s.readU8 (src + (((18 * i) >>> 3) + 2))).toUInt64 <<< 16) >>> (18 * i &&& 7) &&& 262143

/-- One iteration of `decodeZ`: the norm check, then the store. -/
theorem decodeZ_step (src out i : UInt64) (h : i < 256) (s : SvmState) :
    decodeZ src out i s = if BETA < zWord s src i ∧ zWord s src i < 2 * GAMMA1 - BETA then
      decodeZ src out (i + 1) (s.writeU32 (out + 4 * i) (if zWord s src i ≤ GAMMA1 then
        GAMMA1 - zWord s src i else Q + GAMMA1 - zWord s src i).toUInt32)
      else .err MlDsaError.invalidSignature.err s := by
  rw [decodeZ, dite_pos' h]
  show (SolanaM.require (decide (BETA < zWord s src i) && decide (zWord s src i < 2 * GAMMA1 - BETA))
      MlDsaError.invalidSignature.err >>= fun _ =>
      storeU32 out (4 * i) (if zWord s src i ≤ GAMMA1 then GAMMA1 - zWord s src i
        else Q + GAMMA1 - zWord s src i).toUInt32 >>= fun _ =>
      decodeZ src out (i + 1)) s = _
  by_cases hc : BETA < zWord s src i ∧ zWord s src i < 2 * GAMMA1 - BETA
  · rw [ite_pos' hc, bind_ok (s' := s) (a := ()), bind_storeU32]
    rw [SolanaM.require, ite_pos' (by simp [hc])]; rfl
  · rw [ite_neg' hc, bind_err (s' := s)]
    rw [SolanaM.require, ite_neg' (by simpa using hc)]; rfl

/-- `decodeZ` stops at 256. -/
theorem decodeZ_done (src out : UInt64) (s : SvmState) : decodeZ src out 256 s = .ok () s := by
  rw [decodeZ, dite_neg' (UInt64.lt_irrefl _)]; rfl

/-- Field `i` of a byte string's bits, from byte `ic/8` on, shifted by `ic mod 8`. -/
theorem field_bytes (bs : List UInt8) (c i : Nat) :
    field (bytesToBits bs) c i = leNum (bs.drop (i * c / 8)) / 2 ^ (i * c % 8) % 2 ^ c := by
  rw [field_eq, bitsToInteger_bytesToBits, leNum_drop, Nat.div_div_eq_div_mul,
    show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]
  congr 3; omega

/-- A 10-bit field lies in the two bytes from byte `10i/8`. -/
theorem field_t1 (t : SvmState) (src : UInt64) (i : Nat) (hi : i < 256) :
    field (bytesToBits (t.readBytes src 320)) 10 i =
      ((t.readU8 (src + (i * 10 / 8).toUInt64)).toNat +
        2 ^ 8 * (t.readU8 (src + (i * 10 / 8).toUInt64 + 1)).toNat) / 2 ^ (i * 10 % 8) % 2 ^ 10 := by
  rw [field_bytes, drop_readBytes, show 320 - i * 10 / 8 = (318 - i * 10 / 8) + 1 + 1 by omega]
  simp only [SvmState.readBytes, leNum]
  generalize (t.readU8 (src + (i * 10 / 8).toUInt64)).toNat = b0
  generalize (t.readU8 (src + (i * 10 / 8).toUInt64 + 1)).toNat = b1
  generalize leNum _ = R
  rw [show b0 + 256 * (b1 + 256 * R) = (b0 + 2 ^ 8 * b1) + 2 ^ 16 * R by omega,
    div_mod_high _ _ _ _ _ (by omega)]

/-- `decodeT1`'s byte offset. -/
theorem shr3_10 (j : Nat) (hj : j < 256) : (10 * j.toUInt64) >>> 3 = (j * 10 / 8).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow, Nat.toUInt64,
    Nat.mod_eq_of_lt (show 10 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j * 10 / 8 < 2 ^ 64 by omega)]
  omega

/-- `decodeT1`'s bit offset. -/
theorem and7_10 (j : Nat) : (10 * j.toUInt64 &&& 7).toNat = j * 10 % 8 := by
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [UInt64.toNat_mul, Nat.toUInt64]
  omega

/-- `decodeZ`'s byte offset. -/
theorem shr3_18 (j : Nat) (hj : j < 256) : (18 * j.toUInt64) >>> 3 = (j * 18 / 8).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow, Nat.toUInt64,
    Nat.mod_eq_of_lt (show 18 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j * 18 / 8 < 2 ^ 64 by omega)]
  omega

/-- `decodeZ`'s bit offset. -/
theorem and7_18 (j : Nat) : (18 * j.toUInt64 &&& 7).toNat = j * 18 % 8 := by
  rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [UInt64.toNat_mul, Nat.toUInt64]
  omega

/-- `decodeT1`'s `v` is the specification's field. -/
theorem t1_value (t : SvmState) (src : UInt64) (j : Nat) (hj : j < 256) :
    (((t.readU8 (src + ((10 * j.toUInt64) >>> 3))).toUInt64 |||
        (t.readU8 (src + (((10 * j.toUInt64) >>> 3) + 1))).toUInt64 <<< 8) >>>
        (10 * j.toUInt64 &&& 7) &&& 1023).toNat =
      field (bytesToBits (t.readBytes src 320)) 10 j := by
  rw [two_bytes_value _ _ _ (by rw [and7_10]; omega), and7_10, shr3_10 j hj, field_t1 t src j hj,
    UInt64.add_assoc]

/-- `decodeT1`'s stored value: `v · 2^d mod q`. -/
theorem t1_store (v : UInt64) (hv : v.toNat < 2 ^ 10) :
    ((v * TWO_POW_D % Q).toUInt32).toNat = v.toNat * 2 ^ d % q := by
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_mul, TWO_POW_D.toNat_eq,
    Q.toNat_eq]
  rw [show (2 : Nat) ^ d = 8192 from rfl, show q = 8380417 from rfl,
    Nat.mod_eq_of_lt (show v.toNat * 8192 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (b := 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-- A small number survives the round trip through `UInt64`. -/
theorem toNat_toUInt64_small (j : Nat) (hj : j < 2 ^ 64) : j.toUInt64.toNat = j := by
  simp [Nat.toUInt64]; omega

/-- Memory outside the output polynomial still holds the source bytes. -/
theorem readBytes_of_outside {s0 s : SvmState} {src out : UInt64} {N : Nat}
    (hsrc : src.toNat + N ≤ 2 ^ 64)
    (hd : src.toNat + N ≤ out.toNat ∨ out.toNat + 1024 ≤ src.toNat)
    (h : Outside out 1024 s0 s) : s.readBytes src N = s0.readBytes src N :=
  readBytes_congr hsrc fun x h1 h2 => h x (by omega)

/-- A coefficient store keeps memory outside the polynomial. -/
theorem outside_writeU32 {s0 s : SvmState} {out : UInt64} (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (h : Outside out 1024 s0 s) (j : Nat) (hj : j < 256) (v : UInt32) :
    Outside out 1024 s0 (s.writeU32 (out + (4 * j).toUInt64) v) := by
  intro x hx
  have ha : (out + (4 * j).toUInt64).toNat = out.toNat + 4 * j := by
    rw [UInt64.toNat_add, toNat_toUInt64_small _ (by omega)]; omega
  rw [mem_writeU32_outside _ _ _ _ (by omega) (by omega), h x hx]

/-- The coefficients below `j + 1` after storing coefficient `j`. -/
theorem coeff_store {s : SvmState} {out : UInt64} (hout : out.toNat + 1024 ≤ 2 ^ 64) {P : Poly}
    (j : Nat) (hj : j < 256) (v : UInt32) (hv : v.toNat = P[j]!)
    (h : ∀ l, l < j → coeff s out l = P[l]!) :
    ∀ l, l < j + 1 → coeff (s.writeU32 (out + (4 * j).toUInt64) v) out l = P[l]! := by
  intro l hl
  rw [coeff_writeU32 _ _ hout _ _ hj (by omega)]
  by_cases e : l = j
  · rw [ite_pos' e, hv, e]
  · rw [ite_neg' e, h l (by omega)]

/-- The loop index and its next value as numbers. -/
theorem loop_index (j : Nat) (hj : j < 256) :
    j.toUInt64 < 256 ∧ 4 * j.toUInt64 = (4 * j).toUInt64 ∧ j.toUInt64 + 1 = (j + 1).toUInt64 := by
  have e := toNat_toUInt64_small j (by omega)
  refine ⟨?_, ?_, by simp⟩
  · rw [UInt64.lt_iff_toNat_lt, e]; exact hj
  · rw [four_mul_eq _ (by omega), e]

/-- `decodeT1` from index `j`, with coefficients below `j` already stored. -/
theorem decodeT1_loop (src out : UInt64) (hsrc : src.toNat + 320 ≤ 2 ^ 64)
    (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : src.toNat + 320 ≤ out.toNat ∨ out.toNat + 1024 ≤ src.toNat) (s0 : SvmState) (P : Poly)
    (hP : ∀ j, j < 256 → P[j]! = field (bytesToBits (s0.readBytes src 320)) 10 j * 2 ^ d % q) :
    ∀ m j, j + m = 256 → ∀ s, Outside out 1024 s0 s → (∀ l, l < j → coeff s out l = P[l]!) →
      ∃ s', decodeT1 src out j.toUInt64 s = .ok () s' ∧ PolyIs s' out P ∧
        Outside out 1024 s0 s' := by
  intro m
  induction m with
  | zero =>
    intro j hj s hs hc
    obtain rfl : j = 256 := by omega
    exact ⟨s, decodeT1_done src out s, hc, hs⟩
  | succ m ih =>
    intro j hj s hs hc
    obtain ⟨hlt, h4, h1⟩ := loop_index j (by omega)
    rw [decodeT1_step _ _ _ hlt, h4, h1]
    have hv := t1_value s src j (by omega)
    rw [readBytes_of_outside hsrc hd hs] at hv
    have hlt' : (field (bytesToBits (s0.readBytes src 320)) 10 j) < 2 ^ 10 := by
      rw [field_eq]; exact Nat.mod_lt _ (by decide)
    refine ih (j + 1) (by omega) _ (outside_writeU32 hout hs j (by omega) _)
      (coeff_store hout j (by omega) _ ?_ hc)
    rw [t1_store _ (by omega), hv, hP j (by omega)]

theorem decodeT1_spec (src out : UInt64) (hsrc : src.toNat + 320 ≤ 2 ^ 64)
    (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : src.toNat + 320 ≤ out.toNat ∨ out.toNat + 1024 ≤ src.toNat) (s : SvmState) :
    ∃ s', decodeT1 src out 0 s = .ok () s' ∧
      PolyIs s' out ((simpleBitUnpack (s.readBytes src 320) (2 ^ t1Bits - 1)).map
        fun c => c * 2 ^ d % q) ∧
      Outside out 1024 s s' := by
  refine decodeT1_loop src out hsrc hout hd s _ ?_ 256 0 rfl s (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  intro j hj
  rw [simpleBitUnpack, Array.map_map, getElem!_map_range _ _ _ hj,
    show bitlen (2 ^ t1Bits - 1) = 10 by decide]
  rfl

/-- `decodeZ`'s norm check on `v` as numbers. -/
theorem z_cond (v : UInt64) : (BETA < v ∧ v < 2 * GAMMA1 - BETA) ↔ 78 < v.toNat ∧ v.toNat < 262066 := by
  rw [show (2 * GAMMA1 - BETA : UInt64) = 262066 from rfl, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]
  rfl
/-- `decodeZ`'s stored value: `(γ1 − v) mod q`. -/
theorem z_store (v : UInt64) (h1 : 78 < v.toNat) (h2 : v.toNat < 262066) :
    ((if v ≤ GAMMA1 then GAMMA1 - v else Q + GAMMA1 - v).toUInt32).toNat =
      Int.toNat ((((131072 : Nat) : Int) - v.toNat) % (q : Int)) := by
  have hg : GAMMA1.toNat = 131072 := rfl
  have hq : Q.toNat = 8380417 := rfl
  rw [UInt64.toNat_toUInt32, show q = 8380417 from rfl]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le, hg] at h
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hg]; omega), hg]
    omega
  · have ha : (Q + GAMMA1).toNat = 8380417 + 131072 := by rw [UInt64.toNat_add, hg, hq]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha]; omega), ha]
    omega

/-- An 18-bit field lies in the three bytes from byte `18i/8`. -/
theorem field_z (t : SvmState) (src : UInt64) (i : Nat) (hi : i < 256) :
    field (bytesToBits (t.readBytes src 576)) 18 i =
      ((t.readU8 (src + (i * 18 / 8).toUInt64)).toNat +
        2 ^ 8 * (t.readU8 (src + (i * 18 / 8).toUInt64 + 1)).toNat +
        2 ^ 16 * (t.readU8 (src + (i * 18 / 8).toUInt64 + 1 + 1)).toNat) /
        2 ^ (i * 18 % 8) % 2 ^ 18 := by
  rw [field_bytes, drop_readBytes, show 576 - i * 18 / 8 = (573 - i * 18 / 8) + 1 + 1 + 1 by omega]
  simp only [SvmState.readBytes, leNum]
  generalize (t.readU8 (src + (i * 18 / 8).toUInt64)).toNat = b0
  generalize (t.readU8 (src + (i * 18 / 8).toUInt64 + 1)).toNat = b1
  generalize (t.readU8 (src + (i * 18 / 8).toUInt64 + 1 + 1)).toNat = b2
  generalize leNum _ = R
  rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * R)) = (b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2) + 2 ^ 24 * R
    by omega, div_mod_high _ _ _ _ _ (by omega)]

/-- `decodeZ`'s `v` is the specification's field. -/
theorem z_value (t : SvmState) (src : UInt64) (j : Nat) (hj : j < 256) :
    (zWord t src j.toUInt64).toNat = field (bytesToBits (t.readBytes src 576)) 18 j := by
  rw [zWord, three_bytes_value _ _ _ _ (by rw [and7_18]; omega), and7_18, shr3_18 j hj,
    field_z t src j hj, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]
  rfl

/-- Field `j` of the 576 source bytes: `decodeZ`'s `v`. -/
def zField (s : SvmState) (src : UInt64) (j : Nat) : Nat :=
  field (bytesToBits (s.readBytes src 576)) 18 j

/-- `v` passes the norm check. -/
def ZGood (v : Nat) : Prop := 78 < v ∧ v < 262066

/-- `decodeZ` from index `j`: success if every remaining field passes, failure otherwise. -/
theorem decodeZ_loop (src out : UInt64) (hsrc : src.toNat + 576 ≤ 2 ^ 64)
    (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : src.toNat + 576 ≤ out.toNat ∨ out.toNat + 1024 ≤ src.toNat) (s0 : SvmState) (P : Poly)
    (hP : ∀ j, j < 256 → P[j]! = Int.toNat ((((131072 : Nat) : Int) - zField s0 src j) % (q : Int))) :
    ∀ m j, j + m = 256 → ∀ s, Outside out 1024 s0 s → (∀ l, l < j → coeff s out l = P[l]!) →
      ((∀ l, j ≤ l → l < 256 → ZGood (zField s0 src l)) →
        ∃ s', decodeZ src out j.toUInt64 s = .ok () s' ∧ PolyIs s' out P ∧
          Outside out 1024 s0 s') ∧
      ((∃ l, j ≤ l ∧ l < 256 ∧ ¬ ZGood (zField s0 src l)) →
        ∃ s', decodeZ src out j.toUInt64 s = .err MlDsaError.invalidSignature.err s') := by
  intro m
  induction m with
  | zero =>
    intro j hj s hs hc
    obtain rfl : j = 256 := by omega
    exact ⟨fun _ => ⟨s, decodeZ_done src out s, hc, hs⟩, fun ⟨l, h1, h2, _⟩ => absurd h2 (by omega)⟩
  | succ m ih =>
    intro j hj s hs hc
    obtain ⟨hlt, h4, h1⟩ := loop_index j (by omega)
    have hv := z_value s src j (by omega)
    rw [readBytes_of_outside hsrc hd hs] at hv
    change _ = zField s0 src j at hv
    rw [decodeZ_step _ _ _ hlt, h4, h1]
    have hgood : (BETA < zWord s src j.toUInt64 ∧ zWord s src j.toUInt64 < 2 * GAMMA1 - BETA) ↔
        ZGood (zField s0 src j) := by rw [z_cond, hv]; rfl
    by_cases hg : ZGood (zField s0 src j)
    · rw [ite_pos' (hgood.mpr hg)]
      have hz := z_store (zWord s src j.toUInt64) (hv ▸ hg.1) (hv ▸ hg.2)
      obtain ⟨ihok, iherr⟩ := ih (j + 1) (by omega) _ (outside_writeU32 hout hs j (by omega) _)
        (coeff_store hout j (by omega) _ (by rw [hz, hv, hP j (by omega)]) hc)
      refine ⟨fun hall => ihok fun l h1 h2 => hall l (by omega) h2, fun ⟨l, h1, h2, h3⟩ => ?_⟩
      have : l ≠ j := fun e => h3 (e ▸ hg)
      exact iherr ⟨l, by omega, h2, h3⟩
    · rw [ite_neg' (mt hgood.mp hg)]
      exact ⟨fun hall => absurd (hall j (Nat.le_refl _) (by omega)) hg, fun _ => ⟨s, rfl⟩⟩

/-- The response polynomial the 576 bytes at `src` encode. -/
def zOf (s : SvmState) (src : UInt64) : Array Int :=
  bitUnpack (s.readBytes src 576) (ML_DSA_44.gamma1 - 1) ML_DSA_44.gamma1

/-- `zOf` has 256 coefficients. -/
theorem zOf_size (s : SvmState) (src : UInt64) : (zOf s src).size = 256 := by
  simp [zOf, bitUnpack]

/-- Coefficient `j` of `zOf` is `γ1 − v`. -/
theorem zOf_getElem (s : SvmState) (src : UInt64) (j : Nat) (hj : j < 256) :
    (zOf s src)[j]! = ((131072 : Nat) : Int) - zField s src j := by
  rw [zOf, bitUnpack, getElem!_map_range _ _ _ hj,
    show bitlen (ML_DSA_44.gamma1 - 1 + ML_DSA_44.gamma1) = 18 by decide]
  rfl

/-- The specification's norm check is `ZGood` on every field. -/
theorem zOf_all (s : SvmState) (src : UInt64) :
    (zOf s src).all (fun c => c.natAbs < ML_DSA_44.gamma1 - ML_DSA_44.beta) = true ↔
      ∀ l, l < 256 → ZGood (zField s src l) := by
  have hsz : ∀ l, l < 256 → l < (zOf s src).size := fun l hl => by rw [zOf_size]; exact hl
  have e : ∀ l (hl : l < 256), (zOf s src)[l]'(hsz l hl) =
      ((131072 : Nat) : Int) - zField s src l := fun l hl => by
    rw [← getElem!_pos, zOf_getElem s src l hl]
  have hb : ML_DSA_44.gamma1 - ML_DSA_44.beta = 130994 := by decide
  constructor
  · intro h l hl
    have := Array.all_eq_true.mp h l (hsz l hl)
    rw [e l hl, hb, decide_eq_true_eq] at this
    unfold ZGood; omega
  · intro h
    refine Array.all_eq_true.mpr fun l hl => ?_
    have hl' : l < 256 := by rw [zOf_size] at hl; exact hl
    have := h l hl'; unfold ZGood at this
    rw [e l hl', hb, decide_eq_true_eq]; omega

theorem decodeZ_spec (src out : UInt64) (hsrc : src.toNat + 576 ≤ 2 ^ 64)
    (hout : out.toNat + 1024 ≤ 2 ^ 64)
    (hd : src.toNat + 576 ≤ out.toNat ∨ out.toNat + 1024 ≤ src.toNat) (s : SvmState) :
    if (zOf s src).all (fun c => c.natAbs < ML_DSA_44.gamma1 - ML_DSA_44.beta) then
      ∃ s', decodeZ src out 0 s = .ok () s' ∧
        PolyIs s' out ((zOf s src).map fun c => (c % (q : Int)).toNat) ∧ Outside out 1024 s s'
    else ∃ s', decodeZ src out 0 s = .err MlDsaError.invalidSignature.err s' := by
  have hP : ∀ j, j < 256 → ((zOf s src).map fun c => (c % (q : Int)).toNat)[j]! =
      Int.toNat ((((131072 : Nat) : Int) - zField s src j) % (q : Int)) := fun j hj => by
    have hj' : j < (zOf s src).size := by rw [zOf_size]; exact hj
    rw [getElem!_pos _ _ (by simpa using hj'), Array.getElem_map, ← getElem!_pos (zOf s src) j hj',
      zOf_getElem s src j hj]
  obtain ⟨hok, herr⟩ := decodeZ_loop src out hsrc hout hd s _ hP 256 0 rfl s (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  split <;> rename_i h
  · exact hok fun l _ hl => (zOf_all s src).mp h l hl
  · refine herr ?_
    have : ¬ ∀ l, l < 256 → ZGood (zField s src l) := fun hall => h ((zOf_all s src).mpr hall)
    exact Classical.byContradiction fun hn =>
      this fun l hl => Classical.byContradiction fun hg => hn ⟨l, Nat.zero_le _, hl, hg⟩

end MlDsaProof
