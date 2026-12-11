import MlDsa.Shake

/-!
# The sponge one byte at a time

The program absorbs and squeezes one byte at a time (FIPS 204's incremental `Absorb`/`Squeeze`,
Section 3.7); FIPS 202's `SPONGE` pads the whole message and works a block at a time. This file
states the byte-at-a-time sponge as pure functions on `(lanes, position)` and proves it computes
`Shake.shake`.

Byte `p` of the state is byte `p mod 8` (little-endian) of lane `p / 8`.
-/

namespace MlDsaProof

open MlDsa Shake

/-- A sponge between bytes: the 25 lanes and the position in the current block. -/
structure Stream where
  lanes : Array UInt64
  pos : Nat

/-- Byte `p` of the state. -/
def stateByte (A : Array UInt64) (p : Nat) : UInt8 := (A[p / 8]! >>> (8 * (p % 8)).toUInt64).toUInt8

/-- XOR byte `b` into byte `p` of the state. -/
def xorByte (A : Array UInt64) (p : Nat) (b : UInt8) : Array UInt64 :=
  A.set! (p / 8) (A[p / 8]! ^^^ (b.toUInt64 <<< (8 * (p % 8)).toUInt64))

/-- Absorb one byte; permute when the block is full. -/
def absorbByteS (rate : Nat) (st : Stream) (b : UInt8) : Stream :=
  let A := xorByte st.lanes st.pos b
  if st.pos + 1 = rate then ⟨keccakF A, 0⟩ else ⟨A, st.pos + 1⟩

def absorbS (rate : Nat) (st : Stream) (bs : Bytes) : Stream := bs.foldl (absorbByteS rate) st

/-- End the input: `0x1F` at the position, `0x80` in the block's last byte, permute. -/
def finishS (rate : Nat) (st : Stream) : Stream :=
  ⟨keccakF (xorByte (xorByte st.lanes st.pos 0x1F) (rate - 1) 0x80), 0⟩

/-- Squeeze one byte; permute first when the block is used up. -/
def squeezeByteS (rate : Nat) (st : Stream) : UInt8 × Stream :=
  if st.pos = rate then
    let A := keccakF st.lanes
    (stateByte A 0, ⟨A, 1⟩)
  else (stateByte st.lanes st.pos, ⟨st.lanes, st.pos + 1⟩)

/-- Squeeze `n` bytes. -/
def squeezeS (rate : Nat) : (n : Nat) → Stream → Bytes × Stream
  | 0, st => ([], st)
  | n + 1, st =>
    let (b, st) := squeezeByteS rate st
    let (bs, st) := squeezeS rate n st
    (b :: bs, st)

/-- An empty sponge. -/
def initS : Stream := ⟨zeroState, 0⟩

/-- The rates FIPS 204 uses: SHAKE256's and SHAKE128's. -/
def RateOk (rate : Nat) : Prop := rate = 136 ∨ rate = 168

/-! ## Arrays -/

/-- Setting an entry twice keeps only the second value. -/
theorem set!_set! {α} (A : Array α) (i : Nat) (v w : α) : (A.set! i v).set! i w = A.set! i w := by
  simp only [Array.set!, Array.setIfInBounds]
  split <;> simp_all

/-- Writing back an entry's own value leaves the array unchanged. -/
theorem set!_getElem!_self {α} [Inhabited α] (A : Array α) (i : Nat) : A.set! i A[i]! = A := by
  simp only [Array.set!, Array.setIfInBounds]
  split
  · simp_all
  · rfl

/-- Reading an entry just written in bounds gives the written value. -/
theorem getElem!_set!_self {α} [Inhabited α] (A : Array α) (i : Nat) (v : α) (h : i < A.size) :
    (A.set! i v)[i]! = v := by
  simp [Array.set!, h]

/-- Writing out of bounds leaves the array unchanged. -/
theorem set!_of_size_le {α} (A : Array α) (i : Nat) (v : α) (h : A.size ≤ i) : A.set! i v = A := by
  simp only [Array.set!, Array.setIfInBounds]
  split
  · omega
  · rfl

/-! ## Lanes as bytes -/

/-- Bit `j` of byte `b` shifted to byte `i < 8` of a lane is bit `j - 8i` of `b` when `j` is in
byte `i`, and is clear otherwise. -/
theorem getLsbD_shiftedByte (b : UInt8) (i j : Nat) (hi : i < 8) :
    (b.toUInt64 <<< (8 * i).toUInt64).toBitVec.getLsbD j =
      (decide (8 * i ≤ j) && decide (j < 8 * i + 8) && b.toBitVec.getLsbD (j - 8 * i)) := by
  have h64 : 8 * i % 64 = 8 * i := by omega
  simp only [UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  simp [BitVec.shiftLeft_eq', h64]
  by_cases h1 : j < 8 * i
  · simp [h1]; omega
  · by_cases h2 : j < 8 * i + 8
    · simp [h1, h2, show j < 64 by omega, show j - 8 * i < 64 by omega, show 8 * i ≤ j by omega]
    · simp [h1, h2]
      intros
      exact BitVec.getLsbD_of_ge b.toBitVec (j - 8 * i) (by omega)

/-- The lane holding bytes `f 0, …, f (k - 1)` at byte positions `0, …, k - 1`, built with XOR. -/
def xorLane (f : Nat → UInt8) (k : Nat) (w : UInt64) : UInt64 :=
  (List.range k).foldl (fun w i => w ^^^ (f i).toUInt64 <<< (8 * i).toUInt64) w

/-- One more byte XOR-ed into the lane. -/
theorem xorLane_succ (f : Nat → UInt8) (k : Nat) (w : UInt64) :
    xorLane f (k + 1) w = xorLane f k w ^^^ (f k).toUInt64 <<< (8 * k).toUInt64 := by
  simp only [xorLane, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- For `k ≤ 8` bytes, building the lane with OR (as `laneOfBytes` does) gives the XOR-built lane,
and that lane has no bit set at or above `8k`. -/
theorem foldOr_eq_xorLane (f : Nat → UInt8) (k : Nat) (hk : k ≤ 8) :
    (List.range k).foldl (fun w i => w ||| (f i).toUInt64 <<< (8 * i).toUInt64) 0 = xorLane f k 0 ∧
      ∀ j, 8 * k ≤ j → (xorLane f k 0).toBitVec.getLsbD j = false := by
  induction k with
  | zero => simp [xorLane]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [xorLane_succ]
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h1]
    generalize xorLane f k 0 = w at h2
    have hb := getLsbD_shiftedByte (f k) k
    generalize (f k).toUInt64 <<< (8 * k).toUInt64 = c at hb
    constructor
    · apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, BitVec.getLsbD_or, BitVec.getLsbD_xor,
        hb j (by omega)]
      by_cases hj : 8 * k ≤ j
      · simp [h2 j hj]
      · simp [hj]
    · intro j hj
      simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, h2 j (by omega), hb j (by omega)]
      simp; omega

/-- XOR-ing bytes into a lane `w` is XOR-ing `w` with the lane built from zero. -/
theorem xorLane_eq (f : Nat → UInt8) (k : Nat) (w : UInt64) : xorLane f k w = w ^^^ xorLane f k 0 := by
  unfold xorLane
  generalize List.range k = l
  induction l generalizing w with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 ^^^ _)]
    simp [UInt64.xor_assoc]

/-- `laneOfBytes` is the XOR-built lane of the first 8 bytes. -/
theorem laneOfBytes_eq_xorLane (bs : Bytes) : laneOfBytes bs = xorLane (bs.getD · 0) 8 0 :=
  (foldOr_eq_xorLane _ 8 (Nat.le_refl 8)).1

/-! ## Blocks as bytes -/

/-- XOR the bytes `bs` into consecutive bytes of the state, starting at byte `p`. -/
def xorBytes (A : Array UInt64) (p : Nat) : Bytes → Array UInt64
  | [] => A
  | b :: bs => xorBytes (xorByte A p b) (p + 1) bs

/-- XOR-ing two runs of bytes is XOR-ing the first, then the second right after it. -/
theorem xorBytes_append (A : Array UInt64) (p : Nat) (xs ys : Bytes) :
    xorBytes A p (xs ++ ys) = xorBytes (xorBytes A p xs) (p + xs.length) ys := by
  induction xs generalizing A p with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append, xorBytes, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- XOR-ing the first `j ≤ 8` bytes of `bs` into lane `k`, byte by byte, XORs their lane into
lane `k`. -/
theorem xorBytes_take_lane (A : Array UInt64) (k : Nat) (bs : Bytes) (j : Nat) (hj : j ≤ 8)
    (hbs : j ≤ bs.length) :
    xorBytes A (8 * k) (bs.take j) = A.set! k (xorLane (bs.getD · 0) j A[k]!) := by
  induction j with
  | zero => simp only [List.take_zero, xorBytes, xorLane, List.range_zero, List.foldl_nil, set!_getElem!_self]
  | succ j ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, xorBytes_append,
      ih (by omega) (by omega), List.length_take, Nat.min_eq_left (by omega), xorLane_succ]
    have hdiv : (8 * k + j) / 8 = k := by omega
    have hmod : (8 * k + j) % 8 = j := by omega
    simp only [xorBytes, xorByte, hdiv, hmod, set!_set!, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show j < bs.length by omega), Option.getD_some]
    by_cases hk : k < A.size
    · rw [getElem!_set!_self _ _ _ hk]
    · simp only [set!_of_size_le _ _ _ (Nat.le_of_not_lt hk)]

/-- Absorbing a block lane by lane is XOR-ing its bytes one by one into bytes `0, …, rate - 1`. -/
theorem absorbBlock_eq_xorBytes (A : Array UInt64) (blk : Bytes) (rate : Nat) (h8 : rate % 8 = 0)
    (hlen : blk.length = rate) : absorbBlock A blk rate = xorBytes A 0 blk := by
  suffices h : ∀ k, k ≤ rate / 8 → (List.range k).foldl
      (fun A i => A.set! i (A[i]! ^^^ laneOfBytes (blk.drop (8 * i)))) A = xorBytes A 0 (blk.take (8 * k)) by
    rw [absorbBlock, h (rate / 8) (Nat.le_refl _), show 8 * (rate / 8) = rate by omega, ← hlen,
      List.take_length]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), Nat.mul_succ, List.take_add,
      xorBytes_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add,
      xorBytes_take_lane _ _ _ 8 (Nat.le_refl 8) (by simp; omega), xorLane_eq]
    simp only [List.foldl_cons, List.foldl_nil, laneOfBytes_eq_xorLane]

/-! ## Absorbing -/

/-- Absorbing bytes that stay inside the current block only XORs them into the state. -/
theorem absorbS_lt (rate : Nat) (A : Array UInt64) (p : Nat) (bs : Bytes)
    (h : p + bs.length < rate) : absorbS rate ⟨A, p⟩ bs = ⟨xorBytes A p bs, p + bs.length⟩ := by
  induction bs generalizing A p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    show absorbS rate (absorbByteS rate ⟨A, p⟩ b) bs = _
    have hp : ¬(p + 1 = rate) := by omega
    simp only [absorbByteS, hp, ↓reduceIte]
    rw [ih _ _ (by omega)]
    simp only [xorBytes, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Absorbing bytes that exactly fill the current block XORs them in and permutes. -/
theorem absorbS_fill (rate : Nat) (A : Array UInt64) (p : Nat) (bs : Bytes)
    (h : p + bs.length = rate) (hne : bs ≠ []) : absorbS rate ⟨A, p⟩ bs = ⟨keccakF (xorBytes A p bs), 0⟩ := by
  induction bs generalizing A p with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.length_cons] at h
    show absorbS rate (absorbByteS rate ⟨A, p⟩ b) bs = _
    cases bs with
    | nil =>
      have hp : p + 1 = rate := by simpa using h
      simp only [absorbByteS, hp, ↓reduceIte]
      rfl
    | cons b' bs' =>
      simp only [List.length_cons] at h
      have hp : ¬(p + 1 = rate) := by omega
      simp only [absorbByteS, hp, ↓reduceIte]
      rw [ih _ _ (by simp; omega) (by simp)]
      rfl

/-- The padding `pad` appends to a message that leaves `n` bytes of its last block. -/
def padding (n : Nat) : Bytes :=
  (List.range n).map fun i => (if i = 0 then (0x1f : UInt8) else 0) ||| (if i = n - 1 then 0x80 else 0)

/-- `pad` appends `padding` for the bytes left in the last block. -/
theorem pad_eq (msg : Bytes) (rate : Nat) : pad msg rate = msg ++ padding (rate - msg.length % rate) := rfl

/-- XOR-ing a zero byte changes nothing. -/
theorem xorByte_zero (A : Array UInt64) (p : Nat) : xorByte A p 0 = A := by
  simp only [xorByte]
  rw [show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.zero_shiftLeft, UInt64.xor_zero,
    set!_getElem!_self]

/-- XOR-ing zero bytes changes nothing. -/
theorem xorBytes_replicate_zero (A : Array UInt64) (p m : Nat) : xorBytes A p (List.replicate m 0) = A := by
  induction m generalizing A p with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, xorBytes, xorByte_zero, ih]

/-- XOR-ing `0x1F` then `0x80` into the same byte is XOR-ing `0x9F`. -/
theorem xorByte_xorByte (A : Array UInt64) (p : Nat) :
    xorByte (xorByte A p 0x1F) p 0x80 = xorByte A p 0x9F := by
  simp only [xorByte]
  rw [set!_set!]
  by_cases h : p / 8 < A.size
  · rw [getElem!_set!_self _ _ _ h, UInt64.xor_assoc, ← UInt64.shiftLeft_xor]
    rfl
  · simp only [set!_of_size_le _ _ _ (Nat.le_of_not_lt h)]

/-- The padding for `n ≥ 2` bytes: `0x1F`, zeros, `0x80`. -/
theorem padding_add_two (m : Nat) : padding (m + 2) = 0x1F :: List.replicate m 0 ++ [0x80] := by
  apply List.ext_getElem
  · simp [padding]
  · intro i h1 _
    simp only [padding, List.length_map, List.length_range] at h1
    rcases i with _ | i
    · simp [padding]
    · by_cases h : i = m
      · simp [padding, h]
      · simp [padding, h, show i < m by omega]

/-- XOR-ing the padding of the `n ≥ 1` bytes left from byte `s` is XOR-ing `0x1F` at byte `s`
and `0x80` at the block's last byte `s + n - 1`. -/
theorem xorBytes_padding (A : Array UInt64) (s n : Nat) (hn : 1 ≤ n) :
    xorBytes A s (padding n) = xorByte (xorByte A s 0x1F) (s + n - 1) 0x80 := by
  match n, hn with
  | 1, _ => rw [Nat.add_sub_cancel, xorByte_xorByte]; rfl
  | m + 2, _ =>
    rw [padding_add_two, List.cons_append, xorBytes, xorBytes_append, xorBytes_replicate_zero,
      List.length_replicate, show s + (m + 2) - 1 = s + 1 + m by omega]
    rfl
/-- Absorbing a message from the start of a block and finishing is FIPS 202's block-wise absorb of
the padded message, one block per `rate` bytes of the message plus the last, padded block. -/
theorem finishS_absorbS (rate : Nat) (hr : 0 < rate) (h8 : rate % 8 = 0) (q : Nat) :
    ∀ (A : Array UInt64) (msg : Bytes), msg.length / rate = q →
      finishS rate (absorbS rate ⟨A, 0⟩ msg) = ⟨absorbBlocks rate (q + 1) A (pad msg rate), 0⟩ := by
  induction q with
  | zero =>
    intro A msg hq
    have hlt : msg.length < rate := by
      rcases Nat.lt_or_ge msg.length rate with h | h
      · exact h
      · have := Nat.div_pos h hr; omega
    have hlen : (pad msg rate).length = rate := by
      simp [pad_eq, padding, Nat.mod_eq_of_lt hlt]; omega
    rw [absorbS_lt _ _ _ _ (by omega), absorbBlocks, absorbBlocks, List.take_of_length_le (by omega),
      absorbBlock_eq_xorBytes _ _ _ h8 hlen, pad_eq, xorBytes_append, Nat.mod_eq_of_lt hlt,
      xorBytes_padding _ _ _ (by omega)]
    simp only [finishS, Nat.zero_add, show msg.length + (rate - msg.length) - 1 = rate - 1 by omega]
  | succ q ih =>
    intro A msg hq
    have hge : rate ≤ msg.length := by
      rcases Nat.lt_or_ge msg.length rate with h | h
      · rw [Nat.div_eq_of_lt h] at hq; omega
      · exact h
    have htake : (msg.take rate).length = rate := by simp; omega
    have hdrop : (msg.drop rate).length = msg.length - rate := by simp
    have hpad : pad msg rate = msg.take rate ++ pad (msg.drop rate) rate := by
      have hmod : (msg.length - rate) % rate = msg.length % rate := by
        conv => rhs; rw [show msg.length = msg.length - rate + rate by omega]
        rw [Nat.add_mod_right]
      rw [pad_eq, pad_eq, hdrop, hmod, ← List.append_assoc, List.take_append_drop]
    have hq' : (msg.drop rate).length / rate = q := by
      rw [hdrop]; rw [Nat.div_eq_sub_div hr hge] at hq; omega
    have hsplit : absorbS rate ⟨A, 0⟩ msg = absorbS rate (absorbS rate ⟨A, 0⟩ (msg.take rate)) (msg.drop rate) := by
      conv => lhs; rw [← List.take_append_drop rate msg]
      simp only [absorbS, List.foldl_append]
    have hne : msg.take rate ≠ [] := by
      intro h; rw [h] at htake; simp at htake; omega
    rw [hsplit, absorbS_fill _ _ _ _ (by omega) hne, ih _ _ hq', hpad]
    conv => rhs; rw [absorbBlocks]
    rw [List.take_left' htake, List.drop_left' htake,
      absorbBlock_eq_xorBytes _ _ _ h8 htake]

/-! ## Squeezing -/

/-- The bytes of the first `k` lanes, little-endian. -/
def laneBytes (A : Array UInt64) (k : Nat) : Bytes := (List.range k).flatMap fun i => bytesOfLane A[i]!

/-- The bytes of `k + 1` lanes are those of `k` lanes followed by those of lane `k`. -/
theorem laneBytes_succ (A : Array UInt64) (k : Nat) :
    laneBytes A (k + 1) = laneBytes A k ++ bytesOfLane A[k]! := by
  simp only [laneBytes, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- The first `k` lanes have `8k` bytes. -/
theorem laneBytes_length (A : Array UInt64) (k : Nat) : (laneBytes A k).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [laneBytes_succ, List.length_append, ih]; simp [bytesOfLane]; omega

/-- Byte `p` of the first `k` lanes is byte `p` of the state. -/
theorem laneBytes_getElem (A : Array UInt64) (k p : Nat) (h : p < (laneBytes A k).length) :
    (laneBytes A k)[p] = stateByte A p := by
  induction k with
  | zero => simp [laneBytes] at h
  | succ k ih =>
    have hk := laneBytes_length A k
    have hp : p < 8 * (k + 1) := by rwa [laneBytes_length] at h
    simp only [laneBytes_succ, List.getElem_append]
    split
    · exact ih _
    · rw [stateByte, show p / 8 = k by omega, show p % 8 = p - 8 * k by omega]
      simp [bytesOfLane, hk]

/-- `squeezeBlocks` with a block left: the bytes of the block's lanes, then the later blocks. -/
theorem squeezeBlocks_succ (rate M : Nat) (A : Array UInt64) :
    squeezeBlocks rate (M + 1) A = laneBytes A (rate / 8) ++ squeezeBlocks rate M (keccakF A) := rfl

/-- `squeezeBlocks` produces `rate` bytes per block. -/
theorem squeezeBlocks_length (rate : Nat) (h8 : rate % 8 = 0) (M : Nat) (A : Array UInt64) :
    (squeezeBlocks rate M A).length = M * rate := by
  induction M generalizing A with
  | zero => simp [squeezeBlocks]
  | succ M ih =>
    rw [squeezeBlocks_succ, List.length_append, laneBytes_length, ih, Nat.add_mul, Nat.one_mul]
    omega

/-- Byte `p < rate` of the block-wise squeeze is byte `p` of the state. -/
theorem squeezeBlocks_getElem (rate : Nat) (h8 : rate % 8 = 0) (M : Nat) (A : Array UInt64) (p : Nat)
    (hp : p < rate) (h : p < (squeezeBlocks rate (M + 1) A).length) :
    (squeezeBlocks rate (M + 1) A)[p] = stateByte A p := by
  have hlen := laneBytes_length A (rate / 8)
  simp only [squeezeBlocks_succ, List.getElem_append, hlen, show p < 8 * (rate / 8) by omega,
    ↓reduceDIte, laneBytes_getElem]

/-- Dropping `p` bytes and taking `n + 1` is byte `p` followed by `n` bytes from `p + 1`. -/
theorem drop_take_succ {α} (l : List α) (p n : Nat) (h : p < l.length) :
    (l.drop p).take (n + 1) = l[p] :: (l.drop (p + 1)).take n := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-- Squeezing `n` bytes from byte `p ≤ rate` of a block reads bytes `p, …, p + n - 1` of the
block-wise squeeze, given enough blocks. -/
theorem squeezeS_eq (rate : Nat) (hr : 0 < rate) (h8 : rate % 8 = 0) (n : Nat) :
    ∀ (A : Array UInt64) (p M : Nat), p ≤ rate → p + n ≤ M * rate →
      (squeezeS rate n ⟨A, p⟩).1 = ((squeezeBlocks rate M A).drop p).take n := by
  induction n with
  | zero => intros; simp [squeezeS]
  | succ n ih =>
    intro A p M hp hM
    have hlen := squeezeBlocks_length rate h8
    rw [drop_take_succ _ _ _ (by rw [hlen]; omega)]
    by_cases hpr : p = rate
    · subst hpr
      rcases M with _ | _ | M
      · simp at hM <;> omega
      · simp at hM <;> omega
      have hM' : 1 + n ≤ (M + 1) * p := by simp only [Nat.succ_mul] at hM ⊢; omega
      simp only [squeezeS, squeezeByteS, ↓reduceIte]
      have hblk : (laneBytes A (p / 8)).length = p := by rw [laneBytes_length]; omega
      simp only [squeezeBlocks_succ (M := M + 1), List.getElem_append, hblk, Nat.lt_irrefl,
        ↓reduceDIte, Nat.sub_self]
      have hdrop : List.drop (p + 1) (laneBytes A (p / 8) ++ squeezeBlocks p (M + 1) (keccakF A)) =
          List.drop 1 (squeezeBlocks p (M + 1) (keccakF A)) := by
        rw [show p + 1 = (laneBytes A (p / 8)).length + 1 by omega, List.drop_append]
        simp
      rw [ih _ 1 (M + 1) (by omega) hM', hdrop]
      simp only [squeezeBlocks_getElem _ h8 _ _ _ hr]
    · rcases M with _ | M
      · simp at hM <;> omega
      have hpr' : p ≠ rate := hpr
      simp only [squeezeS, squeezeByteS, hpr', ↓reduceIte]
      rw [ih _ (p + 1) (M + 1) (by omega) (by omega), squeezeBlocks_getElem _ h8 _ _ _ (by omega)]
/-- The byte-at-a-time sponge computes SHAKE: absorbing a message, finishing, and squeezing `n`
bytes gives the first `n` bytes of `Shake.shake rate msg`. -/
theorem squeeze_absorb (rate : Nat) (h : RateOk rate) (msg : Bytes) (n : Nat) :
    (squeezeS rate n (finishS rate (absorbS rate initS msg))).1 = shake rate msg n := by
  have hr : 0 < rate := by rcases h with rfl | rfl <;> decide
  have h8 : rate % 8 = 0 := by rcases h with rfl | rfl <;> rfl
  have hblocks : (pad msg rate).length / rate = msg.length / rate + 1 := by
    have := Nat.mod_lt msg.length hr
    have := Nat.div_add_mod msg.length rate
    rw [pad_eq, List.length_append, padding, List.length_map, List.length_range,
      show msg.length + (rate - msg.length % rate) = rate * (msg.length / rate + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_div_cancel_left _ hr]
  have hout : 0 + n ≤ (n + rate - 1) / rate * rate := by
    have := Nat.div_add_mod (n + rate - 1) rate
    have := Nat.mod_lt (n + rate - 1) hr
    rw [Nat.mul_comm]; omega
  rw [initS, finishS_absorbS rate hr h8 _ zeroState msg rfl,
    squeezeS_eq rate hr h8 n _ 0 _ (Nat.zero_le _) hout]
  simp only [shake, hblocks, List.drop_zero]

/-- Squeezing in two parts continues the stream: the second part starts where the first ended. -/
theorem squeezeS_add (rate : Nat) (m n : Nat) (st : Stream) :
    (squeezeS rate (m + n) st).1 =
      (squeezeS rate m st).1 ++ (squeezeS rate n (squeezeS rate m st).2).1 := by
  induction m generalizing st with
  | zero => simp [squeezeS]
  | succ m ih => simp [squeezeS, Nat.add_right_comm m 1 n, ih]

/-- Absorbing in two parts is absorbing the concatenation. -/
theorem absorbS_append (rate : Nat) (st : Stream) (xs ys : Bytes) :
    absorbS rate (absorbS rate st xs) ys = absorbS rate st (xs ++ ys) := by
  simp [absorbS, List.foldl_append]

end MlDsaProof
