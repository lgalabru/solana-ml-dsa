import MlDsaProof.Run

/-!
# Words and their bytes

Memory is bytes; the sponge's lanes and the polynomials' coefficients are little-endian words.
Every fact about a word's bytes here goes through `toNat`: a little-endian word is the base-256
number of its bytes, and `omega` handles the rest.
-/

open LeanSVM

namespace MlDsaProof

/-- An OR of a value with a higher one shifted clear of it is a sum. -/
theorem or_shl_add (x y n : Nat) (hx : x < 2 ^ n) : x ||| (y <<< n) = x + y * 2 ^ n := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega

theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
      65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat := by
  unfold SvmState.readU32
  have h0 := (s.mem a).toNat_lt; have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt; have h3 := (s.mem (a + 3)).toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, or_shl_add _ _ 8 (by omega), ← Nat.shiftLeft_eq (s.mem (a + 2)).toNat,
    or_shl_add _ _ 16 (by omega), ← Nat.shiftLeft_eq (s.mem (a + 3)).toNat,
    or_shl_add _ _ 24 (by omega)]
  omega

theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.readU32 a).toNat + 4294967296 * (s.readU32 (a + 4)).toNat := by
  unfold SvmState.readU64
  have h0 := (s.readU32 a).toNat_lt; have h1 := (s.readU32 (a + 4)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, or_shl_add _ _ 32 (by omega)]
  omega

/-- Byte `k` of `w`, little-endian. -/
def byteOf (w : UInt64) (k : Nat) : UInt8 := (w >>> (8 * k).toUInt64).toUInt8

theorem byteOf_toNat (w : UInt64) (k : Nat) (hk : k < 8) :
    (byteOf w k).toNat = w.toNat / 256 ^ k % 256 := by
  unfold byteOf
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * k).toUInt64.toNat % 64 = 8 * k := by simp [Nat.toUInt64]; omega
  rw [this, Nat.shiftRight_eq_div_pow, show 256 ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

/-- A word is determined by its eight bytes. -/
theorem word_ext {w u : UInt64} (h : ∀ k, k < 8 → byteOf w k = byteOf u k) : w = u := by
  apply UInt64.toNat_inj.mp
  have e : ∀ k, k < 8 → w.toNat / 256 ^ k % 256 = u.toNat / 256 ^ k % 256 := fun k hk => by
    rw [← byteOf_toNat w k hk, ← byteOf_toNat u k hk, h k hk]
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  have hw := w.toNat_lt; have hu := u.toNat_lt
  simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one] at e0 e1 e2 e3 e4 e5 e6 e7 hw hu
  omega

theorem byteOf_xor (w u : UInt64) (k : Nat) : byteOf (w ^^^ u) k = byteOf w k ^^^ byteOf u k := by
  unfold byteOf
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_xor, hi]

/-- A byte shifted to byte `k` of a word: byte `k` is the byte, the others are zero. -/
theorem byteOf_shl (b : UInt8) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    byteOf (b.toUInt64 <<< (8 * k).toUInt64) j = if j = k then b else 0 := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hj, UInt64.toNat_shiftLeft]
  have hb := b.toNat_lt
  have : (8 * k).toUInt64.toNat % 64 = 8 * k := by simp [Nat.toUInt64]; omega
  rw [this, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, ite_true, ite_false,
    Nat.reduceEqDiff, UInt8.toNat_zero] <;> omega

/-- The bytes `readU64` reads: byte `k` of the word at `a` is the byte at `a + k`. -/
theorem byteOf_readU64 (s : SvmState) (a : UInt64) (k : Nat) (hk : k < 8) :
    byteOf (s.readU64 a) k = s.mem (a + k.toUInt64) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, readU64_toNat, readU32_toNat, readU32_toNat]
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have h0 := (s.mem a).toNat_lt; have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt; have h3 := (s.mem (a + 3)).toNat_lt
  have h4 := (s.mem (a + 4)).toNat_lt; have h5 := (s.mem (a + 5)).toNat_lt
  have h6 := (s.mem (a + 6)).toNat_lt; have h7 := (s.mem (a + 7)).toNat_lt
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [show (0 : Nat).toUInt64 = 0 from rfl, show (1 : Nat).toUInt64 = 1 from rfl,
      show (2 : Nat).toUInt64 = 2 from rfl, show (3 : Nat).toUInt64 = 3 from rfl,
      show (4 : Nat).toUInt64 = 4 from rfl, show (5 : Nat).toUInt64 = 5 from rfl,
      show (6 : Nat).toUInt64 = 6 from rfl, show (7 : Nat).toUInt64 = 7 from rfl,
      UInt64.add_zero, Nat.pow_zero, Nat.div_one, Nat.reducePow]
    omega

end MlDsaProof
