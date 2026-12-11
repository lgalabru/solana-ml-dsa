import LeanSVM

/-!
# SHAKE128 and SHAKE256 in sBPF

Solana has no SHAKE syscall (`sol_keccak256` is the legacy Keccak-256 hash, a different padding),
so the program computes `Keccak-f[1600]` itself, as `MlDsa.Shake` specifies it.

A sponge lives in memory at `S`: the 25 lanes of the state (`A`, lane `x + 5y` at byte
`8(x + 5y)`, little-endian, so the state's bytes are the sponge's bytes in order), a second
25-lane array (`B`, the output of `ρ` and `π`), and the byte position in the current block.
Absorbing and squeezing go one byte at a time and permute when a block is full, which is the
incremental `Absorb`/`Squeeze` interface FIPS 204 uses (Section 3.7).
-/

open LeanSVM

namespace MlDsaProgram.Keccak

/-- Byte offset of the temporary lanes `B`. -/
abbrev B_OFFSET : UInt64 := 200
/-- Byte offset of the position in the current block. -/
abbrev POS_OFFSET : UInt64 := 400
/-- Byte offset of `θ`'s column parities, then of its `D[x]`. -/
abbrev D_OFFSET : UInt64 := 408
/-- Bytes of a sponge in memory. -/
abbrev SPONGE_BYTES : UInt64 := 448
/-- SHAKE128's rate in bytes. -/
abbrev RATE_128 : UInt64 := 168
/-- SHAKE256's rate in bytes. -/
abbrev RATE_256 : UInt64 := 136
/-- All ones: `~~~w` is `w ^^^ ONES` (the compiler lowers XOR, not complement). -/
abbrev ONES : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `ROT(w, r)` for `0 < r < 64`. -/
@[inline] def rotl (w r : UInt64) : UInt64 := (w <<< r) ||| (w >>> (64 - r))

/-- The parity of column `x`: the XOR of its five lanes (`θ`, step 1). -/
@[inline] def column (S : Ptr) (x : UInt64) : SolanaM UInt64 := do
  pure ((← loadU64 S (8 * x)) ^^^ (← loadU64 S (8 * (x + 5))) ^^^ (← loadU64 S (8 * (x + 10))) ^^^
    (← loadU64 S (8 * (x + 15))) ^^^ (← loadU64 S (8 * (x + 20))))

/-- `θ`, `ρ` and `π` for one lane: `B[dst] = ROT(A[src] ⊕ D[src mod 5], ρ-offset of src)`, where
`dst = (x, y)` takes `src = ((x + 3y) mod 5, x)`. -/
@[inline] def rhoPi (S : Ptr) (dst src d r : UInt64) : SolanaM Unit := do
  let a := (← loadU64 S (8 * src)) ^^^ d
  storeU64 S (B_OFFSET + 8 * dst) (if r == 0 then a else rotl a r)

/-- `χ` for row `y`: `A[x, y] = B[x, y] ⊕ (¬B[x + 1, y] ∧ B[x + 2, y])`. -/
@[inline] def chiRow (S : Ptr) (y : UInt64) : SolanaM Unit := do
  let row := B_OFFSET + 40 * y
  let b0 ← loadU64 S row
  let b1 ← loadU64 S (row + 8)
  let b2 ← loadU64 S (row + 16)
  let b3 ← loadU64 S (row + 24)
  let b4 ← loadU64 S (row + 32)
  storeU64 S (40 * y) (b0 ^^^ ((b1 ^^^ ONES) &&& b2))
  storeU64 S (40 * y + 8) (b1 ^^^ ((b2 ^^^ ONES) &&& b3))
  storeU64 S (40 * y + 16) (b2 ^^^ ((b3 ^^^ ONES) &&& b4))
  storeU64 S (40 * y + 24) (b3 ^^^ ((b4 ^^^ ONES) &&& b0))
  storeU64 S (40 * y + 32) (b4 ^^^ ((b0 ^^^ ONES) &&& b1))

/-- `Rnd(A, i_r)` (FIPS 202, Section 3.3) with round constant `rc`. -/
@[noinline] def round (S : Ptr) (rc : UInt64) : SolanaM Unit := do
  storeU64 S (D_OFFSET + 0) (← column S 0)
  storeU64 S (D_OFFSET + 8) (← column S 1)
  storeU64 S (D_OFFSET + 16) (← column S 2)
  storeU64 S (D_OFFSET + 24) (← column S 3)
  storeU64 S (D_OFFSET + 32) (← column S 4)
  let c0 ← loadU64 S (D_OFFSET + 0)
  let c1 ← loadU64 S (D_OFFSET + 8)
  let c4 ← loadU64 S (D_OFFSET + 32)
  storeU64 S (D_OFFSET + 0) (c4 ^^^ rotl c1 1)
  let c2 ← loadU64 S (D_OFFSET + 16)
  storeU64 S (D_OFFSET + 8) (c0 ^^^ rotl c2 1)
  let c3 ← loadU64 S (D_OFFSET + 24)
  storeU64 S (D_OFFSET + 16) (c1 ^^^ rotl c3 1)
  storeU64 S (D_OFFSET + 24) (c2 ^^^ rotl c4 1)
  storeU64 S (D_OFFSET + 32) (c3 ^^^ rotl c0 1)
  let d0 ← loadU64 S (D_OFFSET + 0)
  rhoPi S 0 0 d0 0
  rhoPi S 7 10 d0 3
  rhoPi S 14 20 d0 18
  rhoPi S 16 5 d0 36
  rhoPi S 23 15 d0 41
  let d1 ← loadU64 S (D_OFFSET + 8)
  rhoPi S 1 6 d1 44
  rhoPi S 8 16 d1 45
  rhoPi S 10 1 d1 1
  rhoPi S 17 11 d1 10
  rhoPi S 24 21 d1 2
  let d2 ← loadU64 S (D_OFFSET + 16)
  rhoPi S 2 12 d2 43
  rhoPi S 9 22 d2 61
  rhoPi S 11 7 d2 6
  rhoPi S 18 17 d2 15
  rhoPi S 20 2 d2 62
  let d3 ← loadU64 S (D_OFFSET + 24)
  rhoPi S 3 18 d3 21
  rhoPi S 5 3 d3 28
  rhoPi S 12 13 d3 25
  rhoPi S 19 23 d3 56
  rhoPi S 21 8 d3 55
  let d4 ← loadU64 S (D_OFFSET + 32)
  rhoPi S 4 24 d4 14
  rhoPi S 6 9 d4 20
  rhoPi S 13 19 d4 8
  rhoPi S 15 4 d4 27
  rhoPi S 22 14 d4 39
  chiRow S 0
  chiRow S 1
  chiRow S 2
  chiRow S 3
  chiRow S 4
  storeU64 S 0 ((← loadU64 S 0) ^^^ rc)

/-- `Keccak-f[1600]`: the 24 rounds, each with its constant (FIPS 202, Algorithm 6). -/
@[noinline] def keccakF (S : Ptr) : SolanaM Unit := do
  round S 0x0000000000000001
  round S 0x0000000000008082
  round S 0x800000000000808A
  round S 0x8000000080008000
  round S 0x000000000000808B
  round S 0x0000000080000001
  round S 0x8000000080008081
  round S 0x8000000000008009
  round S 0x000000000000008A
  round S 0x0000000000000088
  round S 0x0000000080008009
  round S 0x000000008000000A
  round S 0x000000008000808B
  round S 0x800000000000008B
  round S 0x8000000000008089
  round S 0x8000000000008003
  round S 0x8000000000008002
  round S 0x8000000000000080
  round S 0x000000000000800A
  round S 0x800000008000000A
  round S 0x8000000080008081
  round S 0x8000000000008080
  round S 0x0000000080000001
  round S 0x8000000080008008

/-- An empty sponge: the zero state, at the start of a block. -/
@[noinline] def init (S : Ptr) : SolanaM Unit := do
  memset S 0 200
  storeU64 S POS_OFFSET 0

/-- Absorb one byte; permute when the block is full. -/
@[inline] def absorbByte (S : Ptr) (rate : UInt64) (byte : UInt8) : SolanaM Unit := do
  let pos ← loadU64 S POS_OFFSET
  storeU8 S pos ((← loadU8 S pos) ^^^ byte)
  if pos + 1 == rate then
    keccakF S
    storeU64 S POS_OFFSET 0
  else storeU64 S POS_OFFSET (pos + 1)

/-- Absorb bytes `i … len − 1` of `src` at block position `pos`: a whole lane at a time when the
position is lane-aligned and a lane's worth remains (the state is little-endian, so XOR-ing the
lane XORs its eight bytes in order), else one byte. -/
def absorbLoop (S src : Ptr) (rate len pos i : UInt64) : SolanaM Unit := do
  if _h : i < len then
    if pos &&& 7 == 0 && len - i ≥ 8 then
      storeU64 S pos ((← loadU64 S pos) ^^^ (← loadU64 src i))
      if pos + 8 == rate then
        keccakF S
        absorbLoop S src rate len 0 (i + 8)
      else absorbLoop S src rate len (pos + 8) (i + 8)
    else
      storeU8 S pos ((← loadU8 S pos) ^^^ (← loadU8 src i))
      if pos + 1 == rate then
        keccakF S
        absorbLoop S src rate len 0 (i + 1)
      else absorbLoop S src rate len (pos + 1) (i + 1)
  else storeU64 S POS_OFFSET pos
termination_by len.toNat - i.toNat
decreasing_by
  all_goals first
    | exact LeanSVM.Loop.measure_dec ‹_›
    | (have h8 : (8 : UInt64) ≤ len - i := by simp_all
       have hi := UInt64.lt_iff_toNat_lt.mp ‹i < len›
       have h8' := UInt64.le_iff_toNat_le.mp h8
       rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt ‹i < len›)] at h8'
       rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := len.toNat_lt; simp at h8' ⊢; omega)]
       simp at h8' ⊢; omega)

/-- Absorb the `len` bytes at `src`. -/
@[noinline] def absorb (S src : Ptr) (rate len : UInt64) : SolanaM Unit := do
  absorbLoop S src rate len (← loadU64 S POS_OFFSET) 0

/-- End the input: the SHAKE suffix and `pad10*1` (`0x1F` here, `0x80` in the block's last byte),
then the permutation; squeezing starts at the beginning of the block. -/
@[noinline] def finish (S : Ptr) (rate : UInt64) : SolanaM Unit := do
  let pos ← loadU64 S POS_OFFSET
  storeU8 S pos ((← loadU8 S pos) ^^^ 0x1F)
  storeU8 S (rate - 1) ((← loadU8 S (rate - 1)) ^^^ 0x80)
  keccakF S
  storeU64 S POS_OFFSET 0

/-- Squeeze one byte; permute first when the block is used up. -/
@[noinline] def squeezeByte (S : Ptr) (rate : UInt64) : SolanaM UInt64 := do
  let pos ← loadU64 S POS_OFFSET
  if pos == rate then
    keccakF S
    storeU64 S POS_OFFSET 1
    pure (← loadU8 S 0).toUInt64
  else
    storeU64 S POS_OFFSET (pos + 1)
    pure (← loadU8 S pos).toUInt64

/-- Squeeze `len` bytes to `out`. -/
svm_for squeeze (S out : Ptr) (rate len : UInt64) from i below len do
  storeU8 out i (← squeezeByte S rate).toUInt8

end MlDsaProgram.Keccak
