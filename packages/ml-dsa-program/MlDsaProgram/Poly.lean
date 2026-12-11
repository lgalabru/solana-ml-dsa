import MlDsaProgram.Keccak
import MlDsa.Params

/-!
# Polynomials in sBPF

A polynomial (an element of `R_q` or `T_q`) is 256 coefficients in `[0, q)`, each a `u32`
little-endian: 1,024 bytes. Products of two coefficients stay below `q² < 2^46`, so plain 64-bit
multiplication and `%` compute FIPS 204's arithmetic directly; no Montgomery form.
-/

open LeanSVM MlDsa

namespace MlDsaProgram

svm_const Q := q
/-- `2^d`, the scale of `t1` (Algorithm 8, line 9). -/
svm_const TWO_POW_D := 2 ^ d
/-- `ζ`, a 512th root of unity modulo `q`. -/
svm_const ZETA := zeta
/-- `256⁻¹ mod q` (Algorithm 42, line 21). -/
svm_const NTT_INV_F := 8347681

/-- Bytes of one polynomial. -/
abbrev POLY_BYTES : UInt64 := 1024

/-! ### The zetas table (Appendix B)

`zetas[k] = ζ^BitRev8(k) mod q`. Since `BitRev8` is its own inverse, walking `i` and storing
`ζ^i` at `BitRev8(i)` fills the table with one multiplication per entry. -/

/-- Algorithm 43, `BitRev8(m)`, for `m < 256`. -/
@[inline] def bitRev8 (m : UInt64) : UInt64 :=
  ((m &&& 1) <<< 7) ||| ((m &&& 2) <<< 5) ||| ((m &&& 4) <<< 3) ||| ((m &&& 8) <<< 1) |||
    ((m &&& 16) >>> 1) ||| ((m &&& 32) >>> 3) ||| ((m &&& 64) >>> 5) ||| ((m &&& 128) >>> 7)

/-- Store `ζ^i` at `BitRev8(i)` for `i` from the counter's start, `power = ζ^i mod q`. -/
def zetasLoop (zetas : Ptr) (power i : UInt64) : SolanaM Unit := do
  if _h : i < 256 then
    storeU32 zetas (4 * bitRev8 i) power.toUInt32
    zetasLoop zetas (power * ZETA % Q) (i + 1)
  else pure ()
termination_by 256 - i.toNat
decreasing_by exact LeanSVM.Loop.measure_dec ‹_›

@[noinline] def initZetas (zetas : Ptr) : SolanaM Unit := zetasLoop zetas 1 0

/-! ### NTT and NTT⁻¹ (Algorithms 41 and 42), in place -/

/-- Lines 11 to 15 of Algorithm 41 for `j` up to `stop`. -/
svm_for nttButterflies (w : Ptr) (z len stop : UInt64) from j below stop do
  let a := (← loadU32 w (4 * j)).toUInt64
  let t := z * (← loadU32 w (4 * (j + len))).toUInt64 % Q
  storeU32 w (4 * (j + len)) ((a + Q - t) % Q).toUInt32
  storeU32 w (4 * j) ((a + t) % Q).toUInt32

/-- The blocks of one layer of Algorithm 41: block `b` uses `zetas[2^layer + b]`. -/
svm_for nttBlocks (w zetas : Ptr) (layer len : UInt64) from b below ((1 : UInt64) <<< layer) do
  let z := (← loadU32 zetas (4 * (((1 : UInt64) <<< layer) + b))).toUInt64
  let start := 2 * len * b
  nttButterflies w z len (start + len) start

svm_for nttLayers (w zetas : Ptr) from layer below (8 : UInt64) do
  nttBlocks w zetas layer ((128 : UInt64) >>> layer) 0

/-- Algorithm 41, `NTT(w)`, in place. -/
@[noinline] def ntt (w zetas : Ptr) : SolanaM Unit := nttLayers w zetas 0

/-- Lines 11 to 16 of Algorithm 42 for `j` up to `stop`. -/
svm_for invNttButterflies (w : Ptr) (z len stop : UInt64) from j below stop do
  let t := (← loadU32 w (4 * j)).toUInt64
  let u := (← loadU32 w (4 * (j + len))).toUInt64
  storeU32 w (4 * j) ((t + u) % Q).toUInt32
  storeU32 w (4 * (j + len)) (z * ((t + Q - u) % Q) % Q).toUInt32

/-- The blocks of one layer of Algorithm 42: block `b` uses `−zetas[256/2^layer − 1 − b]`. -/
svm_for invNttBlocks (w zetas : Ptr) (layer len : UInt64) from b below ((128 : UInt64) >>> layer) do
  let z := Q - (← loadU32 zetas (4 * (((256 : UInt64) >>> layer) - 1 - b))).toUInt64
  let start := 2 * len * b
  invNttButterflies w z len (start + len) start

svm_for invNttLayers (w zetas : Ptr) from layer below (8 : UInt64) do
  invNttBlocks w zetas layer ((1 : UInt64) <<< layer) 0

/-- Lines 22 to 24 of Algorithm 42. -/
svm_for scale (w : Ptr) from j below (256 : UInt64) do
  storeU32 w (4 * j) (NTT_INV_F * (← loadU32 w (4 * j)).toUInt64 % Q).toUInt32

/-- Algorithm 42, `NTT⁻¹(ŵ)`, in place. -/
@[noinline] def invNtt (w zetas : Ptr) : SolanaM Unit := do
  invNttLayers w zetas 0
  scale w 0

end MlDsaProgram
