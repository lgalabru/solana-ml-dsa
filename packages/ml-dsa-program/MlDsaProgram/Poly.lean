import MlDsaProgram.Keccak
import LeanSVM.Rodata
import MlDsa.Spec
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

`zetas[k] = ζ^BitRev8(k) mod q`, compiled into the program's read-only data (`.rodata`); a lookup
is a bounds-checked load. Entry 0 is `ζ^0 = 1`, which the NTTs never read. -/

def ZETAS_TABLE : Array UInt32 := #[
  1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
  7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458, 7159240,
  5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
  5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
  3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
  394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
  3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
  5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416,
  3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
  2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
  1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034,
  4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
  5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
  7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250,
  1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
  348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
  1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
  1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
  8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
  6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
  4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
  3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
  2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950,
  7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
  6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006,
  6903432, 1994046, 2491325, 6987258, 507927, 7192532, 7655613, 6545891,
  5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
  3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
  3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976,
  3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
  6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
  8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983]

-- The table is FIPS 204's, entry by entry (`MlDsa.zetas` computes `ζ^BitRev8(k) mod q`).
example : ∀ k, k < 256 → (ZETAS_TABLE[k]!).toNat = MlDsa.zetas[k]! := by decide +kernel

/-- `zetas[k]`, from `.rodata`. -/
@[inline] def zetaAt (k : UInt64) : UInt64 := (rodataGetU32 ZETAS_TABLE k).toUInt64

/-! ### NTT and NTT⁻¹ (Algorithms 41 and 42), in place -/

/-- Lines 11 to 15 of Algorithm 41 for `j` up to `stop`. -/
svm_for nttButterflies (w : Ptr) (z len stop : UInt64) from j below stop do
  let a := (← loadU32 w (4 * j)).toUInt64
  let t := z * (← loadU32 w (4 * (j + len))).toUInt64 % Q
  storeU32 w (4 * (j + len)) ((a + Q - t) % Q).toUInt32
  storeU32 w (4 * j) ((a + t) % Q).toUInt32

/-- The blocks of one layer of Algorithm 41: block `b` uses `zetas[2^layer + b]`. -/
svm_for nttBlocks (w : Ptr) (layer len : UInt64) from b below ((1 : UInt64) <<< layer) do
  let z := zetaAt (((1 : UInt64) <<< layer) + b)
  let start := 2 * len * b
  nttButterflies w z len (start + len) start

svm_for nttLayers (w : Ptr) from layer below (8 : UInt64) do
  nttBlocks w layer ((128 : UInt64) >>> layer) 0

/-- Algorithm 41, `NTT(w)`, in place. -/
@[noinline] def ntt (w : Ptr) : SolanaM Unit := nttLayers w 0

/-- Lines 11 to 16 of Algorithm 42 for `j` up to `stop`. -/
svm_for invNttButterflies (w : Ptr) (z len stop : UInt64) from j below stop do
  let t := (← loadU32 w (4 * j)).toUInt64
  let u := (← loadU32 w (4 * (j + len))).toUInt64
  storeU32 w (4 * j) ((t + u) % Q).toUInt32
  storeU32 w (4 * (j + len)) (z * ((t + Q - u) % Q) % Q).toUInt32

/-- The blocks of one layer of Algorithm 42: block `b` uses `−zetas[256/2^layer − 1 − b]`. -/
svm_for invNttBlocks (w : Ptr) (layer len : UInt64) from b below ((128 : UInt64) >>> layer) do
  let z := Q - zetaAt (((256 : UInt64) >>> layer) - 1 - b)
  let start := 2 * len * b
  invNttButterflies w z len (start + len) start

svm_for invNttLayers (w : Ptr) from layer below (8 : UInt64) do
  invNttBlocks w layer ((1 : UInt64) <<< layer) 0

/-- Lines 22 to 24 of Algorithm 42. -/
svm_for scale (w : Ptr) from j below (256 : UInt64) do
  storeU32 w (4 * j) (NTT_INV_F * (← loadU32 w (4 * j)).toUInt64 % Q).toUInt32

/-- Algorithm 42, `NTT⁻¹(ŵ)`, in place. -/
@[noinline] def invNtt (w : Ptr) : SolanaM Unit := do
  invNttLayers w 0
  scale w 0

end MlDsaProgram
