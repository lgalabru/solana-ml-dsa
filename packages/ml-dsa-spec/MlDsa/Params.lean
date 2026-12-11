/-!
# ML-DSA parameter sets

The constants of FIPS 204 (Section 4, Table 1) for its three parameter sets, and the lengths FIPS
204 derives from them (Table 2). The `example`s pin each derived length to the value FIPS 204
tabulates, so a wrong parameter fails the build.
-/

namespace MlDsa

/-- The modulus `q = 2^23 − 2^13 + 1` (FIPS 204, Section 4). -/
abbrev q : Nat := 8380417
/-- The degree of the ring `R_q = ℤ_q[X]/(X^256 + 1)`. -/
abbrev n : Nat := 256
/-- Dropped bits from `t` (Table 1). -/
abbrev d : Nat := 13
/-- A 512th root of unity modulo `q` (Section 2.5). -/
abbrev zeta : Nat := 1753

/-- Algorithm-independent notation `bitlen a` (Section 2.3): the bits of `a` in base 2. -/
def bitlen (a : Nat) : Nat := Nat.log2 a + 1

/-- An ML-DSA parameter set (FIPS 204, Table 1). `l` is FIPS 204's `ℓ`. -/
structure Params where
  name : String
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  beta : Nat
  gamma1 : Nat
  gamma2 : Nat
  omega : Nat
  lambda : Nat

/-- Bits of a `t1` coefficient: `bitlen(q − 1) − d = 10`. -/
def t1Bits : Nat := bitlen (q - 1) - d

namespace Params

variable (p : Params)

/-- Bits of a `z` coefficient: `1 + bitlen(γ1 − 1)`. -/
def zBits : Nat := 1 + bitlen (p.gamma1 - 1)
/-- The number of high-bits values, `m = (q − 1)/(2γ2)` (Algorithm 40). -/
def m : Nat := (q - 1) / (2 * p.gamma2)
/-- Bits of a `w1` coefficient: `bitlen((q − 1)/(2γ2) − 1)` (Algorithm 28). -/
def w1Bits : Nat := bitlen (p.m - 1)
/-- Bytes of the commitment hash `c̃`: `λ/4`. -/
def cTildeBytes : Nat := p.lambda / 4
/-- Bytes of a public key (Table 2): `32 + 32k(bitlen(q − 1) − d)`. -/
def pkBytes : Nat := 32 + 32 * p.k * t1Bits
/-- Bytes of a signature (Table 2): `λ/4 + ℓ·32·(1 + bitlen(γ1 − 1)) + ω + k`. -/
def sigBytes : Nat := p.cTildeBytes + p.l * 32 * p.zBits + p.omega + p.k

end Params

/-- ML-DSA-44 (FIPS 204, Table 1): security category 2. -/
def ML_DSA_44 : Params :=
  { name := "ML-DSA-44", k := 4, l := 4, eta := 2, tau := 39, beta := 78, gamma1 := 2 ^ 17,
    gamma2 := (q - 1) / 88, omega := 80, lambda := 128 }

/-- ML-DSA-65 (FIPS 204, Table 1): security category 3. -/
def ML_DSA_65 : Params :=
  { name := "ML-DSA-65", k := 6, l := 5, eta := 4, tau := 49, beta := 196, gamma1 := 2 ^ 19,
    gamma2 := (q - 1) / 32, omega := 55, lambda := 192 }

/-- ML-DSA-87 (FIPS 204, Table 1): security category 5. -/
def ML_DSA_87 : Params :=
  { name := "ML-DSA-87", k := 8, l := 7, eta := 2, tau := 60, beta := 120, gamma1 := 2 ^ 19,
    gamma2 := (q - 1) / 32, omega := 75, lambda := 256 }

/-- The parameter set with this FIPS 204 name. -/
def Params.ofName? : String → Option Params
  | "ML-DSA-44" => some ML_DSA_44
  | "ML-DSA-65" => some ML_DSA_65
  | "ML-DSA-87" => some ML_DSA_87
  | _ => none

-- Table 2: public key and signature sizes; Algorithm 28: 6-bit `w1` for ML-DSA-44, 4-bit otherwise.
example : ML_DSA_44.pkBytes = 1312 ∧ ML_DSA_44.sigBytes = 2420 ∧ ML_DSA_44.w1Bits = 6 := by decide
example : ML_DSA_65.pkBytes = 1952 ∧ ML_DSA_65.sigBytes = 3309 ∧ ML_DSA_65.w1Bits = 4 := by decide
example : ML_DSA_87.pkBytes = 2592 ∧ ML_DSA_87.sigBytes = 4627 ∧ ML_DSA_87.w1Bits = 4 := by decide
-- Table 1: `β = τ·η`.
example : ML_DSA_44.beta = ML_DSA_44.tau * ML_DSA_44.eta ∧
    ML_DSA_65.beta = ML_DSA_65.tau * ML_DSA_65.eta ∧
    ML_DSA_87.beta = ML_DSA_87.tau * ML_DSA_87.eta := by decide

end MlDsa
