import MlDsaProof.Bytes
import MlDsa.Spec

/-!
# Polynomials in memory

A polynomial is 256 little-endian `u32` coefficients: coefficient `j` of the polynomial at `p` is
`coeff s p j`. `PolyIs s p P` says memory at `p` holds the specification's `P : MlDsa.Poly`.

Every pointer here is assumed to stay clear of the top of the address space (`p + 1024 ≤ 2^64`),
which the program's pointers do: heap and account data sit far below it.
-/

open LeanSVM LeanSVM.Verify MlDsa

namespace MlDsaProof

/-- Coefficient `j` of the polynomial at `p`. -/
def coeff (s : SvmState) (p : UInt64) (j : Nat) : Nat := (s.readU32 (p + (4 * j).toUInt64)).toNat

/-- Memory at `p` holds `P`. -/
def PolyIs (s : SvmState) (p : UInt64) (P : Poly) : Prop := ∀ j, j < 256 → coeff s p j = P[j]!

/-- `readU32` sees only its four bytes. -/
theorem readU32_congr {s1 s2 : SvmState} {a : UInt64} (hnw : a.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → s1.mem x = s2.mem x) :
    s1.readU32 a = s2.readU32 a := by
  have e : ∀ k : Nat, k < 4 → s1.mem (a + k.toUInt64) = s2.mem (a + k.toUInt64) := fun k hk =>
    h _ (by rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
      (by rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
  unfold SvmState.readU32
  have e0 := e 0 (by decide); have e1 := e 1 (by decide)
  have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  simp only [show Nat.toUInt64 0 = 0 from rfl, UInt64.add_zero, show Nat.toUInt64 1 = 1 from rfl,
    show Nat.toUInt64 2 = 2 from rfl, show Nat.toUInt64 3 = 3 from rfl] at e0 e1 e2 e3
  rw [e0, e1, e2, e3]

/-- A 32-bit store changes only its four bytes. -/
theorem mem_writeU32_outside (s : SvmState) (a x : UInt64) (v : UInt32) (hnw : a.toNat + 4 ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) : (s.writeU32 a v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16
  have ne : ∀ k : UInt64, k.toNat < 4 → x ≠ a + k := fun k hk e => by
    subst e; rw [UInt64.toNat_add] at h; omega
  simp only [SvmState.writeU8]
  rw [show a + 2 + 1 = a + 3 from UInt64.add_assoc _ _ _]
  have n0 := ne 0 (by decide); simp at n0
  simp [n0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide)]

theorem readU32_writeU32_disjoint (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64)
    (hd : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) :
    (s.writeU32 a v).readU32 b = s.readU32 b :=
  readU32_congr hb (fun x h1 h2 => mem_writeU32_outside s a x v ha (by omega))

/-- A coefficient store at `p + 4j`: coefficient `j` is the value, the others keep theirs. -/
theorem coeff_writeU32 (s : SvmState) (p : UInt64) (hp : p.toNat + 1024 ≤ 2 ^ 64) (j i : Nat)
    (hj : j < 256) (hi : i < 256) (v : UInt32) :
    coeff (s.writeU32 (p + (4 * j).toUInt64) v) p i = if i = j then v.toNat else coeff s p i := by
  unfold coeff
  by_cases h : i = j
  · subst h; rw [ite_pos' rfl, readU32_writeU32_same]
  · rw [ite_neg' h, readU32_writeU32_disjoint]
    all_goals (rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)

/-- Stores outside `[p, p + 1024)` leave the polynomial at `p`. -/
theorem coeff_congr {s1 s2 : SvmState} {p : UInt64} (hp : p.toNat + 1024 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 1024 → s1.mem x = s2.mem x)
    (i : Nat) (hi : i < 256) : coeff s1 p i = coeff s2 p i := by
  unfold coeff
  have ha : (p + (4 * i).toUInt64).toNat = p.toNat + 4 * i := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  rw [readU32_congr (by omega) (fun x h1 h2 => h x (by omega) (by omega))]

/-- The program's `4 * j` offsets as numbers. -/
theorem four_mul_toNat (j : UInt64) (hj : j.toNat < 2 ^ 32) : (4 * j).toNat = 4 * j.toNat := by
  rw [UInt64.toNat_mul]; simp; omega

theorem four_mul_eq (j : UInt64) (hj : j.toNat < 2 ^ 32) : 4 * j = (4 * j.toNat).toUInt64 := by
  apply UInt64.toNat_inj.mp; rw [four_mul_toNat j hj]; simp [Nat.toUInt64]; omega

end MlDsaProof
