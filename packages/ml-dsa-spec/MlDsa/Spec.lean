import MlDsa.Params
import MlDsa.Shake

/-!
# ML-DSA signature verification (FIPS 204)

The verification algorithms of FIPS 204, transcribed one by one over byte lists, for the three
parameter sets. Each definition names the algorithm it follows. `source-notes/fips-204.md`
records the exact sections and every place this transcription departs from the pseudocode in form.

Elements of `R_q` and of `T_q` are both arrays of 256 naturals in `[0, q)`; FIPS 204 keeps the two
apart by name (`ŵ` for `T_q`), and so do the definitions here. Signed quantities (`z`, the low
bits `r0`) are integers.
-/

namespace MlDsa

open Shake (shake128 shake256)

abbrev Bytes := List UInt8

/-- An element of `R_q` or of `T_q`: 256 coefficients in `[0, q)`. -/
abbrev Poly := Array Nat

/-- `H = SHAKE256` (Section 3.7). -/
def H (str : Bytes) (outLen : Nat) : Bytes := shake256 str outLen
/-- `G = SHAKE128` (Section 3.7). -/
def G (str : Bytes) (outLen : Nat) : Bytes := shake128 str outLen

/-! ### Conversion between data types (Section 7.1) -/

/-- Algorithm 9, `IntegerToBits(x, α)`: `x mod 2^α`, least significant bit first. -/
def integerToBits (x α : Nat) : List Bool := (List.range α).map fun i => x / 2 ^ i % 2 == 1

/-- Algorithm 10, `BitsToInteger(y, α)`: the number `y` encodes, least significant bit first. -/
def bitsToInteger (y : List Bool) : Nat := y.foldr (fun bit x => 2 * x + if bit then 1 else 0) 0

/-- Algorithm 12, `BitsToBytes(y)`: eight bits per byte, least significant first. -/
def bitsToBytes (y : List Bool) : Bytes :=
  (List.range ((y.length + 7) / 8)).map fun i => (bitsToInteger ((y.drop (8 * i)).take 8)).toUInt8

/-- Algorithm 13, `BytesToBits(z)`. -/
def bytesToBits (z : Bytes) : Array Bool := (z.flatMap fun byte => integerToBits byte.toNat 8).toArray

/-- Algorithm 14, `CoeffFromThreeBytes(b0, b1, b2)`: a candidate in `[0, 2^23)`, kept if below `q`. -/
def coeffFromThreeBytes (b0 b1 b2 : UInt8) : Option Nat :=
  let b2' := if b2.toNat > 127 then b2.toNat - 128 else b2.toNat
  let z := 2 ^ 16 * b2' + 2 ^ 8 * b1.toNat + b0.toNat
  if z < q then some z else none

/-- Algorithm 16, `SimpleBitPack(w, b)`: each coefficient on `bitlen b` bits. -/
def simpleBitPack (w : Poly) (b : Nat) : Bytes :=
  bitsToBytes (w.toList.flatMap fun c => integerToBits c (bitlen b))

/-- The `c`-bit field `i` of a bit string. -/
def field (z : Array Bool) (c i : Nat) : Nat := bitsToInteger (z.extract (i * c) (i * c + c)).toList

/-- Algorithm 18, `SimpleBitUnpack(v, b)`. -/
def simpleBitUnpack (v : Bytes) (b : Nat) : Poly :=
  let z := bytesToBits v
  (List.range n).toArray.map fun i => field z (bitlen b) i

/-- Algorithm 19, `BitUnpack(v, a, b)`: coefficients `b − field`, in `[b − 2^c + 1, b]`. -/
def bitUnpack (v : Bytes) (a b : Nat) : Array Int :=
  let z := bytesToBits v
  (List.range n).toArray.map fun i => (b : Int) - field z (bitlen (a + b)) i

/-- Algorithm 21, `HintBitUnpack(y)`: the hint vector, or `none` (FIPS 204's `⊥`) for a
malformed encoding. `y[ω + i]` is the running count of ones after polynomial `i`; the positions
of each polynomial's ones are strictly increasing; unused position bytes are zero. -/
def hintBitUnpack (p : Params) (y : Bytes) : Option (Array (Array Bool)) := do
  let y := y.toArray
  let (h, index) ← (List.range p.k).foldlM (init := (#[], 0)) fun (h, index) i => do
    let bound := (y[p.omega + i]!).toNat
    -- line 4: the count may not go backwards or past `ω`
    if bound < index ∨ bound > p.omega then none
    let first := index
    let hi ← (List.range' first (bound - first)).foldlM (init := Array.replicate n false)
      fun hi idx => do
        -- line 9: positions strictly increase within a polynomial
        if idx > first ∧ y[idx - 1]! ≥ y[idx]! then none
        pure (hi.set! (y[idx]!).toNat true)
    pure (h.push hi, bound)
  -- lines 16 to 19: the leftover position bytes must be zero
  if (List.range' index (p.omega - index)).any (fun i => y[i]! ≠ 0) then none
  pure h

/-! ### Encodings of keys and signatures (Section 7.2) -/

/-- The `count` consecutive `size`-byte pieces of `X` after `skip` bytes. -/
def pieces (X : Bytes) (skip size count : Nat) : List Bytes :=
  (List.range count).map fun i => ((X.drop (skip + i * size)).take size)

/-- Algorithm 23, `pkDecode(pk)`: `ρ`, then `k` polynomials of 10-bit coefficients. -/
def pkDecode (p : Params) (pk : Bytes) : Bytes × List Poly :=
  (pk.take 32, (pieces pk 32 (32 * t1Bits) p.k).map fun z => simpleBitUnpack z (2 ^ t1Bits - 1))

/-- Algorithm 27, `sigDecode(σ)`: `c̃`, the response `z`, and the hint (`none` if malformed). -/
def sigDecode (p : Params) (sig : Bytes) : Bytes × List (Array Int) × Option (Array (Array Bool)) :=
  let cTilde := sig.take p.cTildeBytes
  let z := (pieces sig p.cTildeBytes (32 * p.zBits) p.l).map fun x =>
    bitUnpack x (p.gamma1 - 1) p.gamma1
  let y := sig.drop (p.cTildeBytes + p.l * 32 * p.zBits)
  (cTilde, z, hintBitUnpack p y)

/-- Algorithm 28, `w1Encode(w1)`. -/
def w1Encode (p : Params) (w1 : List Poly) : Bytes := w1.flatMap fun w => simpleBitPack w (p.m - 1)

/-! ### Pseudorandom sampling (Section 7.3) -/

/-- Bytes of `H` output SampleInBall may read: FIPS 204, Appendix C, Table 3. -/
abbrev SAMPLE_IN_BALL_BYTES_MAX : Nat := 221
/-- Bytes of `G` output RejNTTPoly may read: FIPS 204, Appendix C, Table 3 (298 iterations). -/
abbrev REJ_NTT_POLY_BYTES_MAX : Nat := 894

/-- Lines 7 to 10 of Algorithm 29: the next byte `j ≤ i` of the stream from `pos`, and where the
stream continues; `none` once the stream's limit is reached. -/
def sampleJ (s : Array UInt8) (i : Nat) : (fuel : Nat) → (pos : Nat) → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
    if pos < SAMPLE_IN_BALL_BYTES_MAX then
      let j := (s[pos]!).toNat
      if j > i then sampleJ s i fuel (pos + 1) else some (j, pos + 1)
    else none

/-- Algorithm 29, `SampleInBall(ρ)`: `τ` coefficients `±1` placed by a Fisher–Yates shuffle, the
signs from the first 8 bytes of `H(ρ)`. `none` if the positions need more than the Appendix C
limit of `H` output. `−1` is stored as `q − 1`. -/
def sampleInBall (p : Params) (rho : Bytes) : Option Poly := do
  let s := (H rho SAMPLE_IN_BALL_BYTES_MAX).toArray
  let h := bytesToBits (s.extract 0 8).toList
  let (c, _) ← (List.range' (n - p.tau) p.tau).foldlM (init := (Array.replicate n 0, 8))
    fun (c, pos) i => do
      let (j, pos) ← sampleJ s i SAMPLE_IN_BALL_BYTES_MAX pos
      let c := c.set! i c[j]!
      pure (c.set! j (if h[i + p.tau - n]! then q - 1 else 1), pos)
  pure c

/-- The loop of Algorithm 30: accept three-byte candidates below `q` until 256 are found; `none`
if the Appendix C limit of iterations runs out first. -/
def rejNTTLoop (s : Array UInt8) : (fuel : Nat) → (pos : Nat) → Poly → Option Poly
  | 0, _, a => if a.size = n then some a else none
  | fuel + 1, pos, a =>
    if a.size = n then some a
    else match coeffFromThreeBytes s[pos]! s[pos + 1]! s[pos + 2]! with
      | some coeff => rejNTTLoop s fuel (pos + 3) (a.push coeff)
      | none => rejNTTLoop s fuel (pos + 3) a

/-- Algorithm 30, `RejNTTPoly(ρ)`: an element of `T_q` sampled from `G(ρ)`. -/
def rejNTTPoly (rho : Bytes) : Option Poly :=
  rejNTTLoop (G rho REJ_NTT_POLY_BYTES_MAX).toArray (REJ_NTT_POLY_BYTES_MAX / 3) 0 #[]

/-- Algorithm 32, `ExpandA(ρ)`: `Â[r][s] = RejNTTPoly(ρ ‖ s ‖ r)`. -/
def expandA (p : Params) (rho : Bytes) : Option (List (List Poly)) :=
  (List.range p.k).mapM fun r =>
    (List.range p.l).mapM fun s => rejNTTPoly (rho ++ [s.toUInt8, r.toUInt8])

/-! ### High-order and low-order bits and hints (Section 7.4) -/

/-- `m mod± α` for even `α` (Section 2.3): the representative in `(−α/2, α/2]`. -/
def modPm (m : Int) (α : Nat) : Int :=
  let x := m % α
  if x > α / 2 then x - α else x

/-- Algorithm 36, `Decompose(r)`: `r ≡ r1·(2γ2) + r0`, with the wrap at `q − 1` folded into `r1 = 0`. -/
def decompose (p : Params) (r : Nat) : Int × Int :=
  let rPlus : Int := r % q
  let r0 := modPm rPlus (2 * p.gamma2)
  if rPlus - r0 = q - 1 then (0, r0 - 1) else ((rPlus - r0) / (2 * p.gamma2 : Nat), r0)

/-- Algorithm 40, `UseHint(h, r)`. -/
def useHint (p : Params) (h : Bool) (r : Nat) : Nat :=
  let (r1, r0) := decompose p r
  if h ∧ r0 > 0 then ((r1 + 1) % (p.m : Int)).toNat
  else if h ∧ r0 ≤ 0 then ((r1 - 1) % (p.m : Int)).toNat
  else r1.toNat

/-! ### NTT and NTT⁻¹ (Section 7.5) -/

/-- Algorithm 43, `BitRev8(m)`. -/
def bitRev8 (m : Nat) : Nat := bitsToInteger (integerToBits m 8).reverse

/-- `zetas[k] = ζ^BitRev8(k) mod q` (Appendix B). Only `k = 1, …, 255` is used. -/
def zetas : Array Nat := (List.range n).toArray.map fun k => zeta ^ bitRev8 k % q

-- Appendix B: the first and last entries of the table.
example : zetas[1]! = 4808194 ∧ zetas[2]! = 3765607 ∧ zetas[255]! = 7648983 := by decide +kernel

/-- Lines 12 to 14 of Algorithm 41, for one `j`. -/
def nttButterfly (z len : Nat) (w : Poly) (j : Nat) : Poly :=
  let t := z * w[j + len]! % q
  let w := w.set! (j + len) ((w[j]! + q - t) % q)
  w.set! j ((w[j]! + t) % q)

/-- Algorithm 41, `NTT(w)`. Layer `l` has `len = 128/2^l` and `2^l` blocks; block `b` starts at
`2·len·b` and uses `zetas[m]` with `m = 2^l + b`, the value the pseudocode's counter has there. -/
def ntt (w : Poly) : Poly :=
  (List.range 8).foldl (fun w l =>
    let len := 128 / 2 ^ l
    (List.range (2 ^ l)).foldl (fun w b =>
      (List.range' (2 * len * b) len).foldl (nttButterfly zetas[2 ^ l + b]! len) w) w) w

/-- Lines 12 to 15 of Algorithm 42, for one `j`, with `z = −zetas[m] mod q`. -/
def invNttButterfly (z len : Nat) (w : Poly) (j : Nat) : Poly :=
  let t := w[j]!
  let w := w.set! j ((t + w[j + len]!) % q)
  let w := w.set! (j + len) ((t + q - w[j + len]!) % q)
  w.set! (j + len) (z * w[j + len]! % q)

/-- `f = 256⁻¹ mod q` (Algorithm 42, line 21). -/
abbrev NTT_INV_F : Nat := 8347681
example : NTT_INV_F * 256 % q = 1 := by decide

/-- Algorithm 42, `NTT⁻¹(ŵ)`. Layer `l` has `len = 2^l` and `128/2^l` blocks; block `b` uses
`m = 256/2^l − 1 − b`, the value the pseudocode's counter has there. -/
def invNtt (w : Poly) : Poly :=
  let w := (List.range 8).foldl (fun w l =>
    let len := 2 ^ l
    (List.range (128 / len)).foldl (fun w b =>
      (List.range' (2 * len * b) len).foldl (invNttButterfly (q - zetas[256 / len - 1 - b]!) len) w)
      w) w
  w.map fun c => NTT_INV_F * c % q

/-- Pointwise product in `T_q` (Section 2.5, `∘`). -/
def mulNtt (a b : Poly) : Poly := (List.range n).toArray.map fun i => a[i]! * b[i]! % q
/-- Sum in `T_q`. -/
def addNtt (a b : Poly) : Poly := (List.range n).toArray.map fun i => (a[i]! + b[i]!) % q
/-- Difference in `T_q`. -/
def subNtt (a b : Poly) : Poly := (List.range n).toArray.map fun i => (a[i]! + q - b[i]!) % q

/-! ### Verification (Section 6.3 and Section 5.3) -/

/-- `‖z‖∞ < bound` for integer coefficients. -/
def normBelow (z : List (Array Int)) (bound : Nat) : Bool :=
  z.all fun zi => zi.all fun c => c.natAbs < bound

/-- Algorithm 8, `ML-DSA.Verify_internal`, from line 8 on: `μ` is the message representative of
line 7, computed by the caller (`verifyInternal`) or supplied whole (`verifyMu`). Also refuses a
key or signature of the wrong length, which FIPS 204 leaves to the input types. -/
def verifyMu (p : Params) (pk mu sig : Bytes) : Bool :=
  if pk.length ≠ p.pkBytes ∨ sig.length ≠ p.sigBytes then false else
  -- lines 1 to 4
  let (rho, t1) := pkDecode p pk
  let (cTilde, z, h?) := sigDecode p sig
  match h?, expandA p rho, sampleInBall p cTilde with
  | some h, some aHat, some c =>
    -- line 9: w′ = NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ NTT(t1 · 2^d))
    let zHat := z.map fun zi => ntt (zi.map fun coeff => (coeff % (q : Int)).toNat)
    let cHat := ntt c
    let wApprox := (List.range p.k).map fun i =>
      let tHat := ntt ((t1[i]!).map fun coeff => coeff * 2 ^ d % q)
      let az := (List.range p.l).foldl (fun acc s => addNtt acc (mulNtt aHat[i]![s]! zHat[s]!))
        (Array.replicate n 0)
      invNtt (subNtt az (mulNtt cHat tHat))
    -- line 10: w1′ = UseHint(h, w′), coefficient by coefficient
    let w1 := (List.range p.k).map fun i =>
      (List.range n).toArray.map fun j => useHint p h[i]![j]! wApprox[i]![j]!
    -- lines 12 and 13
    let cTilde' := H (mu ++ w1Encode p w1) p.cTildeBytes
    normBelow z (p.gamma1 - p.beta) && cTilde == cTilde'
  -- line 3 (malformed hint), or a sampling limit of Appendix C reached
  | _, _, _ => false

/-- Algorithm 8, `ML-DSA.Verify_internal(pk, M′, σ)`: lines 6 and 7 compute
`μ = H(H(pk, 64) ‖ M′, 64)`. -/
def verifyInternal (p : Params) (pk M' sig : Bytes) : Bool :=
  verifyMu p pk (H (H pk 64 ++ M') 64) sig

/-- Algorithm 3, `ML-DSA.Verify(pk, M, σ, ctx)`: `M′ = 0 ‖ |ctx| ‖ ctx ‖ M`. A context longer
than 255 bytes is FIPS 204's error `⊥`, reported as `false`. -/
def verify (p : Params) (pk M sig ctx : Bytes) : Bool :=
  if ctx.length > 255 then false
  else verifyInternal p pk ([0, ctx.length.toUInt8] ++ ctx ++ M) sig

end MlDsa
