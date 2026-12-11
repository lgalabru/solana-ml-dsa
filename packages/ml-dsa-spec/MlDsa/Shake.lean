/-!
# SHAKE128 and SHAKE256 (FIPS 202)

`Keccak-p[1600, 24]` (FIPS 202, Section 3) and the sponge construction (Section 4) with the
SHAKE domain suffix (Section 6.2), transcribed over byte lists. A state is 25 lanes of 64 bits;
lane `x + 5y` holds `A[x, y, ·]`, bit `z` of the lane being `A[x, y, z]` (Section 3.1.2), which is
the little-endian reading of the state's bytes the sponge absorbs.

FIPS 204 uses `G = SHAKE128` and `H = SHAKE256` (FIPS 204, Section 3.7). The incremental
`Squeeze` calls of FIPS 204 produce a prefix of the same output stream as one long squeeze
(SP 800-185 defines them that way), so the sampling algorithms read a prefix of `shake128 ρ L`.
-/

namespace MlDsa.Shake

abbrev Bytes := List UInt8

/-- A Keccak-f[1600] state: 25 lanes, lane `x + 5y` at index `x + 5y`. -/
abbrev State := Array UInt64

/-- Lanes in a state, `5 × 5`. -/
abbrev LANES : Nat := 25
/-- Rounds of Keccak-f[1600]: `12 + 2ℓ` with `ℓ = 6` (Section 3.4). -/
abbrev ROUNDS : Nat := 24

/-- Lane `(x, y)`, coordinates taken mod 5. -/
@[inline] def lane (A : State) (x y : Nat) : UInt64 := A[x % 5 + 5 * (y % 5)]!

/-- `ROT(w, r)`: the lane rotated so bit `z` moves to bit `z + r mod 64`. -/
@[inline] def rotl (w : UInt64) (r : Nat) : UInt64 :=
  if r % 64 = 0 then w else (w <<< (r % 64).toUInt64) ||| (w >>> (64 - r % 64).toUInt64)

/-- Algorithm 1, `θ`: XOR each bit with the parities of two neighbouring columns. -/
def theta (A : State) : State :=
  let C := (List.range 5).toArray.map fun x =>
    lane A x 0 ^^^ lane A x 1 ^^^ lane A x 2 ^^^ lane A x 3 ^^^ lane A x 4
  let D := (List.range 5).toArray.map fun x => C[(x + 4) % 5]! ^^^ rotl C[(x + 1) % 5]! 1
  (List.range LANES).toArray.map fun i => A[i]! ^^^ D[i % 5]!

/-- The offsets of Algorithm 2, `ρ`: walking `(x, y) ← (y, 2x + 3y)` from `(1, 0)`, lane `(x, y)`
at step `t` rotates by `(t + 1)(t + 2)/2`. Lane `(0, 0)` does not move. -/
def rhoOffsets : Array Nat :=
  let (offsets, _, _) := (List.range 24).foldl (init := (Array.replicate LANES 0, 1, 0))
    fun (offsets, x, y) t => (offsets.set! (x + 5 * y) ((t + 1) * (t + 2) / 2 % 64), y, (2 * x + 3 * y) % 5)
  offsets

-- FIPS 202, Table 2, read by lane index.
example : rhoOffsets = #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8,
    18, 2, 61, 56, 14] := by decide +kernel

/-- Algorithm 2, `ρ`. -/
def rho (A : State) : State :=
  (List.range LANES).toArray.map fun i => rotl A[i]! rhoOffsets[i]!

/-- Algorithm 3, `π`: `A′[x, y] = A[(x + 3y) mod 5, x]`. -/
def pi (A : State) : State :=
  (List.range LANES).toArray.map fun i => lane A (i % 5 + 3 * (i / 5)) (i % 5)

/-- Algorithm 4, `χ`: `A′[x, y] = A[x, y] ⊕ (¬A[x + 1, y] ∧ A[x + 2, y])`. -/
def chi (A : State) : State :=
  (List.range LANES).toArray.map fun i =>
    let x := i % 5
    let y := i / 5
    lane A x y ^^^ (~~~(lane A (x + 1) y) &&& lane A (x + 2) y)

/-- Algorithm 5, `rc(t)`: bit `t` of the degree-8 LFSR sequence, with `R[i]` as bit `i` of `R`. -/
def rc (t : Nat) : Bool :=
  let R := (List.range (t % 255)).foldl (init := (1 : Nat)) fun R _ =>
    -- `R ← 0 ‖ R`, then `R[0], R[4], R[5], R[6] ⊕= R[8]`, then `Trunc_8`
    let R9 := R <<< 1
    let top := (R9 >>> 8) &&& 1
    (R9 ^^^ top ^^^ (top <<< 4) ^^^ (top <<< 5) ^^^ (top <<< 6)) &&& 0xff
  R &&& 1 == 1

/-- The round constant of Algorithm 6, `ι`: bit `2^j − 1` is `rc(j + 7 i_r)` for `j ≤ 6`. -/
def roundConstant (ir : Nat) : UInt64 :=
  (List.range 7).foldl (fun RC j => if rc (j + 7 * ir) then RC ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64) else RC) 0

-- The first, second and last of the round constants (the usual published table).
example : roundConstant 0 = 0x0000000000000001 ∧ roundConstant 1 = 0x0000000000008082 ∧
    roundConstant 23 = 0x8000000080008008 := by decide +kernel

/-- Algorithm 6, `ι`. -/
def iota (A : State) (ir : Nat) : State := A.set! 0 (A[0]! ^^^ roundConstant ir)

/-- `Rnd(A, i_r) = ι(χ(π(ρ(θ(A)))), i_r)` (Section 3.3). -/
def round (A : State) (ir : Nat) : State := iota (chi (pi (rho (theta A)))) ir

/-- Algorithm 7, `Keccak-p[1600, 24]`, which is `Keccak-f[1600]` (Section 3.4). -/
def keccakF (A : State) : State := (List.range ROUNDS).foldl round A

/-- The all-zero state. -/
def zeroState : State := Array.replicate LANES 0

/-- Little-endian lane from 8 bytes. -/
def laneOfBytes (bs : Bytes) : UInt64 :=
  (List.range 8).foldl (fun w i => w ||| ((bs.getD i 0).toUInt64 <<< (8 * i).toUInt64)) 0

/-- The 8 bytes of a lane, little-endian. -/
def bytesOfLane (w : UInt64) : Bytes := (List.range 8).map fun i => (w >>> (8 * i).toUInt64).toUInt8

/-- XOR one `rate`-byte block into the first `rate/8` lanes. -/
def absorbBlock (A : State) (block : Bytes) (rate : Nat) : State :=
  (List.range (rate / 8)).foldl (fun A i => A.set! i (A[i]! ^^^ laneOfBytes (block.drop (8 * i)))) A

/-- `SHAKE`'s padded input: `M ‖ 1111 ‖ pad10*1` (Sections 5.1 and 6.2), in bytes: `0x1F`, zeros,
and `0x80` in the last byte of the block (the two merge into `0x9F` when one byte is left). -/
def pad (msg : Bytes) (rate : Nat) : Bytes :=
  let padLen := rate - msg.length % rate
  let padding := (List.range padLen).map fun i =>
    (if i = 0 then (0x1f : UInt8) else 0) ||| (if i = padLen - 1 then 0x80 else 0)
  msg ++ padding

/-- Absorb the padded message one block at a time (Algorithm 8, steps 1 to 6). `fuel` is the
number of blocks: each step consumes one. -/
def absorbBlocks (rate : Nat) : (fuel : Nat) → State → Bytes → State
  | 0, A, _ => A
  | fuel + 1, A, P => absorbBlocks rate fuel (keccakF (absorbBlock A (P.take rate) rate)) (P.drop rate)

/-- Squeeze `blocks` blocks of `rate` bytes (Algorithm 8, steps 7 to 10). -/
def squeezeBlocks (rate : Nat) : (blocks : Nat) → State → Bytes
  | 0, _ => []
  | blocks + 1, A =>
    ((List.range (rate / 8)).flatMap fun i => bytesOfLane A[i]!) ++ squeezeBlocks rate blocks (keccakF A)

/-- Algorithm 8, `SPONGE[Keccak-p[1600, 24], pad10*1, r]` with the SHAKE suffix: `outLen` bytes
of `SHAKE` at rate `rate` bytes. -/
def shake (rate : Nat) (msg : Bytes) (outLen : Nat) : Bytes :=
  let P := pad msg rate
  let A := absorbBlocks rate (P.length / rate) zeroState P
  (squeezeBlocks rate ((outLen + rate - 1) / rate) A).take outLen

/-- `SHAKE128(M, 8·outLen)`: rate 168 bytes (capacity 256 bits). -/
def shake128 (msg : Bytes) (outLen : Nat) : Bytes := shake 168 msg outLen

/-- `SHAKE256(M, 8·outLen)`: rate 136 bytes (capacity 512 bits). -/
def shake256 (msg : Bytes) (outLen : Nat) : Bytes := shake 136 msg outLen

end MlDsa.Shake
