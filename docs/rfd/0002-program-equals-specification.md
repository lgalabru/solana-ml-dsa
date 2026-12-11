# RFD 0002: Proving the program computes the specification

State: adopted (ADR 0001)
Authors: Ludo Galabru · Started: 2026-12-10

## Problem

Prove, in Lean's kernel, that the `Verify` instruction succeeds exactly when FIPS 204's
`ML-DSA.Verify` accepts, for every input: not only the 15 NIST vectors the runbooks send. The
program and the specification compute the same thing very differently: lanes and bytes in a
mutable heap against arrays and bit lists, a byte-at-a-time sponge against a block-wise one,
in-place NTTs against folds, early exits against a final Boolean.

## Sketch

The proof is built bottom up, one program function per theorem, each stating what the function
leaves in memory and a frame for everything else
([map](../../packages/ml-dsa-proof/README.md)):

1. **Keccak.** The sponge's memory is read as 64 words (`view`); a store is an update of that
   view. `kstep` runs a straight-line program one action at a time, resolving each load to the
   starting words at once, so a whole round (about 140 loads and stores) runs symbolically in
   seconds and compares lane by lane with FIPS 202's `Rnd`.
2. **The sponge.** A pure model (`Stream`: lanes and a position) absorbs and squeezes a byte at a
   time and is proved equal to FIPS 202's block-wise `SHAKE` once. Each program operation (init,
   absorb with its lane fast path, absorbByte, finish, squeeze) is proved to move the memory from
   one model state to the next.
3. **Polynomials** are 256 `u32` coefficients (`PolyIs`). The NTT, sampling, decoding, hints and
   the row arithmetic each get a theorem against the specification's function.
4. **Composition.** `verify_spec` threads twenty steps. `Keeps` (a region untouched) converts from
   every step's frame, so each live value (the zetas, `ẑ`, `ĉ`, the hint, `μ`, the key) is carried
   across the steps that do not write it. Each early exit (malformed hint, norm too large,
   sampling limit) is matched with the case of the specification that returns `false`.

## What we learned

- **Don't let `simp` run a monadic program.** Unfolding `SolanaM.bind` and simplifying a whole
  `do` block makes each stored value contain the states it was read from, which grows
  exponentially. Rewriting only the head bind (`bind_loadU64`, `bind_storeU64`, `bind_ok`) and
  resolving each load as it appears keeps terms linear.
- **`decide` on `UInt64` literals is slow, and `omega` recurses into heap constants.** Side
  conditions are stated over `Nat` literals (`readU64_view'`), and each `Heap.*` address is
  replaced by its number (`by decide`) before `omega` sees it.
- **Bytes through `toNat`.** Facts about a word's bytes go through its value as a base-256 number
  (`readU64_toNat`, `word_ext`), which `omega` handles, rather than bit-blasting 64 positions.
- **Fixed statements first, then parallel proofs.** With the memory framework and the theorem
  statements fixed, the per-function proofs (sponge model, NTT, decoders, hints, SampleInBall,
  PrepareRow) are independent and were written in parallel by separate agents against those
  statements, then composed. Every one of them held as stated.
- **The model must allow what the program does.** Byte stores into a lane and lane stores of
  eight bytes are both used; the model and lemmas handle both (`lanesOf_writeU8`,
  `lanesOf_writeU64_xor`).
