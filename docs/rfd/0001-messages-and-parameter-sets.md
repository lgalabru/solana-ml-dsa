# RFD 0001: Longer messages, other parameter sets, pre-hash

State: idea
Authors: Ludo Galabru · Started: 2026-12-10

## Problem

The verifier hashes the message to `μ` in the `Verify` transaction, at about 80 compute units
per byte on top of about 545,000 for the rest. Messages beyond about 10 KB do not fit the 1.4
million units of a transaction. It also implements only ML-DSA-44 and the pure interface.

## Sketch

- **`μ` in its own instruction.** FIPS 204 lets `μ` be computed "in a different cryptographic
  module" (Algorithm 8, line 7), and ACVP tests that interface (external μ; the specification
  passes those vectors). A `Digest` instruction could hash the message in the buffer into a slot
  of the buffer over several transactions, and `Verify` read `μ`. The buffer must then forbid
  writes once digesting starts, or `Verify` would vouch for a message the digest did not cover.
- **ML-DSA-65 and ML-DSA-87.** The specification covers them. The program would need its sizes
  from another `Params`, 4-bit `w1` packing, 20-bit `z`, and more rows (6 and 8), each with more
  columns (5 and 7): a row of ML-DSA-87 is seven RejNTTPoly calls, about 580,000 units.
- **HashML-DSA** (Algorithm 5): the message pre-hashed with SHA-256, SHA-512 or SHAKE. SHA-256 is
  a syscall; the others are not.
- **Cheaper Keccak.** About 70 % of a long-message verification is Keccak-f. The lane
  complementing transform removes the 25 complements per round; a syscall for Keccak-f[1600]
  would remove nearly all of it.

## Open questions

- Is a two-transaction verification (`Digest`, then `Verify`) acceptable to callers that compose
  `Verify` with other instructions? Resolved by a caller's requirements.
- How many compute units does the lane complementing transform save under lean-svm's register
  allocator? Resolved by measuring one round.

## Risks

- Every change to the program must keep the equivalence proof, which reasons about each
  instruction it runs.

## What we learned

- 2026-12-10: the 7,872-byte NIST vector costs 1,167,444 units; the fixed part is about 560,000.
- 2026-12-11: with the zetas table in `.rodata` and lean-svm's register-allocation fix, 1,148,469
  units; the fixed part is about 545,000.
