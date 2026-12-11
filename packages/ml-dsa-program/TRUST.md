# Trust boundary

What a successful `Verify` means, and what it rests on.

## What is checked

- **Against NIST.** The certified build (`--certify`), deployed on a Surfpool surfnet and on
  devnet, agrees with NIST's verdict on all 15 ML-DSA-44 ACVP vectors of the pure interface:
  3 valid signatures accepted, 12 invalid ones refused with error `1`. Key accounts and buffers
  are created and filled with real transactions.
- **Against the specification.** `MlDsa.Spec` agrees with NIST on all 135 vectors of the three
  parameter sets and three interfaces.
- **By the compiler.** `--certify` checks that lowering, the optimizer (594 steps), register
  allocation and code generation preserve the Lean program's behavior.
- **In the kernel.** Every size the program uses is a literal tied to `MlDsa.ML_DSA_44` by a
  theorem `svm_const` generates (`NAME.toNat_eq`).
- **The program computes the specification, in the kernel.**
  [`ml-dsa-proof`](../ml-dsa-proof/README.md):
  - `processVerify_spec`: for a buffer and a key account the program accepts, a key whose rows
    hold `ExpandA(ρ)` and `NTT(t1 · 2^d)` and whose `tr` is `H(pk, 64)`, and well-formed
    instruction data, `Verify` succeeds exactly when `MlDsa.verify ML_DSA_44` accepts the public
    key, message, signature and context it reads, and otherwise fails with `invalidSignature`.
    It covers every input, not 15 vectors.
  - `prepareRow_spec`: `PrepareRow r` writes exactly row `r` of `ExpandA(ρ)` and `t̂[r]`, sets
    bit `r`, and touches nothing else outside the heap, or fails with `samplingLimit` exactly
    when FIPS 204's Appendix C limit is reached.
  - All depend only on Lean's standard axioms.

## What the proof rests on

The chain from FIPS 204 to the deployed bytes has three links; the middle one is trusted only
for its model of the machine.

1. **FIPS 204 and FIPS 202 to `MlDsa.Spec`:** a line-by-line transcription, checked against
   NIST's 135 ACVP vectors ([source notes](../ml-dsa-spec/source-notes/fips-204.md)). A reviewer
   reads it. The SHAKE in it is this project's own, tested only through the vectors.
2. **`MlDsa.Spec` to the Lean program:** proved, against lean-svm's model of the machine.
   Memory is a byte map; loads and stores read and write it as `SvmState` says; `sol_memset` and
   `sol_memcpy` behave as `sysMemset` and `sysMemcpy` model them. The model does not bound the
   heap: the proof assumes the program's 8,560 heap bytes exist, which they do (Solana maps 32
   KiB).
3. **The Lean program to sBPF:** lean-svm's `--certify` checks lowering, optimization, register
   allocation and code generation, including the zetas table it places in `.rodata` (the proof
   reads it as the pure function `rodataGetU32`). **The front end, from Lean to lean-svm's IR, is trusted.**

The proof also takes as given what lies outside the verification:
- **The account checks:** `UploadBuffer.payload` accepted the buffer and the key account, the
  key account is not a duplicate, and its rows word is set.
- **The instruction data** is well formed, and the signature and message fit in the payload.
- **The memory map:** the buffer, the key account and the instruction data lie past the heap,
  without wrapping. That holds in Solana's memory map, where they start at `0x400000000`.
- **The key account's history:** that its rows were written by `PrepareRow` from the `pk` that
  `InitKey` stored, and nothing else wrote them since. `prepareRow_spec` and the program's
  instruction checks show why (only `InitKey` and `PrepareRow` write a key account, and `InitKey`
  refuses a claimed one), but that argument over a sequence of transactions is not formalized.

## Assumptions

- The runtime matches lean-svm's model: tested on a Surfpool surfnet and on devnet, not proved.
- Each account's creator claims it in the transaction that creates it (see the README).

## Limits

- **Context:** at most 255 bytes, as FIPS 204 requires; the length is one byte.
- **Signature length:** read as `u16`; anything but 2,420 is refused as invalid.
- **Message length:** read as `u32`; the message must fit in the buffer. Hashing costs about
  80 compute units per byte (one Keccak-f[1600], about 10,000 units, per 136 bytes).
- **Compute:** 639,354 to 1,148,469 units on the three valid vectors (messages of 1,268 to 7,872
  bytes), within the 1.4 million per-transaction limit. A message of about 10 KB would exceed
  it; this verifier does not hash the message in a separate transaction.
