# Challenge errors

This page describes the earlier error table of the epoch-5 protocol. For the epoch-1
theorems, read [the errors](../reader-path.md#7-the-errors) in the reader path.

Start with [`binaryJoltError`](../../BinaryJoltQed/Piop/Ledger/Defs.lean).
A phase groups challenges that share one error bound. The ledger lists the phases
in verifier order. `pathError` sums their bounds. The epoch-5 path theorem was removed
with the epoch-5 composition theorems. The epoch-1
[path theorem](../../BinaryJoltQed/Piop/Composition/Epoch1/Proofs/Statements.lean)
uses each charged position at most once, even if the prover chooses later messages
after seeing earlier draws.

## Base case

[`ledger_eq_base`](../../BinaryJoltQed/Piop/Ledger/Proofs/Statements.lean) requires
no BitZ plan, no integer placement, no occupied crossing families and no growth
beyond the native sheets. Let `t`, `a` and `b` denote the base-two logarithms
of the cycle count, RAM word count and bytecode row count. Let `D` be
`BaseParameters.reduceDegree`. Divide each entry in the last two columns by
2¹²⁸ to get its contribution. A product gives the number of rounds times their degree.

| Batch | Before the rounds | Rounds |
| --- | --- | --- |
| `spartan.outer` | (6 + t) + 1 | (6 + t) × 3 |
| `router/slots` | 1 + 1 | 17 × 2 |
| `router/cycles` | 1 | t × 5 |
| `memory.read` | a + 1 + 1 | (a + t) × 3 |
| `memory.value` | 1 + 1 | t × 4 |
| `memory.bytecode` | 1 + 1 | b × 2 |
| `reduce/cycles` | 1 + 1 | t × D |

For example, `memoryReadDraws` groups the output point and the register coefficients
in one challenge with numerator `a`. Protection and batching each add one.
The ideal base opening adds no challenge. Adding the rows gives
`(70 + (16 + D)t + 4a + 2b) / 2^128`, the identity in
[`BasePathErrorEq`](../../BinaryJoltQed/Piop/Ledger/Statements.lean).

## Configured case

Use `ScheduleInputs.ofShape` and `ledger` for mask 3. Follow `arithmeticPhases`,
`exponentPhases` and `coveragePhases` for M, and `straddleReads` for the
[port checks](mask3-ports.md). A batch can combine several checks in the same
rounds. `hostedDegrees` aligns their final rounds and takes the largest active
degree in each round. With one reserved M rank, the record check has zero
rounds of its own. Its final value still enters `memory.bytecode` with the
idle factor.

[`phaseAt`](../../BinaryJoltQed/Piop/Composition/Defs/Error.lean) gives a deterministic
challenge zero error. Other draws use the corresponding `Price.error`.
For the sampled prime, divide the bound on the number of bad primes by the
published count floor. The ledger adds 2⁻¹²⁸ for the chance that Rust's sampler
accepts a composite candidate (`drawPrime_composite_le` in
[`Sampler.lean`](../../BinaryJoltQed/Piop/Integer/Proofs/Sampler.lean)). The ideal
sampler, which returns only primes, needs no such term; check
[`ideal_prime_sample_le`](../../BinaryJoltQed/Piop/Ledger/Proofs/Statements.lean)
and the [prime hypothesis](../trust.md#public-inputs-and-explicit-assumptions).
The ledger gives no bound on WHIR openings or Fiat–Shamir security.
