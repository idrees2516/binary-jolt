# Formal verification

A Lean development in this repository proves that the Binary Jolt PIOP is complete and
round-by-round knowledge sound. No proof is left as `sorry`, Lean's placeholder for a missing proof
(see [Status](#status)). A proof shape fixes the public parameters of the message schedule, and an
admitted instance is a statement that passes admission at that shape. The results hold for one
execution of a public program without advice, against the Sail model of RISC-V, over ideal
commitments. They cover RV64I, RV64IM, RV64I_Zicclsm and RV64IM_Zicclsm in the protocol of the
current proof format. Advice, zero knowledge, committed programs, continuations and the precompile
families of the production configuration lie outside the scope.

## Scope and structure

The development has two layers. The **semantic layer** relates the committed table to Sail. The
Sail compiler translates the official model, at a pinned commit and configured for Jolt's hart,
into Lean. The **protocol layer** states the prover and verifier together as one oracle reduction
of ArkLib, a Lean library of interactive-proof definitions. The verifier runs a fixed sequence of
interactive checks, most of them sum-check batches. The prover's first message sends the Bits table
as an oracle. The extractor reads that table and returns a step count, even when the verifier
rejects.

A separate executable Lean verifier reads real proof bytes, with a transparent opening of the Bits
table in place of WHIR. No theorem relates its acceptance to the interactive protocol or to the
Rust verifier.

## Headline theorems

Each theorem quantifies over every proof shape whose configuration is one of the four in scope
(masks 0 to 3). Together they formalize the paper's theorem "The PIOP" for a single execution of a
public program without advice.

- **`binaryJolt_complete`** states completeness up to the prime sampler. Under uniformly random
  challenges, the verifier accepts on every honest input except with the probability that one run
  of the prime sampler aborts; that probability is zero when the shape reserves no M records or
  its plan fixes the prime. Such
  an input is the honest encoding of a halting Sail run, for an instance whose header is the one
  that the default capacity rule (the ladder) gives for that run. A companion theorem,
  `binaryJolt_policyComplete`, proves the same for every capacity rule, the ladder or a pinned
  profile of capacities, with the header that the rule gives. No theorem shows that a given
  program has such an input. A further theorem, `binaryJolt_abortError_le`, bounds the
  completeness error by 0.2555 under two premises: the published prime counts (see below), and
  that the plan's work reservation leaves room for one sampler attempt. Lean proves the second
  premise for every selected plan that samples its prime, for the capacities that admission
  accepts, from a bound on the number of prime-field products that the planner prices. So a
  corollary,
  `binaryJolt_abortError_le_of_primeCount`, bounds the completeness error by 0.2555 for every
  shape in scope under the published prime counts alone.
- **`binaryJolt_rbrKnowledgeSound`** states round-by-round knowledge soundness in ArkLib's
  definition, with an error for each challenge. If the verifier accepts and no challenge was bad,
  the extracted step count witnesses a halting run of RISC-V as Sail defines it, not only of the
  paper's step function. The theorem assumes the prime-count floors. The definition places no
  bound on the extractor's running time.
- **`binaryJolt_pathError_le`** states that on every path through the protocol, the challenge
  errors sum to at most the total of the error table. A path fixes the public prover messages, but
  not the challenge values or the oracle contents. The bound holds even when the prover chooses
  its messages adaptively.

The **header** of an instance declares the RAM size, the final PC and the capacity and live count
of each record type. The soundness relation requires a Sail run within the trace bound, from the
initial state that the instance fixes. Every step fetches a listed instruction, retires
successfully and stays inside the RAM window. The run fits the declared record counts and ends at
the halt that the panic flag selects, at the header's final PC. At the halt, every word that the
statement's public I/O mask selects equals the statement's value for it, including zero padding.

## Assumptions

- **Ideal commitments.** The Bits table is an ideal oracle, and the model has no WHIR opening. In a
  multilevel BitZ argument the prover commits intermediate partial sums as further bit tables,
  and sends them as a second ideal oracle ([BitZ](../protocol/bitz.md)). The paper proves the
  opening ([Soundness proofs](proofs.md)).
- **Interactive protocol.** Both theorems draw each challenge uniformly. The Fiat–Shamir
  transformation and grinding lie outside the model.
- **Prime counts.** The soundness theorem and the 0.2555 bound on the completeness error assume
  that each published floor on the number of primes
  in a sampling interval of the M extension is at most the true count. The floors come from an
  explicit prime-counting bound that Lean does not prove.
- **Rust's prime sampler on uniform draws.** The model runs Rust's bounded prime sampler, with its
  work meter, on raw values drawn as one uniform challenge rather than squeezed from the
  transcript. The sampler can abort, which is the completeness error, and it can accept a
  composite with a probability at most \\(2^{-128}\\), for which the error table adds a term. When the
  projection grind has bits, the Rust prover retries an aborted attempt at another nonce; these
  retries lie outside the interactive model.

## Status

Completeness, knowledge soundness and the path bound are fully proved. The list of owed proofs,
that is, proofs left as `sorry`, is empty, and the release check requires it to be empty.

The error total is symbolic. No Lean declaration evaluates it to a number or bounds it numerically.
The development therefore proves no bit-security level.

## Trusted base

A reader who accepts the headline theorems trusts the following:

- **Lean's kernel and its three standard axioms** (`propext`, `Classical.choice` and `Quot.sound`).
  An axiom audit checks the axioms that each declaration of the library depends on. It rejects
  any other axiom. It permits a direct use of `sorryAx`, the axiom behind `sorry`, only in a proof listed in
  `owed-proofs.txt`, and it permits a declaration that depends on `sorryAx` only through listed
  proofs. That list is empty, and a release requires it to be empty. It also rejects declarations
  that compiled code implements, except the constructor indices that Lean generates.
- **The Sail model.** A provenance record names the upstream commit and configuration, and a patch
  list names every departure. Agreement of the patched model with the RISC-V specification is a
  separate review question.
- **Trusted preprocessing.** Someone must supply a source listing that the program table and the
  initial RAM agree with. Lean requires this agreement of every admitted instance. Its finite check
  `checkEpochOne` can establish it against the supplied listing. Rust's verifier does not see the
  listing.
- **The statements.** The relation, the protocol and the error table must say what the reader
  intends. This includes the initial Sail state, which the relation defines from the admitted
  instance.
- **Pinned dependencies.** The build pins Lean, Mathlib, lean-sail, ArkLib, CompPoly, VCVio and
  PolyFun.

## Relation to the Rust verifier

No theorem relates the Rust verifier to the Lean definitions. The Lean protocol is meant as an
interactive model of the Rust verifier. Reviewers compare the two by reading, and the full
comparison is outstanding. Generated tables, fixtures, a run of the executable verifier on Rust
proofs and a check of Rust citations compare selected parts by machine. They show agreement on the
selected inputs, not equivalence.

## In the code

The development lives in the `BinaryJoltQed` directory and builds with Lake, Lean's build tool. Its
headline theorems are in the `Piop.Composition.Configured.Epoch1` namespace, and `CheckAxioms` runs
the axiom audit. The `BinaryJoltQed` README and trust review give the details.
