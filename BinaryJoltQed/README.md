# BinaryJoltQed: a Lean proof of the Binary Jolt PIOP

**This library, written in the proof assistant Lean 4, proves completeness and
round-by-round knowledge soundness of the Binary Jolt polynomial IOP. It also proves
that the per-challenge errors sum to at most a public total on every path of the
protocol.** No proof is left as `sorry`, Lean's placeholder for a missing proof. The
soundness theorem assumes lower bounds on prime counts that Lean does not prove.
Completeness holds up to the probability that one run of Rust's prime sampler aborts.

The headline theorems are about an interactive model with ideal oracles in place of
polynomial commitments. Their notion of a valid run is the Sail model of RISC-V, a
formal specification of the instruction set translated into Lean. They cover one
execution of a public program without advice, in RV64I with the optional add-ons M and
Zicclsm. [Not covered](#not-covered) lists what they exclude.

The Lean protocol is meant to be the interactive protocol behind the Rust verifier at
proof format epoch 1 (`crates/binary-jolt-verifier/src/format.rs::FORMAT_EPOCH`). No
theorem relates the two. Reviewers compare them by reading, and the full comparison is
still outstanding ([Rust correspondence](docs/trust.md#rust-correspondence-and-its-limits)).

## Terms

* **M** is the RISC-V multiply and divide extension. **Zicclsm** permits misaligned
  loads and stores. A **configuration** is the set of enabled add-ons. Its **mask** is a
  bit set: bit 0 is M and bit 1 is Zicclsm. The theorems cover masks 0 to 3.
* A **statement** is the public claim about one execution: the program, the memory
  layout, the inputs, the outputs and a panic bit.
* A **record** is a row of a side table that the prover fills for one instruction that
  needs extra checks. In scope, an M instruction whose destination register is not `x0`
  has a record, and so does a Zicclsm load or store that crosses an eight-byte word.
  Records come in **types**, such as one type per M opcode.
* The **header** of an execution declares the RAM size, the final program counter (PC)
  and one entry per declared record type. An entry gives the type's **capacity**, the
  number of record slots, and its **live count**, the number of records in use.
* A **shape** fixes the public parameters that determine the message schedule: the
  registration (a published set of parameters), the sizes of the tables, the record
  entries of the header and where each table sits in the prover's first message.
* An **admitted instance** of a shape is a statement and a final PC together with Lean
  proofs that they pass the admission conditions at that shape. `Instance` in
  [`Spec/Defs/Instance/Admission.lean`](BinaryJoltQed/Spec/Defs/Instance/Admission.lean)
  lists the conditions. Some shapes have no admitted instance.
* A **sheet** is one bit table of the prover, with one row per cycle. The prover sends
  all sheets as its first message.
* A **capacity policy** is the prover's rule for choosing capacities from the record
  counts of a run. The default rule, the **ladder**, rounds each count to a capacity
  and omits a type with no records. The other kind, a **pinned profile**, fixes a
  capacity for each record type.
* **BitZ** is the integer argument that checks M arithmetic. It works modulo a prime:
  a published prime, or a prime that the protocol samples from a public interval. In a
  **multilevel** BitZ argument the prover commits intermediate partial sums as further
  bit tables and sends them as a second oracle ([BitZ](../docs/book/src/protocol/bitz.md)).
* A shape **reserves** M space when its header declares a positive total M capacity.
  For a shape with an admitted instance, the verifier then runs BitZ first. A header can
  reserve M space even when the run has no M instruction.
* The **relation** `Spec.Epoch1.HaltingSailRun i n` says that Sail, started from the
  initial state that the instance fixes, retires `n` instructions and reaches the
  declared halt. The run stays within the trace bound and the record counts of the
  header, and at the halt the memory holds the public I/O words.

## Theorems and proof status

The theorems are in
[`Piop/Composition/Configured/Epoch1/Proofs/Statements.lean`](BinaryJoltQed/Piop/Composition/Configured/Epoch1/Proofs/Statements.lean).
Each proves a proposition in
[`Piop/Composition/Configured/Epoch1/Statements.lean`](BinaryJoltQed/Piop/Composition/Configured/Epoch1/Statements.lean),
for every shape `s` in scope.

| Theorem | Claim |
| --- | --- |
| `binaryJolt_complete` | Take a halting Sail run, an admitted instance whose header is the one the ladder gives for that run, and sheets that encode the run. With uniformly random challenges, the verifier rejects with probability at most `binaryJoltAbortError s cursor`, the probability that one run of Rust's prime sampler aborts at the lane cursor `cursor` (zero when the shape reserves no M records or its plan fixes the prime). |
| `binaryJolt_rbrKnowledgeSound` | Assume `PublishedPrimeCountBound`. The verifier is round-by-round knowledge sound with error `binaryJoltNodeError s` at each challenge. The witness is a step count `n`. |
| `binaryJolt_pathError_le` | On every path through the protocol, the per-challenge errors sum to at most `binaryJoltError s`, the total of a public error table. |

A fourth theorem, `binaryJolt_policyComplete`, gives completeness for every capacity
policy, with the header that the policy gives. A fifth,
`binaryJolt_abortError_le_of_primeCount`, bounds the completeness error by 0.2555 for
every shape in scope, assuming only `PublishedPrimeCountBound`. Lean proves that a
selected plan that samples its prime leaves room in the work budget for one sampler
attempt, for admitted capacities (`Integer.admittedSelectedPlanAllowanceCovers` with
`Integer.primaryProductsWithin`).

**Soundness.** Fix the transcript before a challenge and draw the challenge fresh and
uniformly at random. The challenge is then
[bad](docs/reader-path.md#8-round-by-round-knowledge-soundness-in-arklib) with
probability at most its error. If the verifier accepts and no challenge was bad, the
extracted step count `n` witnesses a halting Sail run. Sail is deterministic. The
instance and `n` therefore fix the run. Lean gives no bound on the extractor's running
time. The hypothesis `Integer.PublishedPrimeCountBound` states 60 lower bounds on the
number of primes in the intervals that BitZ samples from. Lean does not prove them.

**Path bound.** A path is one branch of the protocol tree. The tree branches only at
public prover messages. The path bound caps the sum of the errors on every path at
`binaryJoltError s`. With soundness, a union bound then gives a knowledge-soundness
error of at most `binaryJoltError s`. Lean does not state that corollary.

**The error is symbolic.** No Lean declaration evaluates `binaryJoltError s` to a number
or bounds it numerically. The theorems therefore prove no bit-security level. The
script `scripts/binary_jolt_composition_bound.py` computes separate Python estimates of
security levels for the non-interactive system. It runs outside the proof, and no check
links its numbers to the Lean total.

## Not covered

* **Advice, committed programs and continuations.** The theorems cover public programs,
  one whole execution and an empty advice tape.
* **Other add-ons.** Configurations with Zbc, Xgf128, Xkeccak or Xbigint are excluded.
  This includes the production configuration, mask 63.
* **Cryptography.** The theorems use ideal oracles. They give no security result for
  the WHIR commitment scheme, Fiat–Shamir or proof-of-work grinding. They make no
  zero-knowledge claim.
* **Proof bytes.** The interactive verifier takes an admitted instance, not proof bytes.
* **Sampling.** The model runs Rust's bounded prime sampler, which can abort, on
  uniformly random raw draws. Completeness therefore has the abort probability of one
  attempt as error. When the projection grind has bits, the Rust prover retries an
  aborted attempt at another nonce. These retries are outside the interactive model.
* **Existence.** No theorem shows that a halting run, or an admitted instance, exists
  for a given program. Completeness is conditional on one.

## Check it yourself

Lake is Lean's build tool. Build the library and run the axiom audit from the
repository root. You need elan, the Lean toolchain installer, and network access.
ArkLib is a Lean library of interactive-proof definitions that this library uses.

```bash
cd BinaryJoltQed
lake exe cache get
lake build @ArkLib/ArkLibLintPlugin:shared
lake build
lake lean CheckAxioms.lean
```

`lake build @ArkLib/ArkLibLintPlugin:shared` builds a plugin that ArkLib's libraries
load. [`CheckAxioms.lean`](CheckAxioms.lean) checks every declaration (named definition
or theorem) of this library. A Lean axiom is a fact assumed without proof. The audit
accepts the three standard axioms: `propext` (equivalent propositions are equal),
`Classical.choice` (the axiom of choice) and `Quot.sound` (related elements have
equal images in the quotient). It fails on `sorryAx`, the axiom behind `sorry`, unless
the proof is listed in [owed-proofs.txt](owed-proofs.txt) or depends on a listed proof.
That list is empty.

To check one theorem, save these lines as `Scratch.lean` in the `BinaryJoltQed` folder
and run `lake lean Scratch.lean` there. `import` loads the library, and `open` lets the
queries use short names.

```lean
import BinaryJoltQed
open BinaryJoltQed.Piop.Composition.Configured.Epoch1
#print axioms binaryJolt_complete
#print axioms binaryJolt_pathError_le
#print axioms binaryJolt_rbrKnowledgeSound
```

Each query should list only the three standard axioms. The list omits hypotheses that a
theorem states explicitly, such as `PublishedPrimeCountBound`.

The [CI workflow](../.github/workflows/binary-jolt-qed.yml) runs the build and the axiom
audit, but not these three queries. It runs both daily and on manual runs. For other
events its `scope` job can skip both, for example for a change to Markdown only.

## Further reading

* [Reader path](docs/reader-path.md): the propositions, term by term.
* [Trust review](docs/trust.md): every assumption and who must make it true, the Sail
  model, the Rust correspondence, the axiom audit and the older epoch-5 modules.
* [MODULES.md](MODULES.md) summarizes every module. The
  [executable verifier](docs/executable-layer.md) is a separate Lean verifier that reads
  proof bytes, with no theorem linking it to the interactive model.
* [Non-interactive audit](docs/noninteractive-audit.md): what a Fiat–Shamir proof needs.
* [Source policy](docs/source-policy.md): the rules every Lean file follows, such as no
  raised heartbeat budget and no disabled linter, and the checks that enforce them.
