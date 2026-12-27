# Reader path: the BinaryJoltQed theorems, term by term

This page explains the main theorems of BinaryJoltQed to a reader who knows SNARKs,
sum-check and round-by-round soundness but not Lean. It says what is proved, about
which protocol, under which assumptions, and where in the Lean to check each claim.
The [trust review](trust.md) covers what the theorems rely on, and the
[README terms](../README.md#terms) define the project words used here.

The [README](../README.md) states the status and scope. Displayed Lean file paths are
relative to the Lean source folder `BinaryJoltQed/BinaryJoltQed/`, and Rust paths to
the repository root. A name such as `Epoch1.binaryJoltReduction` is a Lean
declaration, that is, a named definition or theorem. The part before the last dot
is its namespace, a prefix that groups names and may be dropped when it is clear.

## 1. Reading the Lean on this page

**The kernel and `sorry`.** Lean's kernel is a small program that checks every proof
against its statement. A proof may use `sorry`, Lean's placeholder for a missing
proof, which the kernel accepts through the axiom `sorryAx`. The command
`#print axioms name` lists the axioms that a theorem depends on
([Check it yourself](../README.md#check-it-yourself)). A theorem is fully proved only
when that list has no `sorryAx`.

Each item below gives one Lean form that the quoted statements use.

* `def Name : Prop := body` defines a proposition called `Name`. It states a claim
  and proves nothing.
* `theorem name : P := proof` proves the proposition `P`. Suppose that
  `#print axioms name` lists only `propext`, `Classical.choice` and `Quot.sound`, the
  three standard axioms. A reader who trusts the kernel and these axioms then needs
  to check only `P` and the definitions it uses. A hypothesis of the theorem appears
  in `P`, not in the axiom list.
* An argument in parentheses, such as `(s : Shape)` or `(primeCount : H)`, is a
  parameter. When its type is data, such as `Shape` or `ℕ`, the statement holds for
  every value. When its type is a proposition, such as `H`, the argument is a
  hypothesis, and the theorem holds whenever `H` holds.
* Braces `{x : T}` mark an implicit argument, which Lean infers from the others.
* `∀ x : T, P x` means that `P x` holds for every `x` of type `T`. `∃ x, P x`
  means that some `x` satisfies `P x`. `A ∧ B` means that both hold.
* `A → B` means that `A` implies `B`. Between types it also denotes functions.
* `fun x => e` is the function that sends `x` to `e`. An underscore `_` names an
  argument that the body ignores.
* A function applied to fewer arguments than it takes waits for the rest. For
  example, `HaltingSailRun i` waits for a step count `n` and then gives the
  proposition `HaltingSailRun i n`.
* `{x | P x}` is the set of all `x` for which `P x` holds.
* `Unit` is the type with exactly one value, `()`. `True` is the proposition that
  always holds.
* `Nonempty T` says that the type `T` has at least one element. Here `T` is a record
  of facts. `Nonempty T` then says that those facts hold for some choice of data.
* `p.1` and `p.2` are the first and second components of a pair `p`. For example,
  `input.1.1` is the first component of the first component.
* `s.configuration` reads the field `configuration` of the structure `s`.
* `some x` is a present value and `none` an absent one.
* `ℕ` is the natural numbers. `Fin k` is the numbers `0, …, k − 1`, `j.val` is the
  number `j` itself, and `Fin.last n` is `n` as an element of `Fin (n + 1)`.
* `ℝ≥0∞` is the nonnegative reals with infinity. `⊤` is infinity.

## 2. The theorems

The library states and proves three guarantees about one interactive protocol per
public shape.

1. **Completeness.** An honest prover with a halting Sail run and the matching
   header makes the verifier accept, under uniformly random challenges, except with
   the probability that one run of Rust's prime sampler aborts.
2. **Round-by-round knowledge soundness.** Each challenge has an error. The witness
   is a step count `n`. If the verifier accepts and no challenge was bad, the
   extracted step count witnesses a halting Sail run. Sail is deterministic, and the
   instance and `n` fix the whole run.
3. **The path bound.** On every path through the protocol, the per-challenge errors
   sum to at most one public number, `binaryJoltError s`.

The theorems are in
[`Piop/Composition/Configured/Epoch1/Proofs/Statements.lean`](../BinaryJoltQed/Piop/Composition/Configured/Epoch1/Proofs/Statements.lean).

```lean
theorem binaryJolt_complete : Configured.Epoch1.BinaryJoltComplete
theorem binaryJolt_policyComplete : Configured.Epoch1.BinaryJoltPolicyComplete
theorem binaryJolt_rbrKnowledgeSound (primeCount : Integer.PublishedPrimeCountBound) :
    Configured.Epoch1.BinaryJoltRbrKnowledgeSound
theorem binaryJolt_pathError_le : Configured.Epoch1.BinaryJoltPathErrorLe
theorem binaryJolt_abortError_le : Configured.Epoch1.BinaryJoltAbortErrorLe
```

Each theorem proves the proposition after its colon. For example,
`binaryJolt_complete` proves `BinaryJoltComplete`. To check what is claimed, read
the propositions and the definitions they use.

## 3. The propositions

The configured propositions are in
[`Piop/Composition/Configured/Epoch1/Statements.lean`](../BinaryJoltQed/Piop/Composition/Configured/Epoch1/Statements.lean).
This is the soundness proposition.

```lean
def BinaryJoltRbrKnowledgeSound : Prop :=
  ∀ s : Shape, s.configuration.InScope = true →
    Composition.Epoch1.BinaryJoltRbrKnowledgeSoundAt s
```

It refers to a definition for one shape in
[`Piop/Composition/Epoch1/Statements.lean`](../BinaryJoltQed/Piop/Composition/Epoch1/Statements.lean).

```lean
def BinaryJoltRbrKnowledgeSoundAt (s : Shape) : Prop :=
  ∀ cursor : Integer.LaneCursor,
    (Epoch1.binaryJoltReduction s cursor).verifier.rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True)
      (Epoch1.binaryJoltNodeError s)
```

* `s : Shape` is the public shape. It fixes everything that determines the message
  schedule ([section 4](#4-the-public-input-shapes-and-instances)). The statement
  holds for every shape in scope.
* `s.configuration.InScope = true` restricts the instruction set to RV64I with the
  optional add-ons M and Zicclsm
  ([`Spec/Defs/Domain.lean`](../BinaryJoltQed/Spec/Defs/Domain.lean)). `InScope` is a
  Boolean check, and `= true` asserts that it passes.
* `binaryJoltReduction s cursor` is the protocol: the honest prover paired with the
  verifier ([section 6](#6-the-protocol)). `.verifier` takes the verifier alone.
  `cursor` is the transcript's lane cursor where the prime phase starts. Rust's prime
  sampler charges each raw draw from it. The messages, the challenges and the node
  errors do not depend on it; the completeness error does.
* `.rbrKnowledgeSoundness relIn relOut ε` is round-by-round knowledge soundness as
  defined in ArkLib, a Lean library of interactive-proof definitions
  ([section 8](#8-round-by-round-knowledge-soundness-in-arklib)).
* The input relation is `fun input => HaltingSailRun input.1`. The input is a pair
  of the public instance and an empty oracle bundle. `input.1` is the instance, and
  `HaltingSailRun input.1` waits for the witness, a natural number `n`. The relation
  holds when Sail runs the public program for `n` steps and halts as the instance
  declares ([section 5](#5-the-relation-a-halting-sail-run)).
* The output relation `fun _ _ _ (_ : Unit) => True` ignores its four arguments and
  accepts every output. The protocol has no output statement. A valid output just
  means that the verifier accepts.
* `binaryJoltNodeError s` gives the error of each challenge ([section 7](#7-the-errors)).

This is the completeness proposition.

```lean
def BinaryJoltComplete : Prop :=
  ∀ s : Shape, s.configuration.InScope = true → ∀ cursor : Integer.LaneCursor,
    (Composition.Epoch1.binaryJoltReduction s cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩)
      {input | Nonempty (Composition.Epoch1.HonestProverInput input.1.1 input.2)} Set.univ
      (Composition.Epoch1.binaryJoltAbortError s cursor)
```

* `.ofStateless ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩` answers each
  challenge of the protocol with a fresh uniform value from its set. Completeness
  holds for these uniformly random challenges, not for every choice of challenges:
  when the shape's plan samples its prime, the verifier draws raw values for Rust's prime
  sampler as one challenge, and some raw values make the sampler abort.
* An input here is a pair of the public part and the prover's sheets. `input.1.1` is
  the instance and `input.2` is the sheets.
* The input set contains the inputs for which `HonestProverInput` holds. Its fields
  are in
  [`Piop/Composition/Defs/Epoch1/Honest.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Honest.lean).
  There is a step count with a halting Sail run (`run`). The instance's header is the
  one that the ladder computes from that run (`header`). The trace exponent of the
  sheets is the shape's (`traceExponent`). The sheets are the honest encoding of the
  run at the instance's placement (`table`).
* The statement says nothing about a shape for which this set is empty.
* `Set.univ` is the trivial output relation, and `binaryJoltAbortError s cursor` is the
  completeness error
  ([`Piop/Composition/Defs/Epoch1/Error.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)).
  It is zero when the shape reserves no M records or its plan fixes the prime. Otherwise
  it is the largest
  probability, over the instances of the shape, that one run of the sampler aborts.
  `BinaryJoltPrimeCountAbortErrorLe` bounds it by 0.2555 under
  `PublishedPrimeCountBound` alone. Lean proves that a selected plan that samples its
  prime leaves room in the work budget for one attempt, for admitted capacities
  (`Integer.admittedSelectedPlanAllowanceCovers` with `Integer.primaryProductsWithin`).
  When the projection grind has bits, the Rust prover retries an aborted
  attempt at another nonce. These retries are outside the interactive model.

`BinaryJoltPolicyComplete` quantifies over every capacity policy `p`. A policy is
either the ladder `.ladder` or a pinned profile, which fixes a capacity for each record
type ([`Spec/Defs/HonestHeader/Epoch1.lean`](../BinaryJoltQed/Spec/Defs/HonestHeader/Epoch1.lean)).
Its input set is `Policy.Input p`, which asks for a run, the header that `p` gives
(`IndexedHonest.header` in
[`Spec/Defs/Instance/Declaration.lean`](../BinaryJoltQed/Spec/Defs/Instance/Declaration.lean))
and an honest encoding.

`Policy.input_of_run` and `honestProverInput_of_run` in
[`Piop/Composition/Proofs/Honest/Epoch1/Encoding.lean`](../BinaryJoltQed/Piop/Composition/Proofs/Honest/Epoch1/Encoding.lean)
build the honest input `encodeSheets i n` from `HaltingSailRun i n` and a matching
header. No theorem shows that such a run or an admitted instance exists for a given
program.

This is the path bound.

```lean
def BinaryJoltPathErrorLe : Prop :=
  ∀ s : Shape, s.configuration.InScope = true →
    ∀ path : Path (binaryJoltProtocolSpec s),
      ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
        Composition.Epoch1.binaryJoltNodeError s node ≤ Composition.Epoch1.binaryJoltError s
```

A `Path` is one complete branch of the protocol tree. The tree branches only at
public prover messages: the value of such a message selects the rest of the
protocol. A challenge or an oracle message has a single continuation. A path
therefore fixes the public messages, but neither the challenge values nor the oracle
contents. A public message can also end the protocol early, when the verifier
rejects it. `challengeNodesOn oracleRoles` collects the challenges on a path.

## 4. The public input: shapes and instances

A `Shape` ([`Spec/Defs/Instance/Epoch1.lean`](../BinaryJoltQed/Spec/Defs/Instance/Epoch1.lean))
holds the public parameters that fix the protocol tree.

* `registration`: a published set of parameters. It gives the configuration, the hash
  suite, the commitment parameters, the allowed sizes and resource caps.
* `logT`, `logKRam` and `logKBytecode`: the trace, RAM and program-table exponents.
* `records`: the record entries, each with a record type, a capacity and an optional
  live count. For an admitted instance, every entry carries its live count. A type
  without an entry has capacity and live count zero.
* `placement`: where each table and record type sits in the sheets.

The **header** of an instance is the shape's RAM exponent and record entries together
with the instance's final PC (`Shape.header`). `Shape.Sheets` is the type of the
prover's first message. A **sheet** is one bit table with `2^logT` rows of 256 bits,
one row per cycle.

The capacity policy decides the entries. The ladder omits a type with no records. A
pinned profile keeps its capacity even with no records.
So a shape can enable M, declare a positive M capacity, and still have no live M
record.

An `Instance s` ([`Spec/Defs/Instance/Admission.lean`](../BinaryJoltQed/Spec/Defs/Instance/Admission.lean))
is a public statement at shape `s`. It carries the statement, the final PC, the
admitted base (initial memory, inputs, outputs and protected words, which the run
may not change) and the program source, with proofs of the admission conditions.
The [trust review](trust.md#public-inputs-and-explicit-assumptions) lists every
condition and marks the one that trusted preprocessing must establish. The instance
type contains only single proofs of public programs. It therefore excludes
continuations and committed programs.

## 5. The relation: a halting Sail run

`HaltingSailRun i n` (in `Spec/Defs/Instance/Admission.lean`) unfolds, that is,
expands by its definition, to `PublicRun` in
[`Spec/Defs/Relation/PublicRun.lean`](../BinaryJoltQed/Spec/Defs/Relation/PublicRun.lean).

```lean
def PublicRun {cfg : Bytecode.Configuration} {t : ℕ}
    (h : Header cfg t) (b : BaseAdmitted cfg) (src : Program) (n : ℕ) : Prop :=
  n ≤ 2 ^ t ∧ ∃ st : Fin (n + 1) → SailState,
    st 0 = initial b ∧
    Machine.Run.AdmissibleSailRun src (ramImage b) (ramWindow cfg b)
      b.pub b.statement.panic (ProtectedWord b.protectedWords) n st ∧
    FitsCapacity h (selectedPlan h.integerCapacity) src st ∧
    (∀ j : Fin (n + 1), WholeRun.sailRun j.val (initial b) = .ok () (st j)) ∧
    sailPc (st (Fin.last n)) = some h.finalPc.toBitVec
```

`.ok () x` is a successful Sail result with final state `x`, and `st (Fin.last n)` is
the last state. In words, there are `n + 1` Sail states with these properties.

* The run fits the trace: `n ≤ 2^t`.
* State 0 is the initial state that the instance fixes: the entry PC, zero
  registers, empty advice, the host-target interface (HTIF) for console and exit
  disabled, and the admitted initial memory (`initial`). `AdmissibleSailRun` also
  requires that it represent the initial state of the project's own RV64IM model
  (`Represents`). For an admitted instance this is proved, not assumed
  ([trust review](trust.md#sail-and-the-start-of-execution)).
* State `j` is what Sail reaches after `j` steps from the initial state
  (`WholeRun.sailRun`, which repeats Sail's own step function).
* `AdmissibleSailRun` ([`Machine/Run/Defs.lean`](../BinaryJoltQed/Machine/Run/Defs.lean))
  adds the conditions of a Jolt run. Each fetch reads an aligned instruction of the
  program listing, and each data access lies inside the RAM window. Protected words
  keep their values. The run halts at the halt instruction that the panic flag
  selects. In the final memory, every word that the statement's public I/O mask
  selects matches the statement, including zero padding (`SailOutputsMatch`).
* `FitsCapacity` ([`Spec/Defs/Relation/Epoch1.lean`](../BinaryJoltQed/Spec/Defs/Relation/Epoch1.lean))
  requires that, for each record type, the number of steps of that type is at most
  the header's live count. The [README](../README.md#terms) says which steps need a
  record. When the header's M capacities select a BitZ plan with `2^logSlots` slots,
  at most that many steps may run an M instruction whose destination is not `x0`.
* The final PC is the one in the header.

The relation reads the program listing, the RAM window, the protected words, the
header's counts and final PC, and the slot count of the BitZ plan. It reads none of the
prover's sheets and no sum-check identity.

## 6. The protocol

`binaryJoltReduction s cursor` in
[`Piop/Composition/Defs/Epoch1/Protocol.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Protocol.lean)
pairs the honest prover with the verifier as one ArkLib oracle reduction. The prover
first sends every sheet as one oracle message. The shape's placement selects one of two
branches before any interaction. If the header reserves M records, the verifier first
runs BitZ. When the BitZ plan samples its prime, the verifier draws the raw values of
Rust's sampler as one challenge and runs the sampler on them, metered from `cursor`. On both branches it then runs the same remaining batches, most of them
sum-checks.
The module docstring of that file names them. The
[event comparison](arklib-model/epoch1-events.md) sets the Rust verifier's order of
messages, challenges and checks beside the Lean order, stage by stage. For most stages
the Lean order is that of the protocol moves. For four parts it is the order of the
error ledger's replay schedule: most of the BitZ front, the sparse prologue, the
crossing exchange and router slots, and the router cycles. The page lists the differences it found, including
one in the position of a check. It is a manual reading
([trust review](trust.md#rust-correspondence-and-its-limits)).

## 7. The errors

`binaryJoltNodeError s` assigns an error to each challenge of the protocol, and
`binaryJoltError s` in
[`Piop/Composition/Defs/Epoch1/Error.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)
is the sum of the epoch-1 table (`ledgerError` in
[`Piop/Ledger/Defs/Epoch1/Prices.lean`](../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Prices.lean)).
[`Piop/Ledger/Defs.lean`](../BinaryJoltQed/Piop/Ledger/Defs.lean) gives the shared price
formulas. It also defines another `binaryJoltError`, which the epoch-1 statements do
not mention. The Rust verifier sets the grinding bits of each squeeze phase from a
separate loss rule (`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`). No
theorem relates that rule to the Lean total, and Rust does not compute that total
([trust review](trust.md#rust-correspondence-and-its-limits)). Each error is a charge
that can exceed the true probability of a bad challenge. No Lean declaration evaluates
the total to a number ([README](../README.md#theorems-and-proof-status)).

## 8. Round-by-round knowledge soundness in ArkLib

[`OracleVerifier.rbrKnowledgeSoundness`](https://github.com/Verified-zkEVM/ArkLib/blob/deda46959a269473aa40b40a587028b86041a274/ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L868-L881)
is defined in ArkLib at the pinned commit. It fixes fresh uniform challenges and
reduces to a general definition whose
[bad-challenge condition](https://github.com/Verified-zkEVM/ArkLib/blob/deda46959a269473aa40b40a587028b86041a274/ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean#L241-L264)
is summarized below. It asks for a knowledge state function `F`. `F` gives each partial
transcript and candidate witness a truth value. Three maps carry witnesses backward.
`extractLeaf` turns an output witness at a full transcript into a witness there.
`extractStep` carries a witness after a move back to a witness before it.
`extractRoot` tries to turn a witness at the root into an input witness, and may
fail. The extractor of this development always returns a step count. That count
need not witness a run when the verifier rejects.

* **Start.** If `F` is true on the empty transcript at some witness, `extractRoot`
  succeeds there and returns a witness of the input relation.
* **Prover moves.** If `F` is true after a prover message at witness `w`, it is
  true before the message at `extractStep w`.
* **End.** If the verifier accepts a full transcript, `F` is true there for the
  witness that `extractLeaf` gives.
* **Challenges.** Fix a transcript prefix that ends before a challenge. Call a fresh
  challenge *bad* if some witness `w` makes `F` true after it, while `F` is false
  before it at `extractStep w`. Given the prefix, the probability of a bad challenge
  is at most the error of that challenge.

Follow these rules backward from an accepting transcript. If no challenge on the
transcript was bad, `F` is true at the root, and extraction succeeds. So an
accepting run whose extraction fails must pass a bad challenge. Each challenge's
risk is bounded given its prefix, and a prover may choose later messages after
seeing earlier challenges. The probability that some challenge is bad is therefore
at most the expected sum of the errors along the path that the run follows. The
path bound caps that sum on every path. Lean does not state this corollary.

This is a variant of Definition 4.2 of Bünz, Chiesa, Fenzi and Wang,
[Linear-Time Accumulation Schemes](https://eprint.iacr.org/2025/753.pdf#page=28)
(2025). The ArkLib docstring lists the differences. The conditions at the start and the end are
implications, not equivalences. There is no proximity parameter, and there is no
bound on the extractor's running time.

[Completeness](https://github.com/Verified-zkEVM/ArkLib/blob/deda46959a269473aa40b40a587028b86041a274/ArkLib/Interactive/Security/Completeness.lean#L66-L87)
asks, for every pair in the input relation, that with probability at least `1 - ε`
the verifier accepts, the prover and verifier agree on the output statement, and the
output pair is in the output relation. Here both outputs are trivial. The
condition therefore reduces to acceptance.

## 9. The structure of the soundness proof

[`Piop/Composition/Epoch1/Proofs/Sound.lean`](../BinaryJoltQed/Piop/Composition/Epoch1/Proofs/Sound.lean)
proves `Soundness.rbrKnowledgeSound` for one shape, and `binaryJolt_rbrKnowledgeSound`
applies it to every shape in scope. The module docstring describes the proof. The shape
selects a branch. On each branch, a certificate proves round-by-round soundness after
the sheet message, for the sheet identities of `SheetExtraction.identitiesRelation`.
A certificate bounds, for one input, the chance that each later challenge is bad. If
the sheets violate the identities, an accepting run must pass a bad challenge.
[`SheetExtraction.extract_run`](../BinaryJoltQed/Piop/Composition/Proofs/Reduction/SheetExtraction.lean)
reads a step count from the sheets. When the identities hold, it witnesses a halting
Sail run.

## 10. Completeness and the path bound

`binaryJolt_complete` calls `Completeness.complete` in
[`Piop/Composition/Epoch1/Proofs/Complete.lean`](../BinaryJoltQed/Piop/Composition/Epoch1/Proofs/Complete.lean).
It combines one completeness result for each branch.

* [`Piop/Composition/Proofs/Honest/Epoch1/Live/Complete.lean`](../BinaryJoltQed/Piop/Composition/Proofs/Honest/Epoch1/Live/Complete.lean)
  covers shapes without an M reservation.
* [`Piop/Composition/Proofs/Honest/Epoch1/Reserved/Complete.lean`](../BinaryJoltQed/Piop/Composition/Proofs/Honest/Epoch1/Reserved/Complete.lean)
  covers shapes with one.

`binaryJolt_pathError_le` comes from
[`Piop/Composition/Epoch1/Path.lean`](../BinaryJoltQed/Piop/Composition/Epoch1/Path.lean),
which joins the branch bounds in
[`Piop/Composition/Epoch1/Path/`](../BinaryJoltQed/Piop/Composition/Epoch1/Path/).

## 11. Further reading

* [Trust review](trust.md): the axioms, the Sail model, the correspondence with Rust
  and the prime-count hypothesis.
* [Event comparison](arklib-model/epoch1-events.md): a stage-by-stage comparison of the
  Rust verifier's event order with the Lean protocol for most stages, and with the error
  ledger's replay schedule for four parts. It gives selected counts and ledger charges.
  It lists the differences it found, in check position and in a presence condition, and
  the points it leaves open.
* [Module index](../MODULES.md): a summary of every module.
* [Book chapter on formal verification](../../docs/book/src/security/formal-verification.md):
  how the theorems fit the security argument of Binary Jolt.
