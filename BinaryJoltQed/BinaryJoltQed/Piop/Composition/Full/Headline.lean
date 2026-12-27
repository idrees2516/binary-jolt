import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly
import BinaryJoltQed.Piop.Composition.Full.Defs.Typing
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Defs
import BinaryJoltQed.Piop.Composition.Full.Interface.Support
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Proofs.Typing
import BinaryJoltQed.Piop.Composition.Full.Proofs.WitnessExtraction
import BinaryJoltQed.Spec.Full.Epoch1.Release
import BinaryJoltQed.Spec.Full.Epoch1.SlotSpans

/-!
# The top statements of the full configuration

The full configuration covers all 64 add-on masks, public and committed programs, and advice.
This file states what its proof will give, as three named propositions. It proves none of them.

* `FullComplete`: at a header Rust selects, the honest prover always convinces the verifier.
  This perfect form is the case of error zero. In the intended verifier the honest run can
  abort where the integer front samples its prime, and the target there is `FullCompleteUpTo`
  (`CompleteWithAbort.lean`); parts that sample nothing, such as the degenerate parts below, can
  meet the perfect form.
* `FullRbrKnowledgeSound`: the verifier is round-by-round knowledge sound for `FullRelation`.
* `FullPathErrorLe`: on every path the challenge errors sum to at most the ledger total.

Among values of the parts that run the intended verifier, the statements are proved for one so far:
today's protocol `plainParts projectedMap` at `SupportFlags.plain` (`Instances/Plain/`). Other
values satisfy them only logically: the parts with no challenge in `Examples/Degenerate.lean` decide
the relation in the closing script and meet all three, also `FullComplete` with no abort, at every
support, including all flags. They model no Rust verifier. Soundness assumes the published
prime-count bound (`placementMirrors_fullRbrKnowledgeSound`), and completeness holds up to the
epoch-1 abort error (`placementMirrors_completeUpTo`). No value of the parts for the full
configuration is assembled yet.

They have the shape of the epoch-1 statements in `Configured/Epoch1/Statements.lean`. The
protocol is the witness message, then the scheduled verifier `Schedule.fullRemaining`.

## What the statements fix

* The relation is `FullRelation fullTyping s`. For a committed program it is conditional: a
  table that encodes no program is satisfied by every witness.
* Completeness starts from `HonestRun`. For a committed program it names an encoded program
  and its halting run.
* A committed table lives only in the input oracle data, `programBundle s`.
* The extracted witness is the step count and the advice bytes.
* Each challenge takes its error from the full ledger, by position on the wire. A challenge that
  Rust draws as several consecutive ledger rows takes the sum of their errors (`wireSpan`).
* A proof covers the shapes that `SupportedShape support` allows. The final theorem takes
  `SupportFlags.all`, which allows every shape.
* Each statement covers only shapes on which Rust's production verifier runs: header admission
  at the mirrors, the plan checks of `PinnedArithmetic::from_layout`
  (`Shape.PlanLayoutAdmitted mirrors slotSpanLogBits`), and release admission of the
  registration (`Shape.ReleaseAdmitted mirrors`): the soundness certificate covers the row.

## What the statements take as parameters

No module defines the host batches, the extension stages, the routes or the honest sheets of a
full shape yet, nor the ledger dimensions that `Shape.ledgerInputs` leaves as parameters.
`FullProtocolParts` collects them. The rest of the ledger is computed from the shape. Each
field says what it must be. The statements hold for the parts that later modules supply.

## Main definitions

* `FullProtocolParts`: the parts of the full protocol that no module defines yet.
* `FullProtocolParts.spec`, `verifier`, `prover`, `reduction`: the full protocol.
* `FullProtocolParts.spanNodeError`, `nodeError`, `total`: the error of each challenge at a span
  map of the wire, at the parts' span map, and the ledger total.
* `FullProtocolParts.FullSpanPathErrorLe`: the path bound at span maps of the wire.
* `FullComplete`, `FullRbrKnowledgeSound`, `FullPathErrorLe`: the three top statements.

## Main results

* `FullProtocolParts.total_of_plain`: at a plain shape the ledger total is today's.
* `FullProtocolParts.relation_and_total_shapeOf`: at today's shapes the relation and the ledger
  total are the epoch-1 ones, for any parts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor.FreeM
open Spec.Full.Epoch1 (Shape LedgerInputParts slotSpanLogBits)
open Schedule (HostBatches Extensions fullWire fullRemaining)

/-- **The parts of the full protocol that no module defines yet.** The top statements hold for
the parts that later modules supply. Each field says what it must be. The record is a scaffold
for one value built from Rust's stages. On their own the top statements do not pin the verifier:
parts with no challenge satisfy all three (`degenerateParts_rbrKnowledgeSound`,
`degenerateParts_pathErrorLe` and `degenerateParts_complete`). Read them at a named value, such
as `plainParts`, or for parts that meet `FullProtocolParts.Hosted` (`Hosted.lean`).

Read the fields in four groups.
* The prover's hidden choices: `Route`, `defaultRoute` and `honestRoute`.
* The stages of the verifier: `Carried`, `batches` and `extensions`. They feed the stage table
  `Schedule.fullRemaining`, whose order is Rust's. With them comes the number of ledger rows that
  each challenge takes, `wireSpan`.
* The honest sheets: `sheets`.
* The ledger dimensions that no Lean layer computes from the shape: `ledgerParts`.

The laws that tie the parts together are not fields. They are proof obligations: the route
changes no public step, and the ledger prices every challenge of the wire.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure FullProtocolParts where
  /-- The prover's choices that the verifier does not see, such as record pointers. The spine
  supplies them. -/
  Route : Shape → Type
  /-- The route at which the verifier runs. It must change no public step of the verifier. -/
  defaultRoute : (s : Shape) → Route s
  /-- The route of the honest prover, read from the relation input and the witness. -/
  honestRoute : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → Route s
  /-- The value that each stage hands to the next. -/
  Carried : Shape → Type
  /-- The host batches: `spartan.outer`, the router, memory and the openings. Each must be the
  epoch-1 batch with the add-ons' typed slots filled in. The spine supplies them. -/
  batches : (s : Shape) →
    HostBatches (Route s × PublicStatement s) (committedBundle s) (Carried s)
  /-- The extension stages: Xkeccak, Xbigint, the binary products, the committed image and the
  advice. Each must be the stage that Rust runs there. The add-ons supply them. -/
  extensions : (s : Shape) →
    Extensions (Route s × PublicStatement s) (committedBundle s) (Carried s)
  /-- **The number of ledger rows that each challenge of the wire takes.** It must be Rust's: the
  member coefficients of the cycle reduction take the native row and one row per family group
  with a claim, since Rust draws them with no prover message between them, and every other
  priced challenge takes one row (`unitSpan`). The node error grows only at such a joint draw.
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
  draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131` (the family
  draws) -/
  wireSpan : (s : Shape) → SpanMap (fullWire s.derivedFacts s (batches s) (extensions s))
  /-- The honest trace sheets of a halting run. They must encode the run's records in the
  placement of the shape. The prover supplies them. -/
  sheets : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s
  /-- The ledger dimensions that no Lean layer computes from the shape yet. The ledger reads
  `s.ledgerInputs (ledgerParts s)`, so the shape fixes the BitZ front, the Keccak partitions'
  exponents and mirror counts, the routed Keccak claims, the Xbigint classes and their
  exponents, and the advice opening. The parts must be the values that Rust computes:
  * each Keccak partition's early members and port family:
    `crates/binary-jolt-verifier/src/statement/keccak.rs::KeccakPortFamily::place_selected`;
  * the Keccak port families' claims:
    `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::join`;
  * each Xbigint class's certificate groups, members and port family:
    `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::append_record_geometry`,
    `statement/bigint/ports.rs::FamilyDescriptor::place_bigint_ports`;
  * the native Xbigint endpoints:
    `crates/binary-jolt-verifier/src/bitz/sparse.rs::planned_native_sources`;
  * the Xbigint increment and family claims, which the cycle reduction appends:
    `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::join`.
  -/
  ledgerParts : Shape → LedgerInputParts

namespace FullProtocolParts

variable (P : FullProtocolParts) (s : Shape)

/-- **The wire after the witness message**: the stage table at the shape's derived facts. -/
abbrev wire : OracleProtocolSpec :=
  fullWire s.derivedFacts s (P.batches s) (P.extensions s)

/-- **The messages and challenges of the full protocol**: the witness message, then the wire. -/
abbrev spec : OracleProtocolSpec :=
  withMessageSpec s (P.wire s)

/-- **The full verifier after the witness message**, at the route `r`. It runs the stage table on
the committed data: the input oracle and the message. -/
abbrev remainingAt (r : P.Route s) :
    AfterMessage (PublicStatement s) (programBundle s) s (P.wire s) :=
  fun i => fullRemaining s.derivedFacts s (P.batches s) (P.extensions s) (r, i)

/-- **The full verifier.** The prover sends the trace sheets and the advice table as one message.
The verifier then runs the stage table at the default route.

Read the script's input as the public statement with the program's input oracle. A committed
table is that oracle's data. The script's witness is the message.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def verifier :
    Choreo.OracleScript (PublicStatement s) (programBundle s) Unit .empty (P.spec s)
      (WitnessMessage s) Unit :=
  withMessage (P.remainingAt s (P.defaultRoute s))

/-- **The honest full prover.** On the statement `i`, the input oracle data `d` and the witness
`w`, it sends the honest sheets and the advice table of the bytes `w.2`. It then follows the
honest strategy of the verifier at the honest route.
`crates/binary-jolt-prover/src/prover.rs::prove` -/
def prover :
    OracleProver (P.spec s) (PublicStatement s) (programBundle s)
      (Spec.Full.Epoch1.Witness s) Unit .empty Unit :=
  fun i d w =>
    Choreo.oracleProver (withMessage (P.remainingAt s (P.honestRoute s (i, d) w))) i d
      (honestMessage s (P.sheets s (i, d) w) w.2)

/-- **The full oracle reduction.** It pairs the honest prover with the oracle verifier of the
full verifier. The verifier sees no witness.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def reduction :
    OracleReduction (P.spec s) (PublicStatement s) (programBundle s)
      (Spec.Full.Epoch1.Witness s) Unit .empty Unit where
  prover := P.prover s
  verifier := Choreo.oracleVerifier (P.verifier s)

/-- **The full ledger of the shape**, in transcript order, at the ledger inputs that the shape
and the parts fix (`Shape.ledgerInputs`).
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
abbrev ledger : Ledger.Full.FullShape :=
  s.ledgerShape (s.ledgerInputs (P.ledgerParts s))

/-- **The error of each challenge of the full protocol at a span map of the wire.** The witness
message draws nothing. A later challenge takes the errors of its run of ledger nodes.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def spanNodeError (w : SpanMap (P.wire s)) : ChallengeNode oracleRoles (P.spec s) → ENNReal :=
  withMessageError s (spanLedgerError (P.ledger s).schedule (P.wire s) w)

/-- **The error of each challenge of the full protocol.** The witness message draws nothing. A
later challenge takes the errors of its run of ledger nodes at the parts' span map: one node,
except at a joint draw such as the member coefficients of the cycle reduction.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317` (the joint draw) -/
def nodeError : ChallengeNode oracleRoles (P.spec s) → ENNReal :=
  P.spanNodeError s (P.wireSpan s)

/-- **The ledger total of the shape**: the sum of the errors of every ledger node. It is the
mathematical budget of a path through the protocol.

Rust does not set grinding from this sum. It computes a loss and a grinding for each phase of
the ledger. The total is what those phases bound together on one path.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def total : ENNReal :=
  (P.ledger s).ledgerError

end FullProtocolParts

/-- **Completeness of the full protocol.** For every supported shape whose header Rust selects,
the honest prover succeeds with probability one on every honest input.

Read the statement as ArkLib completeness with error zero for every stateful challenge oracle.
The shape must pass `Shape.PlanLayoutAdmitted mirrors slotSpanLogBits` and
`Shape.ReleaseAdmitted mirrors`. An input is the
statement, the input oracle data and the witness. It is honest when `HonestRun` holds at the
semantic instance of the statement and the data. For a public program, that is a halting run of
the program. For a committed table, it names a program that the table encodes and its halting
run. In both cases each declared live count is the run's count. `Set.univ` imposes no condition
on the output.

Why `HonestRun` and not the relation: for a committed table the relation holds when the table
encodes no program. No prover can run such a table. The relation also lets a run use fewer
records than declared, and the coverage check rejects that.

Why `PlanLayoutAdmitted`: the statement's admission (`Shape.IndexCompatible`) leaves the
placement and the plan free. Header admission (`Shape.HeaderAdmitted`) takes them from Rust's
selection, which `mirrors` gives. A shape with another plan, such as no plan at an occupied
Xbigint class, is not one the prover writes. Rust then checks the plan before it verifies. The
levels form an admitted chain and a shared-record plan has no Xbigint records
(`Shape.PlanShaped`). The integer layout built from the plan agrees with it
(`Shape.PlanLayoutChecked`, at Rust's slot spans `slotSpanLogBits`). On a shape that fails these
checks Rust returns `ProofShape` and never runs the verifier. The statement is for ordinary
verification. Replay-bound preprocessing also checks the replayed counts and trace mask
(`Shape.ReplayBoundAdmitted`), which this statement does not.

Why also `ReleaseAdmitted`: Rust admits a registration row under its production policy
(`DescriptorPolicy::release`, which requires coverage) only when the soundness certificate covers
it: the WHIR backend, the registered parameter set, today's placement rule version, and a
certified domain of the configuration, hash suite, program mode and route that contains the
row's trace and RAM exponent masks. Header admission checks only that the registration is valid,
whose mask bounds are the implementation ranges, so a plan-admitted shape can carry a row that
Rust never admits, such as traces up to 2^29 (`exists_planLayoutAdmitted_not_releaseSizes`). Release
admission does not contain the plan checks, and the plan checks do not contain release
admission, so the statement takes both.

Not yet true as stated: where the Xbigint front samples its prime with the verifier's sampler,
the honest run aborts with probability `Integer.primeAbortProbability` of that source
(`planFront_complete_of_traced`), and error zero can fail. The joint plan does not yet carry
the sampler's work reservation, so that error cannot be computed from the shape.
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::checked_levels` -/
def FullComplete (P : FullProtocolParts) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (support : SupportFlags) : Prop :=
  ∀ s : Shape, SupportedShape support s → s.PlanLayoutAdmitted mirrors slotSpanLogBits →
    s.ReleaseAdmitted mirrors →
    ∀ oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (P.spec s)),
      (P.reduction s).completeness oracle
        {input | HonestRun (Program.committedSupplement fullTyping)
          (semanticInstance input.1.1 input.1.2) input.2} Set.univ 0

/-- **Round-by-round knowledge soundness of the full protocol.** For every supported shape that
passes header admission, the plan checks and release admission, the extractor recovers a witness of
`FullRelation`: a step count and the advice bytes. They form a halting run of the program that
the statement and the input oracle give.

Read the statement as ArkLib's variant of round-by-round knowledge soundness ([BCFW25],
Definition 4.2). The error depends on the challenge node and is `P.nodeError s`. The output
relation accepts every output. For a committed table the relation is conditional. If the table
encodes no program, every witness satisfies it. The theorem that proves this statement will
assume `Integer.PublishedPrimeCountBound`, as the epoch-1 theorem does.

Why `PlanLayoutAdmitted` and `ReleaseAdmitted`: as for `FullComplete`, Rust's production
verifier runs only on such shapes.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify`,
`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
def FullRbrKnowledgeSound (P : FullProtocolParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags) : Prop :=
  ∀ s : Shape, SupportedShape support s → s.PlanLayoutAdmitted mirrors slotSpanLogBits →
    s.ReleaseAdmitted mirrors →
    (P.reduction s).verifier.rbrKnowledgeSoundness (FullRelation fullTyping s)
      (fun _ _ _ (_ : Unit) => True) (P.nodeError s)

/-- **The path bound of the full protocol at span maps of the wire.** For every supported shape
that passes header admission, the plan checks and release admission, on every path through the
protocol, the challenge errors `P.spanNodeError s (w s)` sum to at most the ledger total.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The sum runs over the challenge nodes on that path. The admission premise is that of
`FullComplete`: Rust runs the verifier only on such shapes.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def FullProtocolParts.FullSpanPathErrorLe (P : FullProtocolParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags)
    (w : ∀ s, SpanMap (P.wire s)) : Prop :=
  ∀ s : Shape, SupportedShape support s → s.PlanLayoutAdmitted mirrors slotSpanLogBits →
    s.ReleaseAdmitted mirrors →
    ∀ path : Path (P.spec s),
      ∑ node ∈ challengeNodesOn oracleRoles (P.spec s) path, P.spanNodeError s (w s) node ≤
        P.total s

/-- **The path bound of the full protocol.** For every supported shape that passes header
admission, the plan checks and release admission, on every path through the protocol, the
challenge errors `P.nodeError s` sum to at most the ledger total. It is `FullSpanPathErrorLe` at
the parts' span map `P.wireSpan`, so a joint draw counts the errors of all its rows once.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def FullPathErrorLe (P : FullProtocolParts) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (support : SupportFlags) : Prop :=
  P.FullSpanPathErrorLe mirrors support P.wireSpan

/-! ### Today's shapes

A plain shape has add-on mask 0 to 3, a public program and no advice (`Schedule.PlainShape`).
There the relation and the ledger total are those of the epoch-1 statements, whatever the parts.
The verifier is today's only for parts whose batches are today's script
(`Schedule.fullRemaining_of_plain`). -/

namespace FullProtocolParts

open Spec.Full.Epoch1 (shapeOf schedule_logImageWords ofShape_committed ledgerBase_eq_ofShape)

/-- **At a plain shape the ledger total is today's.** Take a plain full shape `s` whose core has
an admitted epoch-1 instance. Then the total is `Epoch1.binaryJoltError s.core`, for any parts.

Why the instance: today's ledger shape reads the M table of an admitted instance. Without one
it falls back to a shape with no M table.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem total_of_plain (P : FullProtocolParts) {s : Shape} (plain : Schedule.PlainShape s)
    (admitted : Nonempty (Spec.Epoch1.Instance s.core)) :
    P.total s = Epoch1.binaryJoltError s.core := by
  have plainLedger : (P.ledger s).Plain := by
    have keccak := Schedule.occupied_eq_false (k := .keccak) plain.enabled plain.xkeccak
    have bigint := Schedule.occupied_eq_false (k := .bigint) plain.enabled plain.xbigint
    have gf := Schedule.occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
    have cl := Schedule.occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
    exact ⟨plain.xkeccak, plain.xbigint, by simp [Shape.ledgerShape, keccak],
      by simp [Shape.ledgerShape, bigint], by simp [Shape.ledgerShape, plain.noAdvice],
      by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, gf],
      by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, cl]⟩
  rw [total, Ledger.Full.FullShape.ledgerError_eq_of_plain plainLedger]
  show s.ledgerBase.ledgerError = _
  rw [ledgerBase_eq_ofShape plain admitted, Epoch1.binaryJoltError,
    Ledger.Epoch1.ReplayShape.ledgerError, Ledger.Epoch1.ReplayShape.nodes,
    schedule_logImageWords _ (ofShape_committed _)]
  rfl

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **At today's shapes the relation and the ledger total are the epoch-1 ones.** Take today's
shape `core` as the full shape `shapeOf core placement plan`, with a plain configuration. Take
an admitted epoch-1 instance `i`. Then, for any parts:

* the full relation at the public statement of `i` holds of `(n, ())` exactly when
  `HaltingSailRun i n` holds;
* the ledger total is `Epoch1.binaryJoltError` of the shape's core.

The core is `core` itself when the full placement projects to today's (`shapeOf_core`).
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem relation_and_total_shapeOf (P : FullProtocolParts)
    (plain : Schedule.PlainShape (shapeOf core placement plan))
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted)
    (data : (programBundle (shapeOf core placement plan)).Data) (n : ℕ) :
    (FullRelation fullTyping (shapeOf core placement plan)
        (publicStatementOf (Spec.Full.Epoch1.Instance.ofEpoch1
          (core := (shapeOf core placement plan).core) (placement := placement) (plan := plan)
          (Program.committedOracle (_root_.BinaryJoltQed.Full.fullSet core.configuration))
          i admitted), data)
        ((n, ()) : ℕ × Unit) ↔ Spec.Epoch1.HaltingSailRun i n) ∧
      P.total (shapeOf core placement plan) =
        Epoch1.binaryJoltError (shapeOf core placement plan).core :=
  ⟨fullRelation_shapeOf_iff fullTyping ⟨plain.zbc, plain.xgf128, plain.xkeccak, plain.xbigint⟩
      (fullTyping_baseTyped core.configuration) i admitted data n,
    P.total_of_plain plain ⟨i⟩⟩

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
