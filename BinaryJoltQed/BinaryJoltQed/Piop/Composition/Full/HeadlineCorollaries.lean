import BinaryJoltQed.Piop.Composition.Full.HonestSheets
import BinaryJoltQed.Piop.Composition.Full.InScopeShape
import BinaryJoltQed.Piop.Composition.Configured.Epoch1.Proofs.Statements
import BinaryJoltQed.Piop.Composition.Full.Interface.PathBound
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.PathBound
import BinaryJoltQed.Piop.Composition.Full.Interface.WirePricing

/-!
# At today's shapes the full top statements are the epoch-1 top statements

The full statements of `Headline.lean` cover every add-on mask. The epoch-1 statements of
`Configured/Epoch1/Statements.lean` cover masks 0 to 3 with a public program and no advice.
This file states, at each in-scope epoch-1 shape `core`, that the full statement at the full
shape `todayFullShape mirrors core` is equivalent to the epoch-1 statement at `core`.

## Why equivalences

The epoch-1 statements are already theorems. An implication into one of them holds without its
hypothesis, so it says nothing about the full protocol. An equivalence does. It says the full
statement holds at today's shapes, and that it holds there because it is today's statement.

## What the equivalences need

* The path map. The full message is the sheets and an advice table. Today's message is the
  sheets alone. At a shape with no advice the table carries nothing, so the paths correspond.
* The node errors. The full protocol reads each error from the full ledger by position
  (`ledgerError`). Today's reads it from the compressed ledger, which drops the family
  coefficient rows of cycle reduction (`compressedNodes`).
* The verifier. The parts' batches must be today's script (`remainingAt_of_today`).
* The honest input. Each side's honest input must give the other's
  (`honestProverInput_of_honestRun`), and the parts' sheets must be today's (`SheetsAreTodays`).

## The path bound holds without a node map

Each side reads its errors from a ledger by position. The epoch-1 protocol draws the
cycle-reduction challenges and every family coefficient as one joint challenge
(`compressedNodes`). Its compressed ledger prices that challenge at the native row and drops the
one family row per family group. The full ledger keeps those rows, after the native row
(`Ledger.Full.FullShape.familyEvents`). Rust draws the native challenges, then one scalar per
family claim (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`;
`stages/reduce/cycles/family/hosted.rs::FamilyMember::bind`). Both totals keep the family rows, and
they are equal (`TodayShape.total_eq`).

So the two error functions differ at a shape with a family group. A wire that draws today's
joint challenge reads every later row one family row late against the full ledger. A wire that
draws as Rust does charges the family rows on every path, which today's path sums do not. No
node map makes the path sums equal there, so this file does not ask for one.

The path bound needs none. A path sum of a protocol priced by its ledger at its span map is a
prefix sum of the ledger, so it is at most the total (`sum_spanLedgerError_le`). The epoch-1
bound is a theorem. So `PathErrorLeIsEpoch1` holds as stated, for any parts whose ledger prices
their wire (`pathErrorLeIsEpoch1_of_pricedBy`). It says nothing about which row prices which draw.
That question belongs to knowledge soundness, where the error of each node enters
(`RbrKnowledgeSoundIsEpoch1`).

## Main definitions

* `FullProtocolParts.CompleteAt`, `RbrKnowledgeSoundAt`, `PathErrorLeAt`: the full statements at
  one shape.
* `epoch1CompleteAt`, `epoch1PathErrorLeAt`: the epoch-1 statements at one shape.
* `TodayShape`: an in-scope epoch-1 shape with an instance, at which Rust selects the full header.
* `FullProtocolParts.CompleteIsEpoch1`, `RbrKnowledgeSoundIsEpoch1`, `PathErrorLeIsEpoch1`: at
  each such shape the full statement is the epoch-1 statement.

## Main results

* `FullProtocolParts.completeAt_of_fullComplete` and its two companions: the full statements
  give the statements at one shape.
* `FullProtocolParts.pathErrorLeAt_of_pricedBy`: parts whose ledger prices their wire at their
  span map meet the full path bound.
* `FullProtocolParts.pathErrorLeIsEpoch1_of_pricedBy`: such parts satisfy `PathErrorLeIsEpoch1`.
* `FullProtocolParts.fullPathErrorLe_of_pricedBy`: pricing at every supported shape gives
  `FullPathErrorLe`.
* `FullProtocolParts.fullPathErrorLe_of_segments`: so does exact pricing of each stage's
  segments, with a ledger that lists their rows in stage order, for parts with unit spans.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor.FreeM
open Spec.Full.Epoch1 (Shape fullPlacement jointPlanOf slotSpanLogBits)

namespace FullProtocolParts

variable (P : FullProtocolParts)

/-- **Full completeness at one shape.** The honest full prover convinces the verifier with
probability one, on every honest input, for every challenge oracle. This is the body of
`FullComplete` at the shape `s`.
`crates/binary-jolt-prover/src/prover.rs::prove` -/
def CompleteAt (s : Shape) : Prop :=
  ∀ oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (P.spec s)),
    (P.reduction s).completeness oracle
      {input | HonestRun (Program.committedSupplement fullTyping)
        (semanticInstance input.1.1 input.1.2) input.2} Set.univ 0

/-- **Full knowledge soundness at one shape.** The body of `FullRbrKnowledgeSound` at the shape
`s`, with the error `P.nodeError s` at each challenge.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def RbrKnowledgeSoundAt (s : Shape) : Prop :=
  (P.reduction s).verifier.rbrKnowledgeSoundness (FullRelation fullTyping s)
    (fun _ _ _ (_ : Unit) => True) (P.nodeError s)

/-- **The full path bound at one shape.** On every path the full challenge errors sum to at most
the full ledger total. This is the body of `FullPathErrorLe` at the shape `s`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def PathErrorLeAt (s : Shape) : Prop :=
  ∀ path : Path (P.spec s),
    ∑ node ∈ challengeNodesOn oracleRoles (P.spec s) path, P.nodeError s node ≤ P.total s

variable {P}

variable {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {support : SupportFlags}

/-- Full completeness gives completeness at each supported shape that passes header admission
the plan checks and release admission. -/
theorem completeAt_of_fullComplete (full : FullComplete P mirrors support) {s : Shape}
    (supported : SupportedShape support s)
    (admitted : s.PlanLayoutAdmitted mirrors slotSpanLogBits)
    (released : s.ReleaseAdmitted mirrors) : P.CompleteAt s :=
  full s supported admitted released

/-- Full knowledge soundness gives knowledge soundness at each supported shape that passes
header admission, the plan checks and release admission. -/
theorem rbrKnowledgeSoundAt_of_full (full : FullRbrKnowledgeSound P mirrors support) {s : Shape}
    (supported : SupportedShape support s)
    (admitted : s.PlanLayoutAdmitted mirrors slotSpanLogBits)
    (released : s.ReleaseAdmitted mirrors) : P.RbrKnowledgeSoundAt s :=
  full s supported admitted released

/-- The full path bound gives the path bound at each supported shape that passes header
admission, the plan checks and release admission. -/
theorem pathErrorLeAt_of_full (full : FullPathErrorLe P mirrors support) {s : Shape}
    (supported : SupportedShape support s)
    (admitted : s.PlanLayoutAdmitted mirrors slotSpanLogBits)
    (released : s.ReleaseAdmitted mirrors) : P.PathErrorLeAt s :=
  full s supported admitted released

end FullProtocolParts

/-- **Epoch-1 completeness at one shape.** The body of `Configured.Epoch1.BinaryJoltComplete` at
the shape `core`: at every lane cursor of the prime phase, under uniformly random challenges, the
honest prover fails with probability at most `binaryJoltAbortError core cursor`. That error is
zero when the shape's plan fixes its prime, and is the abort probability of one run of Rust's
prime sampler when the plan samples it.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
def epoch1CompleteAt (core : Spec.Epoch1.Shape) : Prop :=
  ∀ cursor : Integer.LaneCursor,
    (Composition.Epoch1.binaryJoltReduction core cursor).completeness
      (.ofStateless ⟨Choreo.uniformDraw (Composition.Epoch1.binaryJoltProtocolSpec core)⟩)
      {input | Nonempty (Composition.Epoch1.HonestProverInput input.1.1 input.2)} Set.univ
      (Composition.Epoch1.binaryJoltAbortError core cursor)

/-- **The epoch-1 path bound at one shape.** The body of `Configured.Epoch1.BinaryJoltPathErrorLe`
at the shape `core`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def epoch1PathErrorLeAt (core : Spec.Epoch1.Shape) : Prop :=
  ∀ path : Path (Composition.Epoch1.binaryJoltProtocolSpec core),
    ∑ node ∈ challengeNodesOn oracleRoles (Composition.Epoch1.binaryJoltProtocolSpec core) path,
      Composition.Epoch1.binaryJoltNodeError core node ≤ Composition.Epoch1.binaryJoltError core

/-- **An in-scope epoch-1 shape at which Rust selects the full header.** The configuration is in
scope, the shape has an admitted instance, and the mirrors select the full placement and accept
the plan.

These are the premises of `todayFullShape_spec`. With them the full shape
`todayFullShape mirrors core` is supported, header-admitted, plain, and has core `core`.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
structure TodayShape (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (core : Spec.Epoch1.Shape) : Prop where
  /-- The configuration is RV64I, RV64IM or one of their Zicclsm variants. -/
  scope : core.configuration.InScope = true
  /-- The shape has an admitted instance. -/
  admitted : Nonempty (Spec.Epoch1.Instance core)
  /-- The placement mirror selects the full placement of `core`. -/
  placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
    core.logKBytecode core.records.reserved = some (fullPlacement core)
  /-- The planner accepts the capacity header at that placement. -/
  present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
    (fullPlacement core)).isSome = true

namespace TodayShape

variable {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}

/-- The full shape of a `TodayShape` has core `core`. -/
theorem core_eq (today : TodayShape mirrors core) : (todayFullShape mirrors core).core = core :=
  let ⟨i⟩ := today.admitted
  (todayFullShape_spec today.scope i today.placementChosen today.present).2.2.2

/-- The full shape of a `TodayShape` is plain. -/
theorem plain (today : TodayShape mirrors core) :
    Schedule.PlainShape (todayFullShape mirrors core) :=
  let ⟨i⟩ := today.admitted
  (todayFullShape_spec today.scope i today.placementChosen today.present).2.2.1

/-- **The full total at a `TodayShape` is today's total**, for any parts. -/
theorem total_eq (today : TodayShape mirrors core) (P : FullProtocolParts) :
    P.total (todayFullShape mirrors core) = Composition.Epoch1.binaryJoltError core := by
  have admitted : Nonempty (Spec.Epoch1.Instance (todayFullShape mirrors core).core) := by
    rw [today.core_eq]
    exact today.admitted
  rw [P.total_of_plain today.plain admitted, today.core_eq]

end TodayShape

namespace FullProtocolParts

variable (P : FullProtocolParts) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)

/-- **At today's shapes full completeness is epoch-1 completeness.** At each `TodayShape` `core`,
completeness of the parts at `todayFullShape mirrors core` holds exactly when epoch-1
completeness holds at `core`. The full side has error zero; the epoch-1 side carries the abort
error of Rust's prime sampler, so the equivalence fails for parts whose verifier draws a sampled
prime with that sampler (`CompleteWithAbort.lean` states completeness up to that error).

Unproved. The epoch-1 side is a theorem, so this says the parts are complete at today's shapes.
The route needs the path map between the two messages and the verifier agreement
(`remainingAt_of_today`). It needs the honest inputs in both directions: a full honest input
gives an epoch-1 one (`honestProverInput_of_honestRun`) and back. The parts' sheets must be
today's (`SheetsAreTodays`), and the honest route must be today's pointers.
`crates/binary-jolt-prover/src/prover.rs::prove` -/
def CompleteIsEpoch1 : Prop :=
  ∀ core, TodayShape mirrors core →
    (P.CompleteAt (todayFullShape mirrors core) ↔ epoch1CompleteAt core)

/-- **At today's shapes full knowledge soundness is epoch-1 knowledge soundness.** At each
`TodayShape` `core`, the parts are round-by-round knowledge sound at `todayFullShape mirrors core`
exactly when the epoch-1 verifier is at `core`.

Unproved. The relations agree (`relation_and_total_shapeOf`). The route also needs the path map,
the verifier agreement (`remainingAt_of_today`) and the node errors to agree. The epoch-1 theorem
assumes the published prime-count bound. So neither side is a theorem outright.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def RbrKnowledgeSoundIsEpoch1 : Prop :=
  ∀ core, TodayShape mirrors core →
    (P.RbrKnowledgeSoundAt (todayFullShape mirrors core) ↔
      Composition.Epoch1.BinaryJoltRbrKnowledgeSoundAt core)

/-- **At today's shapes the full path bound is the epoch-1 path bound.** At each `TodayShape`
`core`, the full path bound at `todayFullShape mirrors core` holds exactly when the epoch-1 path
bound holds at `core`.

It holds for every parts whose ledger prices their wire (`pathErrorLeIsEpoch1_of_pricedBy`).
Both sides are then true, though their node errors differ at a shape with a family group.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def PathErrorLeIsEpoch1 : Prop :=
  ∀ core, TodayShape mirrors core →
    (P.PathErrorLeAt (todayFullShape mirrors core) ↔ epoch1PathErrorLeAt core)

variable {P mirrors}

/-- **Parts whose ledger prices their wire at their span map meet the full path bound**, at every
shape.

Why `SpanPricedBy`: a priced draw whose run of rows passes the end of the ledger has error `⊤`.
With every run inside the ledger, a path sum is a prefix sum of the ledger
(`sum_spanLedgerError_le`).
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem pathErrorLeAt_of_pricedBy {s : Shape}
    (priced : SpanPricedBy (P.ledger s).schedule (P.wire s) (P.wireSpan s)) :
    P.PathErrorLeAt s := by
  rintro ⟨⟨⟩, path⟩
  rw [nodeError, spanNodeError, sum_withMessageError]
  exact sum_spanLedgerError_le priced path

/-- **Parts whose ledger prices their wire satisfy `PathErrorLeIsEpoch1`.** At each
`TodayShape` both sides hold. The full side holds by `pathErrorLeAt_of_pricedBy`. The epoch-1
side is the theorem `Configured.Epoch1.binaryJolt_pathError_le`, since the configuration is in
scope.

Why `priced` at every shape: it is the proof obligation that `FullProtocolParts` names for the
ledger. -/
theorem pathErrorLeIsEpoch1_of_pricedBy
    (priced : ∀ s, SpanPricedBy (P.ledger s).schedule (P.wire s) (P.wireSpan s)) :
    P.PathErrorLeIsEpoch1 mirrors :=
  fun core today => iff_of_true (pathErrorLeAt_of_pricedBy (priced _))
    (Configured.Epoch1.binaryJolt_pathError_le core today.scope)

/-- **Parts whose ledger prices their wire at their span map at every supported shape meet the
full path bound.** On every path through the protocol at a supported shape, the challenge errors
sum to at most the ledger total. The bound needs no admission, so it holds at every `mirrors`.

Why that suffices: each challenge takes the errors of its run of ledger rows, and a path uses a
prefix of the rows (`pathErrorLeAt_of_pricedBy`). Rust bounds each phase's loss by the
losses of its rows; the total sums every row.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullPathErrorLe_of_pricedBy {support : SupportFlags}
    (priced : ∀ s, SupportedShape support s →
      SpanPricedBy (P.ledger s).schedule (P.wire s) (P.wireSpan s)) :
    FullPathErrorLe P mirrors support :=
  fun s supported _ _ => pathErrorLeAt_of_pricedBy (priced s supported)

/-- **Exact pricing of each stage's segments gives the full path bound.** At each supported
shape `s`:

* `segs s st` lists the segments of the body stage `st` with their rows, and the stage's wire is
  those segments (`wire`);
* each segment draws exactly its own rows on every path (`exact`);
* the rows `tail s` price the closing script (`close`);
* the ledger lists the segments' rows in stage order, then `tail s` (`ledger_eq`);
* the parts give each priced challenge one row (`unit`).

Then the ledger prices the full wire (`fullWire_pricedBy_of_eq`), so the path bound holds. Parts
with a joint draw use `fullSpanPathErrorLe_of_segments` instead.
Exactness matters at every segment but the last: a segment that leaves a row unused moves each
later draw onto another site's row.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullPathErrorLe_of_segments {support : SupportFlags}
    (segs : Shape → Schedule.Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : Shape → List Ledger.Full.Event)
    (wire : ∀ s, SupportedShape support s → ∀ st ∈ Schedule.Stage.body,
      (Schedule.guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        ((segs s st).map Prod.snd))
    (exact : ∀ s, SupportedShape support s → ∀ st ∈ Schedule.Stage.body, ∀ x ∈ segs s st,
      ExactlyPricedBy x.1 x.2)
    (close : ∀ s, SupportedShape support s → PricedBy (tail s) (P.batches s).closeWire)
    (ledger_eq : ∀ s, SupportedShape support s → (P.ledger s).schedule =
      (Schedule.Stage.body.flatMap (segs s)).flatMap Prod.fst ++ tail s)
    (unit : ∀ s, SupportedShape support s → P.wireSpan s = unitSpan oracleRoles (P.wire s)) :
    FullPathErrorLe P mirrors support :=
  fullPathErrorLe_of_pricedBy fun s supported => by
    rw [unit s supported]
    exact spanPricedBy_unitSpan_iff.2 <| fullWire_pricedBy_of_eq _ s _ _ (segs s)
      (wire s supported) (exact s supported) (tail s) (close s supported) (ledger_eq s supported)

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
