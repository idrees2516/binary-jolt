import BinaryJoltQed.Piop.Composition.Full.Examples.Degenerate
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Reduction
import BinaryJoltQed.Piop.Composition.Full.PlainVerifier

/-!
# The headlines for parts that run Rust's stage layout

`FullProtocolParts` does not say which protocol its fields are, and parts with no challenge
satisfy all three headlines (`Examples/Degenerate.lean`). This file states a condition on the
parts, `FullProtocolParts.Hosted`, the headlines for parts that meet it, and the path bound for
them.

## What the condition fixes

The condition is taken at a `HostLayout`: at each shape, the table view and batch shape of the
cycle reduction, the segments of every other body stage, and the rows of the closing script. At
every supported shape the parts must satisfy the following.

* **The cycle reduction.** The host stage `reduce.cycles` draws the member coefficients as one
  challenge and then runs the reduction's protocol at the layout's dimensions, and its trace
  length is the ledger's (`ReductionBatchHasShape`).
* **Every other body stage.** Its wire is the layout's segments, and each segment draws exactly
  its rows on every path (`ExactlyPricedBy`). The closing script is priced by the layout's tail
  rows.
* **The ledger.** The ledger `P.ledger s`, which `Ledger.Full` defines from the shape and
  `ledgerParts`, lists those rows in stage order. So the challenges of each stage and their
  errors are the ledger's.
* **The span map.** The member coefficients take the joint span of their rows, and every other
  challenge takes one row.

These are the premises of `fullPathErrorLe_of_reduction` at each supported shape, so the path
bound follows (`fullHostedPathErrorLe`). The condition fails for the parts with no challenge at
every supported shape (`degenerateParts_not_hostedAt`).

## No layout exists, so every statement here is vacuous

`HostLayout` has no value (`HostLayout.instIsEmpty`, `TraceCap.lean`). It asks, at every
raw shape, for an admitted descriptor with the shape's trace exponent and chunk widths, and
admission restricts both. A raw shape with trace exponent 33 has no admitted descriptor
(`ExponentRange.trace` caps it at 32). Independently, a raw shape with `logKRam = 0` and two RAM
chunks, such as the plain release example with `logT = 10` and only `logKRam` changed, has RAM
widths `[0, 0]`, and admission asks their sum to be at least five (`ExponentRange.ram`). So
`fullHostedPathErrorLe`, `FullHostedComplete` and `FullHostedRbrKnowledgeSound` are vacuous: they
take a layout, and none exists at any support, including the plain flags.

## What remains free, and is therefore unproved about Rust

* **The checks.** The condition fixes the wire and the pricing of every stage, not what a stage
  checks. No module defines the host stages, the extension stages or the closing script as
  Rust's stage functions. So even if the layout's domain were repaired so that a layout existed,
  the wire and pricing constraints alone would not specify what the checks compute: parts that
  ran Rust's challenges and decided the relation in the closing script would meet them. No such
  parts are built here; the degenerate parts draw no challenge and are not hosted
  (`degenerateParts_not_hosted`). So `FullHostedComplete` and `FullHostedRbrKnowledgeSound` are
  statements to prove, and only the path bound is proved.
* **Today's verifier at plain shapes.** The corollaries ask the batches at a plain shape to pull
  back to `todayBatches`. That script runs the cycle reduction inside its closing script, so its
  stage `reduce.cycles` is empty, and no batches that pull back to it meet the condition
  (`not_reductionBatchHasShape_todayBatches`). Pinning the checks at plain shapes therefore needs
  today's verifier split into the stage layout first.
* **The layout.** The segments are a parameter. Only the ledger rows tie them to Rust.
* **The rest of the parts.** `ledgerParts` (the ledger dimensions that no Lean layer computes),
  the honest sheets and the routes stay free, as in `FullProtocolParts`.

## Main definitions

* `HostLayout`: the table view, batch shape, segments and tail rows at each shape.
* `FullProtocolParts.HostedAt`, `FullProtocolParts.Hosted`: the condition on the parts.
* `FullHostedComplete`, `FullHostedRbrKnowledgeSound`: the headlines for hosted parts.

## Main results

* `fullHostedPathErrorLe`: the path bound for hosted parts.
* `degenerateParts_not_hostedAt`, `degenerateParts_not_hosted`: the parts with no challenge are
  not hosted.
* `not_reductionBatchHasShape_todayBatches`: today's batches do not have the stage layout.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Ledger.Full (FullShape)
open Reduce.Cycles (TableView BatchShape)
open Spec.Full.Epoch1 (Shape)
open Schedule

/-- **The layout of the host's stages at each shape.** The cycle reduction reads the table view
`view s` at the batch shape `shape s`. Every other body stage `st` runs the segments `segs s st`,
each with its ledger rows, and the rows `tail s` price the closing script.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`

**This type has no value** (`HostLayout.instIsEmpty`). `logT_eq` and `widths_eq` ask for an
admitted descriptor that matches every raw shape, and admission bounds both: at a raw shape with
trace exponent 33, `logT_eq` asks for an admitted trace exponent of 33, above the cap 32
(`ExponentRange.trace`); at a raw shape with `logKRam = 0` and two RAM chunks, `widths_eq` asks
for admitted RAM widths `[0, 0]`, whose sum admission requires to be at least five
(`ExponentRange.ram`, `crates/binary-jolt-verifier/src/statement.rs::check_layout`). -/
structure HostLayout where
  /-- The admitted descriptor that the cycle reduction reads at each shape. -/
  admitted : Shape → Verifier.Admitted
  /-- The descriptor has the shape's trace exponent, as the context that the verifier admits
  from an instance's header does. Asked at every raw shape, it cannot hold at a trace exponent
  above 32.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_header_geometry` -/
  logT_eq : ∀ s, (admitted s).logT = s.logT
  /-- The descriptor has the chunk widths of the shape's placement, as the admitted context
  does. Asked at every raw shape, it cannot hold where the RAM widths sum to less than five.
  `crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
  widths_eq : ∀ s, (admitted s).widths = s.core.widths
  /-- The committed oracles that the cycle reduction reads. -/
  O : Shape → OracleBundle
  /-- The table view of the cycle reduction. -/
  view : ∀ s, TableView (admitted s) (O s)
  /-- The batch shape of the cycle reduction. -/
  shape : ∀ s, BatchShape (admitted s)
  /-- The ledger rows and wire of each segment of every other body stage. -/
  segs : Shape → Stage → List (List Ledger.Full.Event × OracleProtocolSpec)
  /-- The ledger rows of the closing script. -/
  tail : Shape → List Ledger.Full.Event

section Batch

variable {I : Type} {B : OracleBundle} {σ : Type} {admitted : Verifier.Admitted}
  {O : OracleBundle} (view : TableView admitted O) (shape : BatchShape admitted) (full : FullShape)

/-- **Batches whose stage `reduce.cycles` is empty do not have the reduction's shape**: the
reduction draws the member coefficients, and the empty stage draws nothing. -/
theorem not_reductionBatchHasShape_of_pass (host : HostBatches I B σ)
    (empty : host.step .reduceCycles = Step.pass) :
    ¬ ReductionBatchHasShape view shape full host := fun h => by
  have wire := h.wire OracleProtocolSpec.done
  rw [empty] at wire
  cases wire

/-- **Today's batches do not have the stage layout.** Today's script runs the cycle reduction
inside its closing script, so its stage `reduce.cycles` is empty.
`crates/binary-jolt-verifier/src/verifier/openings.rs:114` (`reduce::verify_stream`) -/
theorem not_reductionBatchHasShape_todayBatches (s : Shape) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ)
    (ρ : Composition.Epoch1.UnreservedVerifier.Route) :
    ¬ ReductionBatchHasShape view shape full (todayBatches s cursor π ρ) :=
  not_reductionBatchHasShape_of_pass view shape full _ rfl

end Batch

namespace FullProtocolParts

variable (P : FullProtocolParts) (L : HostLayout)

/-- **The parts run the layout `L` at the shape `s`.** The fields are the premises of
`fullPathErrorLe_of_reduction` at `s`; the module docstring reads them.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:310`, `:315-326` (the joint draw) -/
structure HostedAt (s : Shape) : Prop where
  /-- The stage `reduce.cycles` is the cycle reduction at the layout's dimensions. -/
  batch : ReductionBatchHasShape (L.view s) (L.shape s) (P.ledger s) (P.batches s)
  /-- Every other body stage's wire is the layout's segments. -/
  wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
    (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
      ((L.segs s st).map Prod.snd)
  /-- Each such segment draws exactly its rows on every path. -/
  exact : ∀ st ∈ Stage.body, st ≠ .reduceCycles → ∀ x ∈ L.segs s st, ExactlyPricedBy x.1 x.2
  /-- The tail rows price the closing script. -/
  close : PricedBy (L.tail s) (P.batches s).closeWire
  /-- The ledger is the stages' rows in order, then the tail rows. -/
  ledger_eq : (P.ledger s).schedule =
    (Stage.body.flatMap (reductionRowSegments (L.view s) (L.shape s) (P.ledger s)
      (L.segs s))).flatMap Prod.fst ++ L.tail s
  /-- The span map is the joint span on the reduction and the unit span elsewhere. -/
  span_eq : HEq (P.wireSpan s)
    (appendAllSpan ((Stage.body.flatMap
      (reductionRowSegments (L.view s) (L.shape s) (P.ledger s) (L.segs s))).map Prod.snd)
      (unitSpan oracleRoles (P.batches s).closeWire))

/-- **The parts run the layout `L` at every supported shape.** The headlines also ask for the plan
checks. The condition does not, since the stage layout is defined at every shape. -/
def Hosted (support : SupportFlags) : Prop :=
  ∀ s, SupportedShape support s → P.HostedAt L s

end FullProtocolParts

variable (L : HostLayout) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (support : SupportFlags)

/-- **Completeness for hosted parts.** All parts that run the layout `L` satisfy
`FullComplete`. This is not proved, and it is vacuous: no `L : HostLayout` exists
(`HostLayout.instIsEmpty`), for example at a raw shape with `logKRam = 0` and two RAM chunks or
with trace exponent 33. The condition does not fix what the stages check. An
honest input is in the relation, also for a committed table (`Degenerate.honestRunInRelation`).
`crates/binary-jolt-prover/src/prover.rs::prove` -/
def FullHostedComplete : Prop :=
  ∀ P : FullProtocolParts, P.Hosted L support → FullComplete P mirrors support

/-- **Knowledge soundness for hosted parts.** All parts that run the layout `L` satisfy
`FullRbrKnowledgeSound`. This is not proved: the condition does not fix what the stages check.
It is also vacuous, since no `L : HostLayout` exists (`HostLayout.instIsEmpty`), for example at
a raw shape with `logKRam = 0` and two RAM chunks or with trace exponent 33.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def FullHostedRbrKnowledgeSound : Prop :=
  ∀ P : FullProtocolParts, P.Hosted L support → FullRbrKnowledgeSound P mirrors support

/-- **The path bound for hosted parts.** On every path the challenge errors at the parts' span
map sum to at most the ledger total. It is `fullPathErrorLe_of_reduction` with the fields of
the condition.

The theorem is vacuous: no `L : HostLayout` exists (`HostLayout.instIsEmpty`). A raw shape with
`logKRam = 0` and two RAM chunks forces RAM widths `[0, 0]` through `widths_eq`, below the five
that admission requires, and a raw shape with trace exponent 33 forces an admitted trace exponent
above the cap 32 through `logT_eq`. So the premise `hosted` can never be supplied, and the theorem
gives no path bound for any parts.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullHostedPathErrorLe (P : FullProtocolParts) (hosted : P.Hosted L support) :
    FullPathErrorLe P mirrors support :=
  FullProtocolParts.fullPathErrorLe_of_reduction L.view L.shape L.segs L.tail
    (fun s h => (hosted s h).batch) (fun s h => (hosted s h).wire)
    (fun s h => (hosted s h).exact) (fun s h => (hosted s h).close)
    (fun s h => (hosted s h).ledger_eq) (fun s h => (hosted s h).span_eq)

variable (sheets : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s)
  (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts)

/-- **The parts with no challenge are not hosted at any shape**: their stage `reduce.cycles` is
empty. -/
theorem degenerateParts_not_hostedAt (s : Shape) :
    ¬ (degenerateParts sheets ledgerParts).HostedAt L s := fun h =>
  not_reductionBatchHasShape_of_pass _ _ _ _ rfl h.batch

/-- **The parts with no challenge are not hosted**, when some shape is supported. -/
theorem degenerateParts_not_hosted (supported : ∃ s, SupportedShape support s) :
    ¬ (degenerateParts sheets ledgerParts).Hosted L support := fun h =>
  let ⟨s, hs⟩ := supported
  degenerateParts_not_hostedAt L sheets ledgerParts s (h s hs)

end BinaryJoltQed.Piop.Composition.Full
