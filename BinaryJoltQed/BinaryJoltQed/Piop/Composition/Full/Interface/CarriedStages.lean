import BinaryJoltQed.Piop.Composition.Full.Interface.WirePricing

/-!
# Carried stages take their rows at the anchor

The pricing of the full wire (`fullWire_pricedBy`) gives each stage its own rows, in stage order.
A ledger layout (`LedgerLayout`) groups them differently. A carried stage has no rows of its own.
Its draws are rows of the exchanges at its position, which sit at the position's anchor.

Every carried stage but one directly follows its anchor, or another carried stage of the same
position. So the anchor can take the rows of the carried run behind it, and the ledger keeps its
order (`anchoredRows`). The exception is `keccakFinish`. It runs after `memory.bytecode`, so its
rows would move ahead of that stage's rows. It makes no draw in Rust, so it has no rows.

This file proves that the two groupings give the same ledger (`flatten_anchoredRows`). A layout
whose rows are the anchored rows then prices the full wire (`LedgerLayout.fullWire_pricedBy`).
That is the pricing that the path bound asks of the full wire at the unit span.

## Main definitions

* `carriedRun`: the rows of the carried stages at the head of a list of segments.
* `anchoredRows`: the rows of each segment when every anchor takes its carried run.
* `stageRows`: the rows of each stage on the wire: its segments' rows, or the closing rows.

## Main results

* `flatten_anchoredRows`: the anchored rows, in order, are the stages' rows, in order.
* `LedgerLayout.fullWire_pricedBy`: a layout with anchored rows prices the full wire.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Schedule

variable {α : Type*}

/-- **The rows of the carried stages at the head of a list**, up to the first segment that is
not carried. `r st` are the rows of the stage `st`. -/
def carriedRun (r : Stage → List α) : List HostSegment → List α
  | [] => []
  | e :: rest =>
    match e.part with
    | .carried _ => r e.stage ++ carriedRun r rest
    | _ => []

/-- **The rows of each segment when every anchor takes its carried run.**

* A host segment keeps its own rows.
* An anchor takes its own rows, then those of the carried segments right behind it.
* A carried segment has no rows, as `LedgerLayout.carried_nil` asks. -/
def anchoredRows (r : Stage → List α) : List HostSegment → List (List α)
  | [] => []
  | e :: rest =>
    (match e.part with
      | .host => r e.stage
      | .exchanges _ => r e.stage ++ carriedRun r rest
      | .carried _ => []) :: anchoredRows r rest

/-- **The anchored rows, in order, are the stages' rows, in order.** The carried runs move to
their anchors without changing the order.

`finish_nil` says that `keccakFinish` has no rows. It is the one carried stage that does not
directly follow its anchor's run. Rust's `finish_records` draws nothing.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem flatten_anchoredRows (r : Stage → List α) (finish_nil : r .keccakFinish = []) :
    (anchoredRows r hostSegments).flatten = hostSegments.flatMap fun e => r e.stage := by
  simp [hostSegments, anchoredRows, carriedRun, finish_nil]

/-- **The rows of each stage on the wire.** A body stage has the rows of its segments, in order.
`finish` has the closing rows `tail`. -/
def stageRows (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : List Ledger.Full.Event) (st : Stage) : List Ledger.Full.Event :=
  if st = .finish then tail else (segs st).flatMap Prod.fst

/-- **The stages' rows, in the decomposition's order, are the wire's rows.** These are the rows
of the body stages' segments, then the closing rows. -/
theorem flatMap_stageRows (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : List Ledger.Full.Event) :
    hostSegments.flatMap (fun e => stageRows segs tail e.stage) =
      (Stage.body.flatMap segs).flatMap Prod.fst ++ tail := by
  have stages : hostSegments.flatMap (fun e => stageRows segs tail e.stage) =
      Stage.all.flatMap (stageRows segs tail) := by
    rw [← hostSegments_stages, List.flatMap_map]
  have body : ∀ st ∈ Stage.body, stageRows segs tail st = (segs st).flatMap Prod.fst := by
    intro st mem
    have ne : st ≠ .finish := by
      rintro rfl
      exact absurd mem (by decide)
    simp [stageRows, ne]
  rw [stages, Stage.all_eq_body, List.flatMap_append, List.flatMap_congr body, List.flatMap_assoc]
  simp [stageRows]

/-- **A layout with anchored rows prices the full wire.** This is the pricing of the full wire at
the shape `s` that the path bound asks at the unit span, so each error is read from the layout's
ledger.

* `wire`, `exact` and `close` are those of `fullWire_pricedBy`: each body stage's wire is its
  segments, each segment is exactly priced by its rows, and `tail` prices the closing script.
* `finish_nil` says that `keccakFinish` draws nothing (`flatten_anchoredRows`).
* `rows_eq` says that the layout gives each stage its anchored rows. A carried stage has none,
  and its anchor takes them.

`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem LedgerLayout.fullWire_pricedBy {I : Type} {B : OracleBundle} {σ : Type} {H : Host}
    {s : Shape} (L : LedgerLayout H s) (facts : DerivedFacts) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd))
    (exact : ∀ st ∈ Stage.body, ∀ x ∈ segs st, ExactlyPricedBy x.1 x.2)
    (tail : List Ledger.Full.Event) (close : PricedBy tail host.closeWire)
    (finish_nil : (segs .keccakFinish).flatMap Prod.fst = [])
    (rows_eq : hostSegments.map (fun e => L.rows e.stage) =
      anchoredRows (stageRows segs tail) hostSegments) :
    PricedBy (H.schedule s) (fullWire facts s host ext) := by
  refine fullWire_pricedBy_of_eq facts s host ext segs wire exact tail close ?_
  have finish : stageRows segs tail .keccakFinish = [] := by
    simpa [stageRows] using finish_nil
  rw [L.schedule_eq, ← flatMap_stageRows, ← flatten_anchoredRows _ finish, ← rows_eq]
  rfl

end BinaryJoltQed.Piop.Composition.Full
