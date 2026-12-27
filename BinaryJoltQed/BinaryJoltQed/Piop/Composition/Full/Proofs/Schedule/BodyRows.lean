import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Lifting
import BinaryJoltQed.Piop.Composition.Full.Interface.CarriedStages
import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduleProjections

/-!
# The host's ledger as the rows of the body's pieces

`Host.scheduled_checked` asks that the host's ledger be the rows of the body's pieces, then the
closing rows. This file derives that equation from a ledger layout (`LedgerLayout`).

A host stage takes the layout's rows. An exchange piece takes its add-on's rows when the
exchange runs at that stage, and none otherwise. The layout puts all rows of a position at the
position's anchor stage. So the layout and the body agree when the rows reserved at each
position are the rows of the exchanges that run there, in the body's order (`positionRows`).

## Main definitions

* `exchangeRows`: the rows of the exchanges that run at a stage.
* `positionRows`: the rows of the exchanges of a position, over its stages in order.

## Main results

* `flatMap_pieces_rows`: the rows of one stage's pieces.
* `LedgerLayout.schedule_eq_bodyRows`: the host's ledger is the body's rows, then the closing
  rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Schedule
open Spec.Full.Epoch1 (Shape)

namespace Schedule

/-- **The rows of the exchanges that run at a stage**, in Rust's order. An exchange that runs
there takes its add-on's rows `events a p`. One that does not run there takes none.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def exchangeRows (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (facts : DerivedFacts) (s : Shape) (st : Stage) : List Ledger.Full.Event :=
  st.exchanges.flatMap fun ap => bif ap.1.callsAt facts s ap.2 st then events ap.1 ap.2 else []

/-- **The rows of the exchanges of a position.** These are the exchange rows of each stage at
the position, the anchor and its carried stages, in the decomposition's order. -/
def positionRows (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (facts : DerivedFacts) (s : Shape) (p : ExchangePosition) : List Ledger.Full.Event :=
  (hostSegments.filter fun e => decide (e.part.position? = some p)).flatMap fun e =>
    exchangeRows events facts s e.stage

/-- **The rows of one stage's pieces.** An add-on stage has the rows of its exchanges that run.
Any other stage is one piece with the rows chosen for it. -/
theorem flatMap_pieces_rows (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (facts : DerivedFacts)
    (s : Shape) (st : Stage) :
    st.pieces.flatMap (BodyPiece.rows hostRows events facts s) =
      if st.addonOwned then exchangeRows events facts s st else hostRows st := by
  unfold Stage.pieces exchangeRows
  split <;> simp [List.flatMap_map, BodyPiece.rows]

/-- **The body's rows, then a stage's rows for `finish`, are the stages' rows in order.** -/
theorem bodyRows_append_finish (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (facts : DerivedFacts)
    (s : Shape) :
    bodyRows hostRows events facts s ++ hostRows .finish =
      hostSegments.flatMap fun e =>
        if e.stage.addonOwned then exchangeRows events facts s e.stage else hostRows e.stage := by
  rw [← List.flatMap_map (f := HostSegment.stage)
      (g := fun st => if st.addonOwned then exchangeRows events facts s st else hostRows st),
    hostSegments_stages, Stage.all_eq_body, List.flatMap_append, bodyRows, bodyPieces,
    List.flatMap_assoc]
  simp only [flatMap_pieces_rows]
  simp [Stage.addonOwned]

end Schedule

/-- Each anchor of the decomposition is the stage of its position. -/
private theorem anchor_stage :
    ∀ e ∈ hostSegments, ∀ p ∈ [ExchangePosition.beforeOuter, .beforeSlots, .afterCycles,
      .beforeBytecode], e.part = .exchanges p → e.stage = p.segmentStage := by
  decide

/-- **The host's ledger is the body's rows, then the closing rows.** The host stages take the
layout's rows (`L.rows`), and the closing script takes the rows of `finish`.

Premise `slot`: the rows the host reserves at each position are the rows of the exchanges that
run there, in the body's order. Without it, the layout could reserve rows that no exchange
draws, or order them differently from the body.

This is the premise `ledger` of `Host.scheduled_checked`, with `hostRows := L.rows` and
`closeRows := L.rows .finish`.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem LedgerLayout.schedule_eq_bodyRows {H : Host} {s : Shape} (L : LedgerLayout H s)
    (facts : DerivedFacts) (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (slot : ∀ p, H.slotEvents s p = positionRows events facts s p) :
    H.schedule s = bodyRows L.rows events facts s ++ L.rows .finish := by
  let r : Stage → List Ledger.Full.Event := fun st =>
    if st.addonOwned then exchangeRows events facts s st else L.rows st
  have finishRows : exchangeRows events facts s .keccakFinish = [] := by
    simp [exchangeRows, Stage.exchanges]
  have finish : r .keccakFinish = [] := by
    simp [r, Stage.addonOwned, finishRows]
  let row : HostSegment → List Ledger.Full.Event := fun e =>
    match e.part with
    | .host => L.rows e.stage
    | .exchanges p => positionRows events facts s p
    | .carried _ => []
  have layout : hostSegments.map (fun e => L.rows e.stage) = hostSegments.map row := by
    refine List.map_congr_left fun e he => ?_
    cases hp : e.part with
    | host => simp only [row, hp]
    | exchanges p =>
      simp only [row, hp]
      rw [anchor_stage e he p (by cases p <;> simp) hp, ← L.slotEvents_eq, slot]
    | carried p => simpa only [row, hp] using L.carried_nil e he p hp
  have anchored : hostSegments.map row = anchoredRows r hostSegments := by
    simp (config := { decide := true }) [hostSegments, row, r, anchoredRows, carriedRun,
      positionRows, StagePart.position?, Stage.addonOwned, finishRows]
  rw [L.schedule_eq, bodyRows_append_finish]
  calc hostSegments.flatMap (fun e => L.rows e.stage)
      = (hostSegments.map fun e => L.rows e.stage).flatten := rfl
    _ = (anchoredRows r hostSegments).flatten := by rw [layout, anchored]
    _ = _ := flatten_anchoredRows r finish

end BinaryJoltQed.Piop.Composition.Full
