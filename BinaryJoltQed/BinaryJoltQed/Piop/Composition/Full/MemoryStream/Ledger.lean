import BinaryJoltQed.Piop.Composition.Full.AdviceStage.Ledger

/-!
# The memory stream's rows in the full ledger

The stream's events are the image batch's, the advice batch's and the value batch's, in that
order (`streamEvents`). The full schedule already lists them in that order and next to each
other. They sit after the memory-read batch and before the bytecode batch
(`FullShape.schedule`, `readEvents ++ imageEvents ++ adviceEvents ++ valueEvents ++
bytecodeEvents`). So no reordering is needed.

Their charge is the sum of the three batches' charges (`eventsError_streamEvents`). The advice
part is the advice batch's total error, `adviceBatchTotalError` (`eventsError_adviceReduction`).
The image and value parts are the epoch-1 rows. Without advice the advice part is zero. Without a
committed image the image rows are empty (`ReplayShape.imageEvents`). With pair writes the value
batch has the native batch's draws and rounds (`Memory.Value.pairValueRoundError`), so the same
value rows price it.

These are totals. No theorem here relates the certificate's error at one challenge
(`streamErrors`) to the ledger node at that challenge's position (`Composition.Full.ledgerError`).
A round-by-round composition that reads each challenge's error from the ledger needs that bound,
and it is not proved yet.

## Main definitions

* `streamEvents`: the stream's events in schedule order.
* `adviceCharge`: the advice batch's total error, or zero without advice.

## Main statements

* `eventsError_streamEvents`: the stream's charge is the sum of the three batches' charges.
* `streamEvents_infix_schedule`: the stream's events are one block of the full schedule.
* `eventsError_streamEvents_le_ledgerError`: their charge is part of the full ledger's error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open scoped ENNReal
open BinaryJoltQed.Piop.Ledger.Full (AdviceShape FullShape Event eventsError eventsError_append
  eventsError_le_ledgerError_of_infix lift)
open BinaryJoltQed.Piop.Composition.Full.AdviceStage (adviceBatchTotalError
  eventsError_adviceReduction)

/-- **The memory stream's events**, in schedule order: the image batch, the advice batch, then
the value batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def streamEvents (full : FullShape) : List Event :=
  lift full.base.imageEvents ++ full.adviceEvents ++ lift full.base.valueEvents

/-- **The advice batch's total error**, $(1 + 2w)/2^{128}$ for $w$ word variables, or zero
without advice.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def adviceCharge (full : FullShape) : ℝ≥0∞ :=
  (full.advice.map fun advice => adviceBatchTotalError advice.logWords).getD 0

/-- The ledger's charge for the advice events is `adviceCharge`. -/
theorem eventsError_adviceEvents (full : FullShape) :
    eventsError full.adviceEvents = adviceCharge full := by
  cases h : full.advice with
  | none => simp [FullShape.adviceEvents, adviceCharge, h, eventsError]
  | some advice =>
    simp only [FullShape.adviceEvents, adviceCharge, h, Option.map_some, Option.getD_some]
    exact eventsError_adviceReduction advice

/-- **The stream's charge is the sum of the three batches' charges.** The image rows, then the
advice batch's total error, then the value rows.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem eventsError_streamEvents (full : FullShape) :
    eventsError (streamEvents full) =
      eventsError (lift full.base.imageEvents) + adviceCharge full +
        eventsError (lift full.base.valueEvents) := by
  rw [streamEvents, eventsError_append, eventsError_append, eventsError_adviceEvents]

/-- **The stream's events are one block of the full schedule**, between the memory-read and
bytecode batches.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem streamEvents_infix_schedule (full : FullShape) :
    streamEvents full <:+: full.schedule := by
  refine ⟨full.frontEvents ++ full.registrationEvents ++ full.keccakEvents ++ full.outerEvents ++
    full.slotEvents ++ full.cycleEvents ++ full.readEvents,
    full.bytecodeEvents ++ full.reductionEvents ++ full.openingEvents, ?_⟩
  simp only [streamEvents, FullShape.schedule, List.append_assoc]

/-- **The stream's charge is part of the full ledger's error.**
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem eventsError_streamEvents_le_ledgerError (full : FullShape) :
    eventsError (streamEvents full) ≤ full.ledgerError :=
  eventsError_le_ledgerError_of_infix full (streamEvents_infix_schedule full)

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
