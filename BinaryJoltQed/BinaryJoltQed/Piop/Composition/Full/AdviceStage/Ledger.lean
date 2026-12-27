import BinaryJoltQed.Piop.Composition.Full.AdviceStage.Sites
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule
import BinaryJoltQed.Piop.Ledger.Proofs.Full.KeccakTicks

/-!
# The advice stage's error against the full ledger

The full ledger charges the advice batch as one list of events (`AdviceShape.reductionEvents`).
It charges each round at degree two and the column point at loss one. This module proves that
the charge is exactly the batch's total error `adviceBatchTotalError`. So the stage's error
along any execution is at most what the ledger charges for it.

The match is of totals, not of nodes. No theorem here bounds the error of one challenge by the
ledger node at its position (`Composition.Full.ledgerError`). A round-by-round composition that
reads each challenge's error from the ledger needs that bound.

The ledger matches Rust here. Rust prices no advice draw in a coverage table. Its rounds grind
by the plain round law, and its column point is a plain draw (`Sites.lean`). The ledger charges
the same draws at the same losses. There is no difference to report.

The advice opening's draws (`Shape.adviceOpening`) enter the full ledger as WHIR draws. Their
guard is not priced, so they add no node to `FullShape.ledgerError`. The WHIR analysis prices
them. The advice stage's error does not include them.

## Main statements

* `eventsError_adviceReduction`: the ledger's charge for the batch is `adviceBatchTotalError`.
* `advice_path_error_le_reductionEvents`: the stage's error is at most that charge.
* `eventsError_adviceEvents_le_ledgerError`: that charge is part of the full ledger.
* `advice_path_error_le_ledgerError`: the stage's error is at most the full ledger's error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.AdviceStage

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Piop.Ledger (fieldSize group phaseLoss)
open BinaryJoltQed.Piop.Ledger.Full (AdviceShape FullShape Event Site Stage draw sumcheck
  eventsError eventsError_append eventsError_sumcheck eventsError_le_ledgerError_of_infix
  fieldSize_eq_natCast)
open BinaryJoltQed.Piop.Memory.Advice (CheckedConfig adviceProtocolSpec adviceRoundError)

/-- The absorbed evaluation, the terminal check and the absorbed columns cost nothing. -/
private theorem eventsError_absorbsAndCheck :
    eventsError [.absorb .adviceEvaluation] = 0 ∧
      eventsError [.check .adviceTerminal, .absorb .adviceColumns] = 0 := by
  simp [eventsError, Event.nodes]

/-- **The ledger charges the column point $1/q$.** It is a plain draw of one column-point group
of eight coordinates, at loss one.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
theorem eventsError_adviceColumns :
    eventsError (draw .adviceColumns .plain (group (.columnPoint 8) 0)) = 1 / fieldSize := by
  have loss : phaseLoss (group (.columnPoint 8) 0) = 1 := by decide
  have coordinates : Ledger.Epoch1.coordinates (group (.columnPoint 8) 0) ≠ 0 := by decide
  simp only [eventsError, draw, coordinates, ite_false, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Event.nodes, Ledger.Full.Squeeze.nodes, Ledger.Epoch1.Guard.priced, ite_true,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, loss]
  rfl

/-- **The ledger's charge for the advice batch is its total error.** For $w$ word variables the
ledger charges $2/q$ for each round and $1/q$ for the column point, $(1 + 2w)/2^{128}$ in all.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem eventsError_adviceReduction (advice : AdviceShape) :
    eventsError advice.reductionEvents = adviceBatchTotalError advice.logWords := by
  have rounds := eventsError_sumcheck .advice (List.replicate advice.logWords 2) fun _ => rfl
  rw [AdviceShape.reductionEvents, eventsError_append, eventsError_append,
    ← List.singleton_append, eventsError_append, rounds, eventsError_adviceColumns,
    eventsError_absorbsAndCheck.1, eventsError_absorbsAndCheck.2, List.sum_replicate,
    fieldSize_eq_natCast, adviceBatchTotalError]
  simp only [smul_eq_mul, zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [ENNReal.div_add_div_same]
  congr 1
  ring

/-- **The advice stage's error is at most the ledger's charge for the batch.** The ledger's
advice shape must have the batch's number of word variables.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem advice_path_error_le_reductionEvents (checked : CheckedConfig) (advice : AdviceShape)
    (words : advice.logWords = checked.shape.logWords)
    (path : Path (adviceProtocolSpec checked.toConfig.region.logWords)) :
    ∑ node ∈ challengeNodesOn oracleRoles (adviceProtocolSpec checked.toConfig.region.logWords)
        path, adviceRoundError checked.toConfig.region.logWords node
      ≤ eventsError advice.reductionEvents := by
  have same : checked.toConfig.region.logWords = advice.logWords :=
    checked.shape.toRegion_logWords.trans words.symm
  rw [eventsError_adviceReduction, ← same]
  exact advice_path_error_le_total _ path

/-- **The advice batch's charge is part of the full ledger.** The full schedule lists the advice
events between the image and value batches. So their charge is at most the ledger's error.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem eventsError_adviceEvents_le_ledgerError (full : FullShape) :
    eventsError full.adviceEvents ≤ full.ledgerError := by
  refine eventsError_le_ledgerError_of_infix full ?_
  unfold FullShape.schedule
  exact ((((List.suffix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix).trans
    (List.prefix_append _ _).isInfix).trans (List.prefix_append _ _).isInfix).trans
    (List.prefix_append _ _).isInfix

/-- **The advice stage's error is at most the full ledger's error.** The full shape has advice,
with the batch's number of word variables.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem advice_path_error_le_ledgerError (checked : CheckedConfig) (full : FullShape)
    (advice : AdviceShape) (present : full.advice = some advice)
    (words : advice.logWords = checked.shape.logWords)
    (path : Path (adviceProtocolSpec checked.toConfig.region.logWords)) :
    ∑ node ∈ challengeNodesOn oracleRoles (adviceProtocolSpec checked.toConfig.region.logWords)
        path, adviceRoundError checked.toConfig.region.logWords node
      ≤ full.ledgerError := by
  have events : full.adviceEvents = advice.reductionEvents := by
    simp [FullShape.adviceEvents, present]
  exact (advice_path_error_le_reductionEvents checked advice words path).trans
    (events ▸ eventsError_adviceEvents_le_ledgerError full)

end BinaryJoltQed.Piop.Composition.Full.AdviceStage
