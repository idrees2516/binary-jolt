import BinaryJoltQed.Piop.Stages.Cycles.ReduceCert
import BinaryJoltQed.Piop.Stages.OpeningsCert

/-!
# Example: the final cycle reduction, then the column opening

This file composes the final cycle reduction `reduce.cycles` (`Stages/Cycles/Reduce.lean`) with
the column opening `open.columns` (`Stages/Openings.lean`), whose notation it uses. The block
`cyclesThenOpenings` is

```
protocol
  input x
  run y ← fun _ => (cycleReductionStage view shape).script x
  run u, oracles o ← fun _ => (columnOpeningStage view shape oracle).script y
  output u, oracles o
```

* `x` holds the input claims of `reduce.cycles` (`CycleInputClaims`).
* The first `run` reduces them to the column values `C_y = Trace(r₆, y)` and, when the family
  defers, the family endpoint (`CycleOutputClaims`).
* The second `run` closes those claims against the oracles of the trace commitment, by the
  direct or the deferred opening as the public shape selects. The direct opening folds the
  sheets and draws the column point before its check.

The oracles stand for the commitment opening, and the compiler to WHIR is outside the model, as
in `Stages/Openings.lean`. Rust's `open` stage also opens the static faces and the auxiliary and
advice commitments, which this example does not model.

## Main definitions

* `cyclesThenOpeningsStage`, `cyclesThenOpenings`: the two stages in sequence, and its block.
* `cyclesThenOpeningsTranscript`: its transcript, from those of the two stages.

## Main statements

* `cyclesThenOpenings_eq_script`: the block is the script of the stage.
* `eval_cyclesThenOpenings`: the verifier's checks on a full transcript, in transcript order.
* `cyclesThenOpenings_cert`: the composition is certified from `CycleInputClaims` to nothing
  pending, with the sum of the two stages' errors.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Hosted
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {admitted : Admitted} {O : OracleBundle} (view : TableView admitted O)
  (shape : CycleBatchShape admitted) (oracle : TraceOracle view)

/-- **`reduce.cycles`, then `open.columns`**: the column opening reads the output of the final
cycle reduction as it is. -/
def cyclesThenOpeningsStage : Stage O (CycleInput view shape) Unit :=
  (cycleReductionStage view shape).seq (columnOpeningStage view shape oracle) id

/-- **The block of the composition**: `reduce.cycles`, then `open.columns` on its output. -/
def cyclesThenOpenings : Choreo.OracleScript (CycleInput view shape) O Unit O
    (cyclesThenOpeningsStage view shape oracle).spec Unit Unit :=
  protocol
    input x
    run y ← fun _ => (cycleReductionStage view shape).script x
    run u, oracles o ← fun _ => (columnOpeningStage view shape oracle).script y
    output u, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem cyclesThenOpenings_eq_script :
    cyclesThenOpenings view shape oracle = (cyclesThenOpeningsStage view shape oracle).script :=
  rfl

/-- **The transcript of the composition**: the transcript of `reduce.cycles` (`θ`, `β`, its
rounds and `C`, `cycleTranscript`), then that of `open.columns` (`δ`, `α`, the column rounds and
`a` with a deferred family, the sheet challenges `π` and `ρ_col` without,
`columnOpeningTranscript`). -/
def cyclesThenOpeningsTranscript (θ : CycleCoefficients shape)
    (β : CycleBatchMember shape.familyCount.isSome → F128)
    (cycleRounds : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) (δ : Fin view.traceColumns → F128) (α : F128)
    (columnRounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128)
    (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    OracleTranscript (cyclesThenOpeningsStage view shape oracle).spec :=
  (cycleReductionStage view shape).seqTranscript (columnOpeningStage view shape oracle)
    (cycleTranscript view shape θ β cycleRounds C)
    (columnOpeningTranscript view shape oracle δ α columnRounds a π ρ)

/-- **The verifier's checks**, in transcript order: those of `reduce.cycles`
(`eval_cycleReduction`), then those of `open.columns` on its output (`eval_columnOpeningStage`).
It outputs nothing and keeps the committed data. -/
theorem eval_cyclesThenOpenings (x : CycleInput view shape) (d : O.Data)
    (θ : CycleCoefficients shape) (β : CycleBatchMember shape.familyCount.isSome → F128)
    (cycleRounds : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) (δ : Fin view.traceColumns → F128) (α : F128)
    (columnRounds : OracleTranscript (columnBatch view shape).roundsSpec) (a : F128)
    (π : Fin view.logTraceSheets → F128) (ρ : Fin 8 → F128) :
    (cyclesThenOpenings view shape oracle x).eval d
        (cyclesThenOpeningsTranscript view shape oracle θ β cycleRounds C δ α columnRounds a π ρ) =
      let cycles :=
        (cycleReduction view shape x).eval d (cycleTranscript view shape θ β cycleRounds C)
      let opening := ((columnOpeningStage view shape oracle).script cycles.2.1).eval d
        (columnOpeningTranscript view shape oracle δ α columnRounds a π ρ)
      (cycles.1 ++ opening.1, (), d) := by
  rw [cyclesThenOpenings_eq_script, cyclesThenOpeningsTranscript, cycleReduction_eq_script]
  exact eval_runThenRun (cycleReductionStage_cert view shape)
    (columnOpeningStage_cert view shape oracle) id (fun _ z => z) x d
    (cycleTranscript view shape θ β cycleRounds C)
    (columnOpeningTranscript view shape oracle δ α columnRounds a π ρ)

/-- **The composition is certified**: from true input claims of `reduce.cycles` every honest run
accepts, and from false ones a run accepts only through a bad challenge of one of the two
stages. The error is that of `reduce.cycles` plus that of `open.columns`. -/
theorem cyclesThenOpenings_cert :
    (cyclesThenOpeningsStage view shape oracle).Cert ∧
      (cyclesThenOpeningsStage view shape oracle).errBound =
        (2 + admitted.logT * cycleDegree admitted : ℝ≥0∞) / Fintype.card F128 +
          if familyDeferred view shape then
            (2 + 2 * openingRounds view : ℝ≥0∞) / Fintype.card F128
          else (view.logTraceSheets + 1 : ℝ≥0∞) / Fintype.card F128 :=
  ⟨Stage.Cert.seq (cycleReductionStage_cert view shape) (columnOpeningStage_cert view shape oracle)
      fun y d => (cycleReductionStage_post view shape y d).trans
        (columnOpeningStage_pre view shape oracle y d).symm,
    congrArg₂ (· + ·) (cycleReductionStage_errBound view shape)
      (columnOpeningStage_errBound view shape oracle)⟩

end BinaryJoltQed.Piop.Stages.Examples
