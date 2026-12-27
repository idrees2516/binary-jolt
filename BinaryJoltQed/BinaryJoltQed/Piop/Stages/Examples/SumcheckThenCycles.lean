import BinaryJoltQed.Piop.Stages.Sumcheck
import BinaryJoltQed.Piop.Stages.Cycles.ReduceCert

/-!
# Example: a Sum-check, then the final cycle reduction

This file is an example of the form of a protocol over the stage layer, not a slice of Binary
Jolt's verifier: no stage of the verifier runs a Sum-check over an arbitrary polynomial `f` right
before the final cycle reduction. It shows a block whose second stage reads claims that the first
stage does not touch, so that the block keeps them in scope while the first stage runs. The two
stages run over one committed trace table. The input holds two groups of claims: a sum claim
`∑_{x ∈ {0,1}ⁿ} f(x) = v` about a polynomial `f` of the committed data, and the input claims of
the final cycle reduction (`Stages/Cycles/Reduce.lean`, whose notation this file uses).

1. `sumcheck`: the Sum-check reduces the sum claim to the evaluation claim `f(r) = v'`.
2. `cycleReductionStage`: the final cycle reduction reduces its input claims to the column
   values `C_y = Trace(r₆, y)` and the family endpoint.

```
protocol
  input c
  run ev ← fun _ => (sumcheck f b).script c.sum
  run out, oracles o ← fun _ => (cycleReductionStage view shape).script c.cycles
  output ⟨ev, out⟩, oracles o
```

The input `c` stays in scope while the Sum-check runs, and the cycle reduction reads its claims
`c.cycles` from there: the `fun _ =>` of each `run` line ignores the output of the line above,
because each stage reads its claims by name. Claims exist as records only at the input and the
output of the protocol.

## Main definitions

* `SumAndCycleClaims`, `SumAndCycleClaims.Holds`: the claims before the protocol.
* `EvalAndColumnClaims`, `EvalAndColumnClaims.Holds`: the claims after the protocol.
* `sumcheckThenCyclesSpec`, `sumcheckThenCyclesTranscript`: the messages and challenges of the
  protocol, and its transcript from those of the two stages.
* `sumcheckThenCycles`: the protocol, one `protocol` block.
* `sumcheckThenCyclesStage`: the protocol as a stage, whose script is the block.

## Main statements

* `sumcheckThenCycles_eq_bind`: the block is the Sum-check bound to the cycle reduction, by
  `rfl`.
* `eval_sumcheckThenCycles`: the verifier makes the Sum-check's checks, then the cycle
  reduction's (`eval_cycleReduction`), and outputs both stages' outputs.
* `sumcheckThenCycles_cert`: the protocol is perfectly complete and round-by-round sound, with
  total error at most `n · b / |F| + (2 + logT · D) / |F|`.

## Implementation notes

The cycle reduction's input claims speak about the committed data, which the Sum-check keeps.
The certificate therefore runs the Sum-check with those claims beside its own
(`Stage.Cert.soundAt_beside`), and then the cycle reduction with the evaluation claim beside
its own.

## References

* `crates/binary-jolt-verifier/src/sumcheck.rs::RoundEvidence::reduce` (lines 32-46), the
  Sum-check rounds.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_in` (lines 353-371),
  the final cycle reduction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp
open Hosted
open Sumcheck (sumcheckChallenges sumcheckTarget)
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation

variable {n : ℕ} {admitted : Admitted} {O : OracleBundle} (f : O.Data → MvPolynomial (Fin n) F128)
  (b : ℕ) (view : TableView admitted O) (shape : CycleBatchShape admitted)

/-- **The claims before the protocol**: a sum claim and the cycle reduction's input. -/
structure SumAndCycleClaims (view : TableView admitted O) (shape : CycleBatchShape admitted) where
  /-- The sum claim `∑_{x ∈ {0,1}ⁿ} f(x) = v`. -/
  sum : SumClaim
  /-- The claimed values and points of the cycle reduction's input claims
  (`CycleInputClaims`). -/
  cycles : CycleInput view shape

/-- **The claims after the protocol**: the evaluation claim and the cycle reduction's output. -/
structure EvalAndColumnClaims (n : ℕ) (view : TableView admitted O)
    (shape : CycleBatchShape admitted) where
  /-- The evaluation claim `f(r) = v'` that the Sum-check leaves. -/
  eval : EvalClaim n
  /-- The point `r₆`, the column values at `r₆` and the family endpoint
  (`CycleOutputClaims`). -/
  cycles : CycleOutput view shape

/-- The claims before the protocol hold: the sum claim and every input claim of the cycle
reduction. -/
def SumAndCycleClaims.Holds (c : SumAndCycleClaims view shape) (d : O.Data) : Prop :=
  c.sum.Holds f d ∧ CycleInputClaims view shape c.cycles d

/-- The claims after the protocol hold: the evaluation claim and every output claim of the cycle
reduction. -/
def EvalAndColumnClaims.Holds (c : EvalAndColumnClaims n view shape) (d : O.Data) : Prop :=
  c.eval.Holds f d ∧ CycleOutputClaims view shape c.cycles d

/-- **The messages and challenges of the protocol**: the Sum-check's, then the cycle
reduction's. -/
abbrev sumcheckThenCyclesSpec : OracleProtocolSpec :=
  (sumcheck f b).spec.append fun _ => (cycleReductionStage view shape).specThenOutput

/-- **The transcript of the protocol**: the Sum-check's transcript `tr₁`, then the cycle
reduction's member coefficients `θ`, batching coefficients `β`, rounds `tr₂` and column values
`C`. -/
def sumcheckThenCyclesTranscript (tr₁ : OracleTranscript (sumcheck f b).spec)
    (θ : CycleCoefficients shape) (β : CycleBatchMember shape.familyCount.isSome → F128)
    (tr₂ : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) :
    OracleTranscript (sumcheckThenCyclesSpec f b view shape) :=
  Generic.Transcript.append _ (fun _ => _) tr₁
    (Generic.Transcript.append _ (fun _ => _) (cycleTranscript view shape θ β tr₂ C) ⟨⟩)

/-- **The protocol**: the Sum-check reduces the sum claim to an evaluation claim, then the final
cycle reduction reduces its input claims to the column values at `r₆`. -/
def sumcheckThenCycles : Choreo.OracleScript (SumAndCycleClaims view shape) O
    (EvalAndColumnClaims n view shape) O (sumcheckThenCyclesSpec f b view shape) Unit Unit :=
  protocol
    input c
    run ev ← fun _ => (sumcheck f b).script c.sum
    run out, oracles o ← fun _ => (cycleReductionStage view shape).script c.cycles
    output ⟨ev, out⟩, oracles o

/-- **The block is the Sum-check bound to the cycle reduction**, by definition. -/
theorem sumcheckThenCycles_eq_bind :
    sumcheckThenCycles f b view shape = fun c =>
      ((sumcheck f b).script c.sum).bind fun ev =>
        ((cycleReductionStage view shape).script c.cycles).bind fun out =>
          outputLine ⟨ev, out⟩ :=
  rfl

/-- **The verifier's checks**, in transcript order. On the Sum-check's transcript `tr₁`, then the
cycle reduction's member coefficients `θ`, batching coefficients `β`, rounds `tr₂` and column
values `C`, the verifier makes the Sum-check's checks (`sumcheckChecks`), then the cycle
reduction's, which `eval_cycleReduction` writes out. It outputs the Sum-check's evaluation claim
(`sumcheckOutput`) with the cycle reduction's output claims, and keeps the committed data. The
round checks of both Sum-checks hold on every transcript for `b ≥ 1` (`sumcheckChecks_holds`,
`roundChecks_decodeRounds`), since the verifier recovers the coefficient of `X` from the target;
the tests are the evaluation claim and the cycle reduction's terminal check. -/
theorem eval_sumcheckThenCycles (c : SumAndCycleClaims view shape) (d : O.Data)
    (tr₁ : OracleTranscript (sumcheck f b).spec) (θ : CycleCoefficients shape)
    (β : CycleBatchMember shape.familyCount.isSome → F128)
    (tr₂ : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128) :
    (sumcheckThenCycles f b view shape c).eval d
        (sumcheckThenCyclesTranscript f b view shape tr₁ θ β tr₂ C) =
      let cycles := ((cycleReductionStage view shape).script c.cycles).eval d
        (cycleTranscript view shape θ β tr₂ C)
      (sumcheckChecks n b c.sum tr₁ ++ cycles.1,
        ⟨sumcheckOutput n b c.sum tr₁, cycles.2.1⟩, d) := by
  rw [sumcheckThenCycles_eq_bind, sumcheckThenCyclesTranscript]
  erw [Choreo.eval_bind, eval_sumcheck]
  dsimp only
  rw [← cycleReduction_eq_script]
  erw [Choreo.eval_bind, eval_cycleReduction]
  dsimp only
  exact Prod.ext (congrArg (_ ++ ·) (List.append_nil _)) rfl

/-- **The protocol as a stage**: the block, from the sum claim and the cycle reduction's input
to the evaluation claim and the column claims. Each challenge is charged by the stage that
draws it. -/
def sumcheckThenCyclesStage :
    Stage O (SumAndCycleClaims view shape) (EvalAndColumnClaims n view shape) where
  spec := sumcheckThenCyclesSpec f b view shape
  script := sumcheckThenCycles f b view shape
  Pre := SumAndCycleClaims.Holds f view shape
  Post := EvalAndColumnClaims.Holds f view shape
  err := (sumcheck f b).errThen (cycleReductionStage view shape).errThenOutput
  errBound := (sumcheck f b).errBound + (cycleReductionStage view shape).errBound

/-- **The protocol is certified**, for a polynomial `f` of degree at most `b ≥ 1` in each
variable. From true input claims every honest run accepts with a true evaluation claim and true
column claims. From false input claims, false either in the sum claim or in a claim of the cycle
reduction, a run ends with true output claims only through a bad challenge. The errors along a
run sum to at most `n · b / |F| + (2 + logT · D) / |F|`. -/
theorem sumcheckThenCycles_cert (pos : 1 ≤ b) (deg : ∀ d i, (f d).degreeOf i ≤ b) :
    (sumcheckThenCyclesStage f b view shape).Cert ∧
      (sumcheckThenCyclesStage f b view shape).errBound =
        n * (((b : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) +
          (2 + admitted.logT * cycleDegree admitted : ℝ≥0∞) / Fintype.card F128 := by
  have sum := sumcheck_cert f b pos deg
  have cycles := cycleReductionStage_cert view shape
  refine ⟨Stage.Cert.of_inputs ?_ ?_ ?_ ?_,
    congrArg ((sumcheck f b).errBound + ·) (cycleReductionStage_errBound view shape)⟩
  · exact fun c d => eval_bind_keeps (sum.keeps c.sum d) fun _ =>
      eval_bind_keeps (cycles.keeps c.cycles d) fun _ _ => rfl
  · intro c d ⟨sumPre, cyclesPre⟩
    refine CompleteAt.bind (sum.completeAt sumPre) fun e d' reduced => ?_
    obtain ⟨rfl, evalPost⟩ := reduced
    refine CompleteAt.bind (cycles.completeAt cyclesPre) fun out d'' reduced => ?_
    obtain ⟨rfl, columnPost⟩ := reduced
    exact completeAt_output ⟨rfl, evalPost, columnPost⟩
  · intro c d
    refine SoundAt.bind_of_accepts
      (sum.soundAt_beside (CycleInputClaims view shape c.cycles) c.sum d) fun tr _ => ?_
    refine SoundAt.bind_of_accepts
      (SoundAt.weaken (cycles.soundAt_beside
        (EvalClaim.Holds f ((sumcheck f b).script c.sum |>.eval d tr).2.1) c.cycles _)
        (fun h => ⟨h.2, h.1⟩) fun _ _ h => h)
      fun _ _ => soundAt_output fun h => ⟨h.2, h.1⟩
  · exact sum.sum_errThen_le cycles.sum_errThenOutput_le

end BinaryJoltQed.Piop.Stages.Examples
