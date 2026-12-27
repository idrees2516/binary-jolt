import BinaryJoltQed.Piop.Composition.Full.AdviceStage.Sites
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.ValueForgery

/-!
# The advice batch as a stage with its own error

The advice batch takes the RAM point of `memory.read` and returns the prover's evaluation $e$.
`memory.value` adds $e$ to the genesis term. The advice opening later checks the batch's
partials against the committed advice table.

The bad event of the stage is a forged evaluation. The partials are the committed table's true
partials. Yet $e$ is not the advice evaluation at the batch's own input point. The opening does
not catch it. This module bounds it by the batch's own error `adviceRoundError`, from every
input. So the stages before the batch cannot help a forger. This is the form of the image
batch's bound (`readThenImage_initialImage_round_by_round_sound`).

The existing theorem `advice_round_by_round_sound` reads the evaluation through a record. The
record does not see the input point. So this module specialises it at each input separately.

## Main definitions

* `EvaluationForged`: true partials and a wrong evaluation at the batch's input point.

## Main statements

* `protocol_eval_input`: the batch passes its input on unchanged.
* `adviceBatch_evaluationForged_round_by_round_sound`: a forged evaluation only after a bad
  challenge of the batch, from every input.
* `stagesThenAdvice_evaluationForged_round_by_round_sound`: the same after any earlier stages,
  whose challenges cost 0.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.AdviceStage

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM
open BinaryJoltQed.Piop.Memory.Advice
open BinaryJoltQed.Piop.Memory.Bytecode (quadraticCodec)
open BinaryJoltQed.Piop.Memory.Bytecode.HostComposition
open BinaryJoltQed.Piop.Composition.Full.Program (oracleVerifier_rbrSoundnessUsing_empty)

open BinaryJoltQed.Piop.Memory.Advice (afterEvaluation)

/-- **A forged advice evaluation.** The partials of `output` are the true partials of the
committed table `data`. Yet the evaluation $e$ is not `adviceEvalAt` at the batch's input point.

This is the bad event of the advice stage. The advice opening does not catch it, since it checks
only the partials.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def EvaluationForged (config : AdviceConfig) {R : Type} (output : OutputStatement config R)
    (data : config.Oracle.Data) : Prop :=
  output.evaluation ≠ adviceEvalAt config output.input.aRam output.input.p data ∧
    output.partials = truePartials config data output.rowPoint (output.columnPoint 7)

/-- **The advice batch passes its input on unchanged.** On every transcript, the input field of
the batch's output is the batch's input. -/
theorem protocol_eval_input (config : AdviceConfig) {R : Type} (x : InputStatement config R)
    (d : config.Oracle.Data) (tr : OracleTranscript (adviceProtocolSpec config.region.logWords)) :
    ((«protocol» config R x).eval d tr).2.1.input = x := by
  obtain ⟨e, rest⟩ := tr
  change ((afterEvaluation config x e).eval d rest).2.1.input = x
  unfold afterEvaluation
  rw [← Generic.Transcript.append_split (quadraticCodec.sumcheckProtocolSpec config.region.logWords)
    (fun _ => columnsProtocolSpec) rest]
  erw [Choreo.eval_bind]
  rfl

/-- **The advice batch reaches a forged evaluation only after a bad challenge.** From every input
point, the batch ends with true partials and a wrong evaluation only after a bad challenge. A
round challenge costs $2/q$ and the column point $1/q$ (`adviceRoundError`).

How to read the Lean: the input language is empty, so the bound holds at every input. The output
set is `EvaluationForged`.

Why it holds: at a fixed input, read the record as "the value is not the advice evaluation at
this input's point". Then the input is outside the input language of
`advice_round_by_round_sound`. A forged output lies in its output language, since the batch
keeps its input (`protocol_eval_input`). The configuration is checked, so the rounds are Rust's.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem adviceBatch_evaluationForged_round_by_round_sound (checked : CheckedConfig) {R : Type} :
    (Choreo.oracleVerifier («protocol» checked.toConfig R)).rbrSoundness ∅
      {output | EvaluationForged checked.toConfig output.1 output.2}
      (adviceRoundError checked.toConfig.region.logWords) := by
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 (verifier_of_soundAt fun x d => ?_)
  have atInput := soundAt_of_verifier ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
    (advice_round_by_round_sound checked (R := R)
      fun _ v d' => v ≠ adviceEvalAt checked.toConfig x.aRam x.p d')) x d
  refine atInput.mono (fun wrong => (wrong rfl).elim) fun tr valid => ⟨valid.1, ?_⟩
  obtain ⟨forged, partials⟩ := valid.2
  have keeps := protocol_eval_input checked.toConfig x d tr
  refine ⟨?_, partials⟩
  rw [keeps] at forged
  exact forged

/-- **Earlier stages followed by the advice batch: a forged evaluation costs only the batch's
error.** Let `earlier` be any stages that end at the batch's input, on the committed advice data.
Then the two end with a forged evaluation only after a bad challenge. A challenge of `earlier`
costs 0. A challenge of the advice batch costs `adviceRoundError`.

How to read the Lean: the input language is empty, so the bound holds at every input of
`earlier`. In Rust, `earlier` is `memory.read`, `memory.image` and the stages before them.

Why it holds: the batch's bound holds from every input
(`adviceBatch_evaluationForged_round_by_round_sound`). So `earlier` needs only the trivial bound
into the empty language (`oracleVerifier_rbrSoundnessUsing_empty`).
`Choreo.rbrSoundnessUsing_bind` composes the two.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem stagesThenAdvice_evaluationForged_round_by_round_sound (checked : CheckedConfig)
    {R StmtIn : Type} {In : OracleBundle} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p]
    (earlier : Choreo.OracleScript StmtIn In (InputStatement checked.toConfig R)
      checked.toConfig.Oracle p) :
    (Choreo.oracleVerifier fun stmt =>
        (earlier stmt).bind («protocol» checked.toConfig R)).rbrSoundness ∅
      {output | EvaluationForged checked.toConfig output.1 output.2}
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p
        (fun _ => adviceProtocolSpec checked.toConfig.region.logWords) (fun _ => 0)
        fun _ => adviceRoundError checked.toConfig.region.logWords) := by
  have composed := Choreo.rbrSoundnessUsing_bind earlier («protocol» checked.toConfig R)
    (oracleVerifier_rbrSoundnessUsing_empty _ ⟨Choreo.uniformDraw p⟩)
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      (adviceBatch_evaluationForged_round_by_round_sound checked))
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
  simp only [Choreo.uniformDraw_append]
  exact composed

end BinaryJoltQed.Piop.Composition.Full.AdviceStage
