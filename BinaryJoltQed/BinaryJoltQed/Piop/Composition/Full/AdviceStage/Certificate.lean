import BinaryJoltQed.Piop.Composition.Full.AdviceStage.Soundness
import BinaryJoltQed.Piop.Memory.Value.Proofs.Genesis
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The advice stage's certificate and its use in the genesis term

The advice stage hands two things on. The advice opening receives the column claim. The value
batch receives the evaluation $e$ as the advice part of the genesis term.

What acceptance gives. Let the committed table encode an advice RAM $A$, and let the opening's
partials be true. Then $e = \tilde A(a, p)$ at the batch's input point, except after a bad
challenge of the batch. `CheckedConfig.adviceEvalAt_eq_mleAt` turns the table's evaluation into
the RAM's.

How the value batch uses it. The genesis term adds $e$ to the input and image evaluations. With
$e = \tilde A(a, p)$, the genesis term is the evaluation of the RAM that holds all three
(`genesisTerm_eq_mleAt`).

How the value batch reads $e$. The value batch must read $e$ and the same point from this
stage's output. Rust passes them directly
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). `ValueReadsAdvice` names that
wiring. The memory stream proves it for its advice step (`MemoryStream.adviceStep_valueReadsAdvice`)
and uses it for the genesis term (`MemoryStream.genesisTerm_eq_of_streamRight`).

## How the advice and image stages enter the host

The advice batch and the image batch enter the host as host stages beside the add-ons, not as
`Addon`-like values. The reason is the Rust control flow. Both batches run inside the memory
stream, between `memory.read` and `memory.value` (`stream.rs::verify`, `:55`, `:63`). None of the
four add-on exchanges sits there: `beforeOuter`, `beforeSlots`, `afterCycles` and
`beforeBytecode` (`ExtensionSlots`). The two batches put no members, gathers, providers or claims
into a shared batch. The advice batch runs its own Sum-check with no batching coefficient
(`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`). The image batch runs
Rust's hosted batch with its one member
(`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream`), and the
hosted batch draws one batching coefficient for each member
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`). The ledger charges that
draw as the image batch's batching row. Their outputs go to the host's own value batch, as parts
of the genesis term (`stream.rs::verify`, `:92`, `:95`). No add-on reads them.

Their gates also differ from an add-on's. An add-on is on when the configuration enables it. The
image batch runs when the key has a static geometry and the role has no input. The advice batch
runs when the proof has advice and starts from genesis. Both gates are facts of the shape.

So each is a host step with its own error and its own `Router.Slots.Checked` certificate, as
`adviceStage_checked` and `MemoryStream.imageStep_checked` give. The memory
stream composes them (`MemoryStream.memoryStreamChecked`). The advice batch's error is the
shape's charge (`advice_path_error_le_ledgerError`).

## Main definitions

* `InitialAdviceWrong`: true partials and an evaluation that is not the advice RAM's.
* `ValueReadsAdvice`: the value batch reads this stage's evaluation at this stage's point.

## Main statements

* `adviceStage_checked`: the segment certificate of the advice batch at one input.
* `stagesThenAdvice_initialAdvice_round_by_round_sound`: the bound after any earlier stages.
* `genesisTerm_eq_of_initialAdviceRight`: outside the bad event, the genesis term is the
  starting RAM's evaluation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.AdviceStage

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Piop.Memory.Advice
open BinaryJoltQed.Piop.Memory.Value (genesisTerm genesisTerm_eq_mleAt)
open BinaryJoltQed.Piop.Composition.Full.Program (oracleVerifier_rbrSoundnessUsing_of_output_subset)

variable (checked : CheckedConfig) {R : Type}

/-- **A wrong initial advice evaluation.** The committed table encodes the advice RAM `advice`.
The partials of `output` are the table's true partials, so the advice opening accepts them. Yet
the evaluation $e$ is not $\tilde A(a, p)$ at the batch's input point.

This is the event that `adviceStage_checked` bounds.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def InitialAdviceWrong (advice : ℕ → BitVec 64) (output : OutputStatement checked.toConfig R)
    (data : checked.toConfig.Oracle.Data) : Prop :=
  checked.toConfig.Encodes data advice ∧
    output.partials = truePartials checked.toConfig data output.rowPoint (output.columnPoint 7) ∧
    output.evaluation ≠ mleAt output.input.aRam fun k => lift (advice k.val) output.input.p

variable {checked}

/-- **A wrong initial advice evaluation is a forged evaluation.** On a checked configuration
the table's evaluation is the advice RAM's (`CheckedConfig.adviceEvalAt_eq_mleAt`). -/
theorem InitialAdviceWrong.evaluationForged {advice : ℕ → BitVec 64}
    {output : OutputStatement checked.toConfig R} {data : checked.toConfig.Oracle.Data}
    (wrong : InitialAdviceWrong checked advice output data) :
    EvaluationForged checked.toConfig output data := by
  obtain ⟨encodes, partials, ne⟩ := wrong
  refine ⟨?_, partials⟩
  rw [checked.adviceEvalAt_eq_mleAt data advice encodes]
  exact ne

variable (checked)

/-- **The segment certificate of the advice stage at one input.** At every input `x` and data
`d`, the batch ends with a wrong initial advice evaluation only after a bad challenge. The errors
are those of `adviceRoundError`.

How to read the Lean: `Router.Slots.Checked s d state post err` is a round-by-round tree for one
run of `s`. Its root state is `state`, here `False`, so the bound needs no premise. Its leaves ask
for the verifier's checks and `post`. Host certificates compose with `Router.Slots.Checked.bind`.

Why it holds: `adviceBatch_evaluationForged_round_by_round_sound` bounds the forged event, and a
wrong initial evaluation is forged (`InitialAdviceWrong.evaluationForged`).
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem adviceStage_checked (advice : ℕ → BitVec 64) (x : InputStatement checked.toConfig R)
    (d : checked.toConfig.Oracle.Data) :
    Router.Slots.Checked («protocol» checked.toConfig R x) d False
      (fun output data => InitialAdviceWrong checked advice output data)
      (adviceRoundError checked.toConfig.region.logWords) :=
  Router.Slots.Checked.of_sound
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      (adviceBatch_evaluationForged_round_by_round_sound checked (R := R)))
    (fun outside => outside) fun _ wrong => wrong.evaluationForged

/-- **Earlier stages followed by the advice batch: the initial advice costs only the batch's
error.** Take any advice RAM `advice`. The earlier stages and the batch end with a wrong initial
advice evaluation only after a bad challenge. A challenge of `earlier` costs 0, one of the batch
`adviceRoundError`.

What it gives the value batch: outside this event, $e$ is the advice RAM's evaluation at the
read point. `genesisTerm_eq_of_initialAdviceRight` turns that into the starting RAM.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem stagesThenAdvice_initialAdvice_round_by_round_sound (advice : ℕ → BitVec 64)
    {StmtIn : Type} {In : OracleBundle} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    (earlier : Choreo.OracleScript StmtIn In (InputStatement checked.toConfig R)
      checked.toConfig.Oracle p) :
    (Choreo.oracleVerifier fun stmt =>
        (earlier stmt).bind («protocol» checked.toConfig R)).rbrSoundness ∅
      {output | InitialAdviceWrong checked advice output.1 output.2}
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p
        (fun _ => adviceProtocolSpec checked.toConfig.region.logWords) (fun _ => 0)
        fun _ => adviceRoundError checked.toConfig.region.logWords) :=
  oracleVerifier_rbrSoundnessUsing_of_output_subset
    (stagesThenAdvice_evaluationForged_round_by_round_sound checked earlier)
    fun _ wrong => wrong.evaluationForged

/-- **The value batch reads this stage's evaluation at this stage's point.** The RAM point of
the value batch is the advice batch's input point. The advice part of its genesis term is
`some e`, for $e$ the advice batch's evaluation.

Rust passes the point and $e$ directly. The memory stream's advice step satisfies it
(`MemoryStream.adviceStep_valueReadsAdvice`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:65`, `:95` -/
def ValueReadsAdvice (output : OutputStatement checked.toConfig R)
    (valuePoint : (Fin checked.toConfig.logKRam → F128) × (Fin 6 → F128))
    (genesisAdvice : Option F128) : Prop :=
  valuePoint = (output.input.aRam, output.input.p) ∧ genesisAdvice = some output.evaluation

/-- **Outside the bad event, the genesis term is the starting RAM's evaluation.** Let the table
encode the advice RAM $A$, and the partials be true. Let the event `InitialAdviceWrong` fail,
and let the value batch read this stage. Let the image scalar be the image RAM $I$'s evaluation.
Then the genesis term at the value point is the evaluation of $X \oplus A \oplus I$.

Why each premise is there:
* `encodes` and `partials` are what the opening and the encoding give.
* `right` is what `adviceStage_checked` gives, up to `adviceRoundError`.
* `reads` is the wiring `ValueReadsAdvice`.
* `hImage` is what the image stage gives.
`stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
theorem genesisTerm_eq_of_initialAdviceRight {advice : ℕ → BitVec 64}
    {output : OutputStatement checked.toConfig R} {data : checked.toConfig.Oracle.Data}
    (encodes : checked.toConfig.Encodes data advice)
    (partials : output.partials =
      truePartials checked.toConfig data output.rowPoint (output.columnPoint 7))
    (right : ¬ InitialAdviceWrong checked advice output data)
    {valuePoint : (Fin checked.toConfig.logKRam → F128) × (Fin 6 → F128)}
    {genesisAdvice : Option F128} (reads : ValueReadsAdvice checked output valuePoint genesisAdvice)
    (inputWords imageWords : Fin (2 ^ checked.toConfig.logKRam) → BitVec 64) {image : F128}
    (hImage : image = mleAt valuePoint.1 fun k => lift (imageWords k) valuePoint.2) :
    genesisTerm (mleAt valuePoint.1 fun k => lift (inputWords k) valuePoint.2) genesisAdvice image =
      mleAt valuePoint.1 fun k =>
        lift (inputWords k ^^^ advice k.val ^^^ imageWords k) valuePoint.2 := by
  obtain ⟨rfl, rfl⟩ := reads
  have truth : output.evaluation =
      mleAt output.input.aRam fun k => lift (advice k.val) output.input.p := by
    by_contra ne
    exact right ⟨encodes, partials, ne⟩
  exact genesisTerm_eq_mleAt inputWords (fun k => advice k.val) imageWords _ image _ _
    (by simpa using truth) hImage

end BinaryJoltQed.Piop.Composition.Full.AdviceStage
