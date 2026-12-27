import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Certificate
import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Carry

/-!
# The memory stream's image and advice steps: certificates and outputs

The stream's certificate composes three step certificates. This module gives the first two.

Each step has one bad event. The image step's is a forged image claim: true partials and a wrong
claim (`ImageForged`). The advice step's is a wrong initial advice evaluation (`AdviceWrong`). A
step that is off has no bad event.

The composition also needs what each step returns on every transcript. Both steps keep the
oracle data and the read record. The image step's output point is the read point. The advice
step's input point is the read point too.

## Main definitions

* `ImageForged`, `AdviceWrong`: the two steps' bad events on a stream record.

## Main statements

* `adviceBatch_eval_data`: the advice batch keeps its oracle data.
* `imageStep_checked`, `adviceStep_checked`: each step reaches its bad event only after a bad
  challenge.
* `imageStep_eval_facts`, `adviceStep_eval_facts`: what each step returns.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Piop.Memory.Image (imageBatch_output)
open BinaryJoltQed.Piop.Memory.Advice (AdviceConfig InputStatement adviceProtocolSpec
  columnsProtocolSpec)
open BinaryJoltQed.Piop.Memory.Bytecode (quadraticCodec)
open BinaryJoltQed.Piop.Memory.Value (UpstreamView)
open BinaryJoltQed.Piop.Composition.Full.Program (imageForgedOutput
  imageBatch_forgery_round_by_round_sound)
open BinaryJoltQed.Piop.Composition.Full.AdviceStage (InitialAdviceWrong adviceStage_checked)

open BinaryJoltQed.Piop.Memory.Advice (afterEvaluation sumcheck_data)

/-- **The advice batch keeps its oracle data.** On every input, data and transcript, the batch
returns the committed data it started from.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem adviceBatch_eval_data (config : AdviceConfig) {R : Type} (x : InputStatement config R)
    (d : config.Oracle.Data) (tr : OracleTranscript (adviceProtocolSpec config.region.logWords)) :
    ((Memory.Advice.«protocol» config R x).eval d tr).2.2 = d := by
  obtain ⟨e, rest⟩ := tr
  change ((afterEvaluation config x e).eval d rest).2.2 = d
  unfold afterEvaluation
  rw [← Generic.Transcript.append_split (quadraticCodec.sumcheckProtocolSpec config.region.logWords)
    (fun _ => columnsProtocolSpec) rest]
  erw [Choreo.eval_bind]
  exact sumcheck_data config x.aRam x.p _ d _

variable {s : StreamConfig} {R : Type}

/-- **A forged image claim in a stream record.** The image batch ran. Its partials are the
committed table's, yet its claim is not the table's image sum at its point.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def ImageForged (record : StreamRecord s R) (data : s.value.Oracle.Data) : Prop :=
  ∃ out, record.image = some out ∧ (out, data) ∈ imageForgedOutput s.imageView

/-- **A wrong initial advice evaluation in a stream record.** The advice batch ran, and its output
is a wrong initial advice evaluation for the advice RAM `advice` (`InitialAdviceWrong`).
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def AdviceWrong (advice : ℕ → BitVec 64) (record : StreamRecord s R)
    (data : s.value.Oracle.Data) : Prop :=
  ∃ out, record.advice = some out ∧ InitialAdviceWrong s.checked advice out data

/-- **The image step forges a claim only after a bad challenge.** The errors are `imageErrors`.
Without the image batch, the record has no image output, so there is nothing to forge.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageStep_checked (view : UpstreamView s.value R) (hasImage : Bool) (record : R)
    (d : s.value.Oracle.Data) :
    Router.Slots.Checked (imageStep view hasImage record) d False ImageForged
      (imageErrors s hasImage) := by
  cases hasImage with
  | false => exact Router.Slots.Checked.impossible fun _ ⟨_, none_eq, _⟩ => nomatch none_eq
  | true =>
    refine Router.Slots.Checked.bind
      (mid := fun out data => (out, data) ∈ imageForgedOutput s.imageView)
      (Router.Slots.Checked.of_sound ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
        (imageBatch_forgery_round_by_round_sound s.imageView)) (fun h => h) fun _ forged => forged)
      fun out data => ⟨.done fun outside ⟨_, _, some_eq, forged⟩ => ?_⟩
    obtain rfl := Option.some.inj some_eq
    exact outside forged

/-- **The advice step reaches a wrong initial advice evaluation only after a bad challenge.** The
errors are `adviceErrors`. The record must come without an advice output (`fresh`), as the image
step leaves it. Then without the advice batch there is nothing to get wrong.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem adviceStep_checked (view : UpstreamView s.value R) (hasAdvice : Bool)
    (advice : ℕ → BitVec 64) (record : StreamRecord s R) (fresh : record.advice = none)
    (d : s.value.Oracle.Data) :
    Router.Slots.Checked (adviceStep view hasAdvice record) d False (AdviceWrong advice)
      (adviceErrors s hasAdvice) := by
  cases hasAdvice with
  | false =>
    exact Router.Slots.Checked.impossible fun _ ⟨_, some_eq, _⟩ => nomatch fresh.symm.trans some_eq
  | true =>
    refine Router.Slots.Checked.bind
      (mid := fun out data => InitialAdviceWrong s.checked advice out data)
      (adviceStage_checked s.checked advice (adviceInput view record.read) d)
      fun out data => ⟨.done fun outside ⟨_, _, some_eq, wrong⟩ => ?_⟩
    obtain rfl := Option.some.inj some_eq
    exact outside wrong

/-- **What the image step returns.** It keeps the oracle data and the read record, and gives no
advice output. It gives an image output exactly when the image batch is on, at the read point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem imageStep_eval_facts (view : UpstreamView s.value R) (hasImage : Bool) (record : R)
    (d : s.value.Oracle.Data) (tr : OracleTranscript (imageSpec s hasImage)) :
    let out := (imageStep view hasImage record).eval d tr
    out.2.2 = d ∧ out.2.1.read = record ∧ out.2.1.advice = none ∧
      out.2.1.image.isSome = hasImage ∧
      ∀ image, out.2.1.image = some image → image.point = readPoint view record := by
  cases hasImage with
  | false => exact ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | true =>
    obtain ⟨first, rest, rfl⟩ : ∃ first rest,
        tr = Generic.Transcript.append _ (fun _ => OracleProtocolSpec.done) first rest :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    obtain ⟨point, data⟩ := imageBatch_output s.imageView (readPoint view record) d first
    dsimp only
    unfold imageStep
    erw [Choreo.eval_bind]
    refine ⟨data, rfl, rfl, rfl, fun _ h => ?_⟩
    obtain rfl := Option.some.inj h
    exact point

/-- **What the advice step returns.** On a record without an advice output, it keeps the oracle
data, the read record and the image output. It gives an advice output exactly when the advice
batch is on, whose input is the read point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem adviceStep_eval_facts (view : UpstreamView s.value R) (hasAdvice : Bool)
    (record : StreamRecord s R) (fresh : record.advice = none) (d : s.value.Oracle.Data)
    (tr : OracleTranscript (adviceSpec s hasAdvice)) :
    let out := (adviceStep view hasAdvice record).eval d tr
    out.2.2 = d ∧ out.2.1.read = record.read ∧ out.2.1.image = record.image ∧
      out.2.1.advice.isSome = hasAdvice ∧
      ∀ a, out.2.1.advice = some a → a.input = adviceInput view record.read := by
  obtain ⟨read, image, adv, pv⟩ := record
  subst fresh
  cases hasAdvice with
  | false => exact ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | true =>
    have data : ((adviceStep view true ⟨read, image, none, pv⟩).eval d tr).2.2 = d := by
      rw [← Generic.Transcript.append_split _ (fun _ => OracleProtocolSpec.done) tr]
      erw [Choreo.eval_bind]
      exact adviceBatch_eval_data _ _ _ _
    obtain ⟨out, after, input⟩ := adviceStep_eval view ⟨read, image, none, pv⟩ d tr
    dsimp only
    rw [after]
    refine ⟨data, rfl, rfl, rfl, fun _ h => ?_⟩
    obtain rfl := Option.some.inj h
    exact input

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
