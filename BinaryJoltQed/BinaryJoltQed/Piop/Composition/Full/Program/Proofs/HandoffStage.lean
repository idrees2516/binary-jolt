import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.ImageCertified

/-!
# The image batch followed by the consumer of its hand-off

A deterministic premise that the reported image claim is true on accepting runs would be false.
The image batch does not give it. It only bounds the probability of reaching a forged output
(`committedImageBatch_forgery_round_by_round_sound`). This module states the form that a composed
soundness argument uses instead: the image batch is one stage of a longer verifier.

`imageBatchThen consumer` runs the image batch on the committed image face, then hands its output
to `consumer` as an `ImageHandoff`. The hand-off is that of the run
(`imageHandoffOfRun_eq_ofOutput`).
The composed verifier is round-by-round sound. Each challenge of the image batch costs its
`imageBatchError`, and each challenge of the consumer costs the consumer's error.

The consumer's premise is its own round-by-round soundness. It starts from a language of image
outputs and ends in the consumer's output language. Two forms:

* with a carried claim (`imageBatchThen_round_by_round_sound`): the consumer is sound from the
  outputs whose carried claim holds and whose partials are true (`imageCarriedOutput`);
* against forgery (`imageBatchThen_forgery_round_by_round_sound`): the consumer is sound from the
  forged outputs (`imageForgedOutput`). The composed verifier is then sound from every read point.

No theorem here identifies the consumer with the scheduled stages of Rust. A scheduled theorem still
has to do that.

## Main definitions

* `ImageHandoff.ofOutput`: the hand-off that one output of the image batch determines.
* `imageBatchThen`: the image batch followed by a consumer of the hand-off.
* `imageBatchThenError`: its round-by-round error.

## Main statements

* `imageHandoffOfRun_eq_ofOutput`: the hand-off of a run is the one of the run's output.
* `imageBatchThen_round_by_round_sound`, `imageBatchThen_forgery_round_by_round_sound`: the
  composed verifier is round-by-round sound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata)
open BinaryJoltQed.Piop.Memory.Image (ImagePoint ImageOutput imageBatch imageBatchError
  imageBatchInput imageBatchProtocolSpec imageCarriedOutput imageBatch_output
  imageBatch_round_by_round_sound)

variable {cfg : Configuration} {key : ValidMetadata cfg} {logKRam : ℕ}
  {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam}

/-! ### The hand-off of an output -/

/-- **The hand-off that one output of the image batch determines.** The output keeps the read
point and the reported claim, so it fixes the whole hand-off.

* The read point and the value point are the output's point.
* The scalar is the output's claim.

`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
def ImageHandoff.ofOutput (output : ImageOutput (committedImageShape key logKRam fits)) :
    ImageHandoff key logKRam fits where
  readPoint := output.point
  scalar := output.claim
  output := output
  valuePoint := output.point
  outputPoint := rfl
  outputClaim := rfl
  samePoint := rfl

/-- **Every hand-off is the one of its output.** The three equalities of a hand-off tie its read
point, scalar and value point to its output. -/
theorem ImageHandoff.eq_ofOutput (handoff : ImageHandoff key logKRam fits) :
    handoff = ImageHandoff.ofOutput handoff.output := by
  obtain ⟨readPoint, scalar, output, valuePoint, outputPoint, outputClaim, samePoint⟩ := handoff
  subst outputPoint
  subst outputClaim
  subst samePoint
  rfl

/-- **The hand-off of a run is the one of the run's output.** So a consumer that reads the batch's
output as a hand-off reads `imageHandoffOfRun`. -/
theorem imageHandoffOfRun_eq_ofOutput (table : CommittedTable (StaticShape.ofKey key))
    (readPoint : ImagePoint (committedImageShape key logKRam fits))
    (tr : OracleTranscript (imageBatchProtocolSpec (committedImageShape key logKRam fits))) :
    imageHandoffOfRun key logKRam fits table readPoint tr =
      ImageHandoff.ofOutput
        ((imageBatch (committedImageView key logKRam fits) readPoint).eval table tr).2.1 :=
  ImageHandoff.eq_ofOutput _

/-! ### The composed stage -/

variable {Z : Type} {Out : OracleBundle} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]

/-- **The image batch followed by a consumer of its hand-off.** From the read point, the image
batch runs on the committed image face. Its output, as a hand-off, is the consumer's input.

How to read the Lean: `consumer` is any reduction that reads a hand-off, with protocol `q`, output
statement `Z` and output oracles `Out`. In the committed program it is everything after the
image batch: the advice reduction when the run has advice, the continuation requests, then
`memory.value` and the stages after it. Continuations are out of scope here.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageBatchThen
    (consumer : Choreo.OracleScript (ImageHandoff key logKRam fits)
      (programSlot (StaticShape.ofKey key)).bundle Z Out q) :
    Choreo.OracleScript (ImagePoint (committedImageShape key logKRam fits))
      (programSlot (StaticShape.ofKey key)).bundle Z Out
      (FreeM.append (imageBatchProtocolSpec (committedImageShape key logKRam fits)) fun _ => q) :=
  fun readPoint => (imageBatch (committedImageView key logKRam fits) readPoint).bind
    fun output => consumer (ImageHandoff.ofOutput output)

/-- **The round-by-round error of the composed stage.** A challenge of the image batch costs
`imageBatchError`. A challenge of the consumer costs `consumerError`. -/
def imageBatchThenError (consumerError : ChallengeNode oracleRoles q → ℝ≥0∞) :
    ChallengeNode oracleRoles
      (FreeM.append (imageBatchProtocolSpec (committedImageShape key logKRam fits)) fun _ => q) →
      ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (imageBatchProtocolSpec (committedImageShape key logKRam fits)) (fun _ => q)
    (imageBatchError (committedImageShape key logKRam fits)) fun _ => consumerError

/-- **The composed stage is round-by-round sound, with a carried claim.** Let the consumer, reading
the hand-off of an output, be round-by-round sound from the outputs with the carried claim and true
partials. Then the image batch followed by the consumer is round-by-round sound from the read
points where the carried claim holds at the true image value.

How to read the Lean: `carried` is any claim about the read point, the image claim and the table.
The image batch passes it from its input to its output (`imageBatch_round_by_round_sound`). The
errors add up along a run: `imageBatchError`, then `consumerError`.

Why the premise is on outputs, not hand-offs: the consumer reads `ImageHandoff.ofOutput output`.
That hand-off is the run's (`imageHandoffOfRun_eq_ofOutput`).
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageBatchThen_round_by_round_sound
    (consumer : Choreo.OracleScript (ImageHandoff key logKRam fits)
      (programSlot (StaticShape.ofKey key)).bundle Z Out q)
    (carried : ImagePoint (committedImageShape key logKRam fits) → F128 →
      CommittedTable (StaticShape.ofKey key) → Prop)
    {checked : Set (Z × Out.Data)} {consumerError : ChallengeNode oracleRoles q → ℝ≥0∞}
    (consumerSound :
      (Choreo.oracleVerifier fun output => consumer (ImageHandoff.ofOutput output)).rbrSoundness
      (imageCarriedOutput (committedImageView key logKRam fits) carried) checked consumerError) :
    (Choreo.oracleVerifier (imageBatchThen consumer)).rbrSoundness
      (imageBatchInput (committedImageView key logKRam fits) carried) checked
      (imageBatchThenError consumerError) := by
  have composed := Choreo.rbrSoundnessUsing_bind
    (imageBatch (committedImageView key logKRam fits))
    (fun output => consumer (ImageHandoff.ofOutput output))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      (imageBatch_round_by_round_sound (committedImageView key logKRam fits) carried))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1 consumerSound)
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
  simp only [Choreo.uniformDraw_append]
  exact composed

/-- **The composed stage is round-by-round sound against a forged image output.** Let the consumer,
reading the hand-off of an output, be round-by-round sound from the forged outputs: if the image
output is not forged, the consumer reaches `checked` only after a bad challenge. Then from every
read point, the image batch followed by the consumer reaches `checked` only after a bad challenge.

How to read the Lean: the input language is empty, so the bound holds at every read point. This
is the composed form of `committedImageBatch_forgery_round_by_round_sound`. It bounds the
image batch's part of the error by `imageBatchError`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageBatchThen_forgery_round_by_round_sound
    (consumer : Choreo.OracleScript (ImageHandoff key logKRam fits)
      (programSlot (StaticShape.ofKey key)).bundle Z Out q)
    {checked : Set (Z × Out.Data)} {consumerError : ChallengeNode oracleRoles q → ℝ≥0∞}
    (consumerSound :
      (Choreo.oracleVerifier fun output => consumer (ImageHandoff.ofOutput output)).rbrSoundness
      (imageForgedOutput (committedImageView key logKRam fits)) checked consumerError) :
    (Choreo.oracleVerifier (imageBatchThen consumer)).rbrSoundness ∅ checked
      (imageBatchThenError consumerError) := by
  have composed := Choreo.rbrSoundnessUsing_bind
    (imageBatch (committedImageView key logKRam fits))
    (fun output => consumer (ImageHandoff.ofOutput output))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
      (committedImageBatch_forgery_round_by_round_sound (key := key) (fits := fits)))
    ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1 consumerSound)
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
  simp only [Choreo.uniformDraw_append]
  exact composed

end BinaryJoltQed.Piop.Composition.Full.Program
