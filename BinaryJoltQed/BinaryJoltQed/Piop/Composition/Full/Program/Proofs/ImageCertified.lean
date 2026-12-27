import BinaryJoltQed.Piop.Composition.Full.Program.ImageStage

/-!
# The image stage's premises and the image batch's security

The committed-program argument uses the image stage only through the premises of
`Program.ImageStage`. This module links them to the image batch as Rust runs it,
`Memory.Image.imageBatch`, on the image face of the committed table.

## How each premise maps to the protocol

* The table. The batch reads `committedImageView key logKRam fits`. Its cells are the bits of the
  image face. Its oracle data is the committed table itself.
* The input point. `ImageHandoff.readPoint` is the batch's input point $(a, r)$. Rust takes it
  from the final point of `memory.read`.
* The claim. `ImageHandoff.scalar` is the batch's first message $v$, Rust `ram_initial_image`.
  The pair `(readPoint, scalar)` is the input of the image reduction.
* The output. `ImageHandoff.output` is the batch's output. It keeps the point and the scalar
  (`imageBatch_output`). Its column values and column point go to the static opening. Its claim
  goes to `memory.value`.

`imageHandoffOfRun` builds the hand-off from one run of the batch.

## What the protocol gives, and what the premises ask

`ImageStageVerified` asks that the output's 128 partial claims are true. The image batch does not
prove this. It is the batch's output language `imagePartialOutput`: an obligation that the batch
passes to the static opening. No theorem here proves it.

A deterministic truth premise on the scalar would ask more than the protocol gives. Side by
side, for a hand-off `h` on `table`:

* such a premise: `Accepts → ((h.readPoint, h.scalar), table) ∈ imageClaimLanguage view`, a
  deterministic implication;
* the protocol: from every read point, the verifier with uniform challenges ends in
  `imageForgedOutput view` only after a bad challenge. The errors are those of `imageBatchError`
  (`committedImageBatch_forgery_round_by_round_sound`).

A forged output has true partials and a false claim. Given `ImageStageVerified`, the premise holds
exactly when no accepting run ends in a forged output (`ImageHandoff.scalarTrue_iff_unforged`).
So the premise
would have to read `Accepts → (h.output, table) ∉ imageForgedOutput view`.

The protocol does not give this implication. It bounds the probability of the bad event over the
challenge draw. The bad event is acceptance together with a false scalar and true partials. The
protocol does not exclude that event.

`ImageHandoff.scalarTrue_iff_unforged` is about one fixed hand-off `h` and one fixed `Accepts`. It
does not say that `h` is the hand-off of the executed stages. A scheduled theorem still has to
identify that hand-off with the run of the image batch and the stages around it.

On the completeness side, an honest run meets both premises for every `Accepts`
(`ImageHandoff.premises_of_honest`, `committedImageBatch_complete`).

## Main definitions

* `imageForgedOutput`: the outputs with true partials and a false claim.
* `imageHandoffOfRun`: the hand-off of one run of the image batch.

## Main statements

* `imageBatch_forgery_round_by_round_sound`, `committedImageBatch_forgery_round_by_round_sound`:
  a forged output needs a bad challenge.
* `ImageHandoff.scalarTrue_iff_unforged`: a true scalar on accepting runs is the absence of
  forgery on them.
* `committedImageBatch_complete`, `ImageHandoff.premises_of_honest`: an honest run meets both
  premises.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata)
open BinaryJoltQed.Piop.Memory.Image (ImageShape ImageView ImagePoint ImageOutput imageBatch
  imageBatchError imageBatchInput imageBatchProtocolSpec imageCarriedOutput imageCarriedHonest
  imageClaimLanguage imagePartialOutput imageHonestOutput imageReduction_output imageBatch_output
  imageBatch_round_by_round_sound imageBatch_complete)

variable {cfg : Configuration}

/-! ### Forged outputs -/

/-- **The forged outputs of the image batch**: the 128 partial claims are true, but the claim is
false at the output point.

These are the outputs that the static opening passes and that still hand `memory.value` a wrong
image claim. The image batch's soundness bounds the chance of ending in one.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageForgedOutput {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Set (ImageOutput shape × O.Data) :=
  {output | ((output.1.point, output.1.claim), output.2) ∉ imageClaimLanguage view ∧
    output ∈ imagePartialOutput view}

/-- **No input of the batch has a false true claim.** With the carried claim "the claim is
false", the batch's input language is empty: the true value is never false.

How to read the Lean: `imageBatchInput view carried` holds `carried` at the true value. -/
theorem imageBatchInput_falseClaim {O : OracleBundle} {shape : ImageShape}
    (view : ImageView O shape) :
    imageBatchInput view
      (fun point claim data => ((point, claim), data) ∉ imageClaimLanguage view) = ∅ := by
  ext input
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun h => h rfl

/-- **A forged output needs a bad challenge.** From every input point and table, the verifier of
the image batch, with uniform challenges, is round-by-round sound into `imageForgedOutput`. The
errors are those of `imageBatchError`.

How to read the Lean: the input language is empty, so the bound holds at every input. Read it as:
the chance that the batch accepts with true partials and a false claim is small.

This is `imageBatch_round_by_round_sound` with the carried claim "the claim is false".
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageBatch_forgery_round_by_round_sound {O : OracleBundle} {shape : ImageShape}
    (view : ImageView O shape) :
    (Choreo.oracleVerifier (imageBatch view)).rbrSoundness ∅ (imageForgedOutput view)
      (imageBatchError shape) := by
  have h := imageBatch_round_by_round_sound view
    fun point claim data => ((point, claim), data) ∉ imageClaimLanguage view
  rw [imageBatchInput_falseClaim] at h
  exact h

/-- **On the committed image face, a forged output needs a bad challenge.** The image batch reads
the image face of the committed table. From every read point, it ends with true partials and a
false image claim only after a bad challenge. The errors are those of `imageBatchError`.

This is the probabilistic form of a true scalar (see `ImageHandoff.scalarTrue_iff_unforged`).
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem committedImageBatch_forgery_round_by_round_sound {key : ValidMetadata cfg} {logKRam : ℕ}
    {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam} :
    (Choreo.oracleVerifier (imageBatch (committedImageView key logKRam fits))).rbrSoundness ∅
      (imageForgedOutput (committedImageView key logKRam fits))
      (imageBatchError (committedImageShape key logKRam fits)) :=
  imageBatch_forgery_round_by_round_sound _

/-! ### The hand-off of one run -/

/-- **The image batch returns the claim that the prover sent.** On every input point, oracle data
and transcript, the output claim is the transcript's first message.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
theorem imageBatch_output_claim {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (point : ImagePoint shape) (data : O.Data)
    (tr : OracleTranscript (imageBatchProtocolSpec shape)) :
    ((imageBatch view point).eval data tr).2.1.claim = tr.1 := by
  obtain ⟨claim, rest⟩ := tr
  exact (imageReduction_output view (point, claim) data rest).2.1

/-- **The hand-off of one run of the image batch.** The batch runs on the committed image face of
`table`, at `readPoint`, with transcript `tr`.

* The scalar is the transcript's first message, the prover's claim.
* The output is the batch's output on that transcript.
* `memory.value` reads at the read point, as Rust's point check enforces.

Why each argument: `readPoint` is the final point of `memory.read`. `tr` is the run's transcript.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream`,
`stages/memory/image/verify.rs::Output::checked_ram_initial_image` -/
def imageHandoffOfRun (key : ValidMetadata cfg) (logKRam : ℕ)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam)
    (table : CommittedTable (StaticShape.ofKey key))
    (readPoint : ImagePoint (committedImageShape key logKRam fits))
    (tr : OracleTranscript (imageBatchProtocolSpec (committedImageShape key logKRam fits))) :
    ImageHandoff key logKRam fits where
  readPoint := readPoint
  scalar := tr.1
  output := ((imageBatch (committedImageView key logKRam fits) readPoint).eval table tr).2.1
  valuePoint := readPoint
  outputPoint := (imageBatch_output (committedImageView key logKRam fits) readPoint table tr).1
  outputClaim := imageBatch_output_claim (committedImageView key logKRam fits) readPoint table tr
  samePoint := rfl

/-- **The run's output is the hand-off's output on the table.** The batch's output on `table` is
the pair of the hand-off's output and `table`: the batch leaves the data unchanged.

So `committedImageBatch_forgery_round_by_round_sound` bounds the chance that
`(imageHandoffOfRun ...).output` is forged on `table`. -/
theorem imageHandoffOfRun_eval {key : ValidMetadata cfg} {logKRam : ℕ}
    {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam}
    (table : CommittedTable (StaticShape.ofKey key))
    (readPoint : ImagePoint (committedImageShape key logKRam fits))
    (tr : OracleTranscript (imageBatchProtocolSpec (committedImageShape key logKRam fits))) :
    ((imageBatch (committedImageView key logKRam fits) readPoint).eval table tr).2 =
      ((imageHandoffOfRun key logKRam fits table readPoint tr).output, table) :=
  Prod.ext rfl (imageBatch_output (committedImageView key logKRam fits) readPoint table tr).2

/-! ### The truth premise is the absence of forgery -/

variable {key : ValidMetadata cfg} {logKRam : ℕ}
  {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam}
  {table : CommittedTable (StaticShape.ofKey key)} {Accepts : Prop}

/-- **Given checked partials, the truth premise says that accepting runs are not forged.** Let the
static opening confirm the output's partials on accepting runs. Then the reported scalar is true
on accepting runs exactly when no accepting run ends in a forged output.

How to read the Lean: the right side is what a truth premise would have to say for the image
batch's soundness to bound it. That soundness bounds the forgery's probability
(`committedImageBatch_forgery_round_by_round_sound`). It does not exclude the forgery.

Why `verified` is there: without true partials, a false scalar is not a forgery, and the right side
holds trivially. -/
theorem ImageHandoff.scalarTrue_iff_unforged {handoff : ImageHandoff key logKRam fits}
    (verified : ImageStageVerified key logKRam fits table Accepts handoff) :
    (Accepts → ((handoff.readPoint, handoff.scalar), table) ∈
      imageClaimLanguage (committedImageView key logKRam fits)) ↔
      (Accepts →
        (handoff.output, table) ∉ imageForgedOutput (committedImageView key logKRam fits)) := by
  have same : ((handoff.output.point, handoff.output.claim), table) =
      ((handoff.readPoint, handoff.scalar), table) := by
    rw [handoff.outputPoint, handoff.outputClaim]
  constructor
  · intro checked accepts forged
    refine forged.1 ?_
    rw [same]
    exact checked accepts
  · intro unforged accepts
    by_contra wrong
    refine unforged accepts ⟨?_, verified accepts⟩
    rw [same]
    exact wrong

/-! ### Completeness -/

/-- **An honest output is true and has true partials.** Let the output's claim be the true value at
its point, and its column values the true ones. Then its input is in the claim language, and its
128 partial claims are true. The carried claim is trivial here. -/
theorem imageCarriedHonest_true {O : OracleBundle} {shape : ImageShape} {view : ImageView O shape}
    {output : ImageOutput shape × O.Data}
    (honest : output ∈ imageCarriedHonest view fun _ _ _ => True) :
    ((output.1.point, output.1.claim), output.2) ∈ imageClaimLanguage view ∧
      output ∈ imagePartialOutput view := by
  have columns :
      output.1.columns = Memory.Image.imageColumnValues view output.2 output.1.rowPoint :=
    honest.2.2
  exact ⟨honest.1,
    congrArg (fun values => Memory.Fold.columnPartials values (output.1.columnPoint 7)) columns⟩

/-- **An honest hand-off meets both premises.** Let the hand-off's output on `table` be an honest
output of the image batch: true claim, true column values. Then `ImageStageVerified` holds for
every notion of acceptance `Accepts`, and the reported scalar is true at the read point.

Why the honest output is the premise: `committedImageBatch_complete` gives it for the honest run. -/
theorem ImageHandoff.premises_of_honest {handoff : ImageHandoff key logKRam fits}
    (honest : (handoff.output, table) ∈
      imageCarriedHonest (committedImageView key logKRam fits) fun _ _ _ => True) :
    ImageStageVerified key logKRam fits table Accepts handoff ∧
      ((handoff.readPoint, handoff.scalar), table) ∈
        imageClaimLanguage (committedImageView key logKRam fits) := by
  have h := imageCarriedHonest_true honest
  refine ⟨fun _ => h.2, ?_⟩
  rw [← handoff.outputPoint, ← handoff.outputClaim]
  exact h.1

/-- **The honest image batch on the committed face is complete with error 0.** From every read
point, the honest prover sends the true image claim and the verifier accepts. The output then has
the true claim and the true column values, so its hand-off meets both premises
(`ImageHandoff.premises_of_honest`).

How to read the Lean: the carried claim is trivial, so every input point is admitted. This is
`imageBatch_complete` on `committedImageView`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem committedImageBatch_complete :
    ∀ oracle,
      (Choreo.oracleReduction (imageBatch (committedImageView key logKRam fits))).completeness
      oracle
      {pair | pair.1 ∈ imageBatchInput (committedImageView key logKRam fits) fun _ _ _ => True}
      {pair | pair.1 ∈ imageCarriedHonest (committedImageView key logKRam fits) fun _ _ _ => True}
      0 :=
  fun oracle => imageBatch_complete _ _ oracle

/-- **Every input point is admitted by the trivial carried claim.** -/
theorem imageBatchInput_true {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    imageBatchInput view (fun _ _ _ => True) = Set.univ :=
  Set.eq_univ_of_forall fun _ => True.intro

end BinaryJoltQed.Piop.Composition.Full.Program
