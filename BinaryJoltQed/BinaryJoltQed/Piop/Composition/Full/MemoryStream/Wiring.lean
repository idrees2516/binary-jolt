import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Protocol

/-!
# The value stage reads the image and advice batches

In the stream, the value stage reads its genesis term from the record that the image and advice
steps fill (`streamSource`). This module proves the wiring that `AdviceStage.ValueReadsAdvice`
names. The value stage's RAM point is the advice batch's input point, and its advice part is the
advice batch's evaluation. The same holds for the image batch's point and claim.

So the genesis term on acceptance needs no wiring premise. Outside the two batches' bad events,
it is the evaluation of the RAM that holds input, advice and image
(`genesisTerm_eq_of_streamRight`).

## Main definitions

* `valuePoint`: the RAM point at which the value stage reads a record.
* `ValueReadsImage`: the value stage reads the image batch's claim at the image batch's point.

## Main statements

* `adviceStep_valueReadsAdvice`: after the advice step, the value stage reads the advice batch.
* `imageStep_valueReadsImage`: after the image step, the value stage reads the image batch.
* `genesisTerm_eq_of_streamRight`: the genesis term is the starting RAM's evaluation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open Interactive Interaction PFunctor
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Piop.Memory.Image (ImageOutput imageBatch imageBatch_output)
open BinaryJoltQed.Piop.Memory.Advice (OutputStatement truePartials)
open BinaryJoltQed.Piop.Memory.Value (UpstreamView ImageSource projectInput)
open BinaryJoltQed.Piop.Composition.Full.AdviceStage (InitialAdviceWrong ValueReadsAdvice
  protocol_eval_input genesisTerm_eq_of_initialAdviceRight)

variable {s : StreamConfig} {R : Type}

/-- **The RAM point at which the value stage reads a record**: the address point $a$ and the bit
point $p$ of `streamView`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators` -/
def valuePoint (view : UpstreamView s.value R) (record : StreamRecord s R) :
    (Fin s.value.logKRam → F128) × (Fin 6 → F128) :=
  ((projectInput (streamView view) record).aRam, (projectInput (streamView view) record).p)

/-- **The value stage reads the image batch.** The image batch's output point is the value
stage's RAM point. The image part of the genesis term is the image batch's claim.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def ValueReadsImage (output : ImageOutput s.imageShape)
    (point : (Fin s.value.logKRam → F128) × (Fin 6 → F128))
    (image : ImageSource s.value.logKRam) : Prop :=
  point = (output.addressPoint, output.bitPoint) ∧ image = .checkedClaim output.claim

/-- **The advice step's output record.** With the advice batch on, the step returns the record
with the advice batch's output, and that output's input is the read point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem adviceStep_eval (view : UpstreamView s.value R) (record : StreamRecord s R)
    (d : s.value.Oracle.Data) (tr : OracleTranscript (adviceSpec s true)) :
    ∃ out : OutputStatement s.checked.toConfig Unit,
      ((adviceStep view true record).eval d tr).2.1 = { record with advice := some out } ∧
        out.input = adviceInput view record.read := by
  rw [← Generic.Transcript.append_split _ (fun _ => OracleProtocolSpec.done) tr]
  erw [Choreo.eval_bind]
  exact ⟨_, rfl, protocol_eval_input _ _ _ _⟩

/-- **After the advice step, the value stage reads the advice batch.** This is
`AdviceStage.ValueReadsAdvice` as a theorem: the value stage's RAM point is the advice batch's
input point, and its advice part is `some e` for the batch's evaluation $e$.

Why it holds: the advice step starts the batch at the read point (`adviceInput`), and the value
stage reads its advice part from the record (`streamSource`). Rust passes both directly.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:65`, `:95` -/
theorem adviceStep_valueReadsAdvice (view : UpstreamView s.value R) (record : StreamRecord s R)
    (d : s.value.Oracle.Data) (tr : OracleTranscript (adviceSpec s true)) :
    let after := ((adviceStep view true record).eval d tr).2.1
    ∃ out, after.advice = some out ∧
      ValueReadsAdvice s.checked out (valuePoint view after) (streamSource.advice after) := by
  obtain ⟨out, hAfter, hInput⟩ := adviceStep_eval view record d tr
  refine ⟨out, by rw [hAfter], ?_, ?_⟩
  · rw [hAfter, hInput]
    rfl
  · rw [hAfter]
    rfl

/-- **The image step's output record.** With the image batch on, the step returns the read
record with the image batch's output, whose point is the read point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem imageStep_eval (view : UpstreamView s.value R) (record : R) (d : s.value.Oracle.Data)
    (tr : OracleTranscript (imageSpec s true)) :
    ∃ out : ImageOutput s.imageShape,
      ((imageStep view true record).eval d tr).2.1 = ⟨record, some out, none, none⟩ ∧
        out.point = readPoint view record := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest,
      tr = Generic.Transcript.append _ (fun _ => OracleProtocolSpec.done) first rest :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  refine ⟨((imageBatch s.imageView (readPoint view record)).eval d first).2.1, ?_,
    (imageBatch_output _ _ _ _).1⟩
  unfold imageStep
  erw [Choreo.eval_bind]
  rfl

/-- **After the image step, the value stage reads the image batch.** The value stage's RAM point
is the image batch's output point, and its image part is the image batch's claim.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:55`, `:92` -/
theorem imageStep_valueReadsImage (view : UpstreamView s.value R) (record : R)
    (d : s.value.Oracle.Data) (tr : OracleTranscript (imageSpec s true)) :
    let after := ((imageStep view true record).eval d tr).2.1
    ∃ out, after.image = some out ∧
      ValueReadsImage out (valuePoint view after) (streamSource.image after) := by
  obtain ⟨out, hAfter, hPoint⟩ := imageStep_eval view record d tr
  refine ⟨out, by rw [hAfter], ?_, ?_⟩
  · rw [hAfter]
    have h1 := congrArg Memory.Image.ImagePoint.addressPoint hPoint
    have h2 := congrArg Memory.Image.ImagePoint.bitPoint hPoint
    exact Prod.ext h1.symm h2.symm
  · rw [hAfter]
    rfl

/-- **Outside the two bad events, the genesis term is the starting RAM's evaluation.** Let the
value stage read the image batch and the advice batch. Let the advice table encode $A$, its
partials be true, and the advice evaluation be right. Let the image claim be $\tilde I$ at its
point. Then the genesis term is the evaluation of $X \oplus A \oplus I$ at the value point.

Why each premise is there:
* `readsImage` and `readsAdvice` are what the stream gives (`imageStep_valueReadsImage`,
  `adviceStep_valueReadsAdvice`). They are not wiring assumptions.
* `encodes`, `partials` and `right` are what the advice opening and `adviceStage_checked` give.
* `hImage` is what the image batch's certificate gives.
`stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
theorem genesisTerm_eq_of_streamRight (view : UpstreamView s.value R) (record : StreamRecord s R)
    {imageOut : ImageOutput s.imageShape} {adviceOut : OutputStatement s.checked.toConfig Unit}
    (readsImage : ValueReadsImage imageOut (valuePoint view record) (streamSource.image record))
    (readsAdvice : ValueReadsAdvice s.checked adviceOut (valuePoint view record)
      (streamSource.advice record))
    {advice : ℕ → BitVec 64} {data : s.value.Oracle.Data}
    (encodes : s.checked.toConfig.Encodes data advice)
    (partials : adviceOut.partials =
      truePartials s.checked.toConfig data adviceOut.rowPoint (adviceOut.columnPoint 7))
    (right : ¬ InitialAdviceWrong s.checked advice adviceOut data)
    (imageWords : Fin (2 ^ s.value.logKRam) → BitVec 64)
    (hImage : imageOut.claim =
      mleAt imageOut.addressPoint fun k => lift (imageWords k) imageOut.bitPoint) :
    streamSource.termAt (streamView view) record =
      mleAt (valuePoint view record).1 fun k =>
        lift (s.inputWords k ^^^ advice k.val ^^^ imageWords k) (valuePoint view record).2 := by
  obtain ⟨hPoint, hSource⟩ := readsImage
  have key := genesisTerm_eq_of_initialAdviceRight s.checked encodes partials right readsAdvice
    s.inputWords imageWords (image := imageOut.claim) (by rw [hPoint]; exact hImage)
  refine Eq.trans ?_ key
  change Memory.Value.genesisAt _ _ _ _ _ = _
  rw [Memory.Value.genesisAt, hSource]
  rfl

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
