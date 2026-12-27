import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Steps
import BinaryJoltQed.Piop.Composition.Full.MemoryStream.PairStep

/-!
# The memory stream's certificate, proved

This module proves `MemoryStreamChecked`: one certificate for the image batch, the advice batch
and `memory.value`, run in Rust's order. The error is the image batch's, then the advice
batch's, then the value stage's (`streamErrors`).

The proof has three parts.

1. The image and advice steps reach a forged image claim or a wrong advice evaluation only
   after a bad challenge (`prefix_checked`). The advice step carries the image step's bad event
   unchanged (`Router.Slots.Checked.carry`).
2. Outside both bad events, with true partials, the genesis term is the evaluation of the true
   starting RAM $X \oplus A \oplus I$ (`termAt_eq_startingWords`). The stream's wiring gives the
   points; no wiring premise is needed.
3. So a wrong start makes the value stage start outside its input language. Its round-by-round
   soundness bounds the rest: the native batch's (`valueStep_checked`) without pair writes, the
   pair batch's (`pairStep_checked`) with them.

## Main definitions

* `Wired`: what the image and advice steps leave in the record.
* `PartialsRight`: the image and advice partials in the record are true.

## Main statements

* `prefix_checked`: the image and advice steps' certificate.
* `termAt_eq_startingWords`: the genesis term outside the bad events.
* `valueStep_checked`, `pairStep_checked`: the value stage's certificate after the two steps,
  without and with pair writes.
* `memoryStreamChecked`: the stream's certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Memory.Image (imagePartialOutput)
open BinaryJoltQed.Piop.Memory.Advice (truePartials)
open BinaryJoltQed.Piop.Memory.Value (ImageEncodes UpstreamView projectInput
  recordOutputLanguage genesis_round_by_round_sound record_evaluation_keeps_record
  imageClaimValue_eq_mleAt genesisTerm_eq_mleAt valueProtocol valueOutputLanguage valueRoundError
  pairValue_round_by_round_sound)

variable {s : StreamConfig} {R : Type}

/-- **What the first two steps leave in the record.** An image output exactly when the image
batch is on, at the read point. An advice output exactly when the advice batch is on, whose
input is the read point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:55`, `:65` -/
def Wired (view : UpstreamView s.value R) (hasImage hasAdvice : Bool) (record : StreamRecord s R) :
    Prop :=
  record.image.isSome = hasImage ∧
    (∀ image, record.image = some image → image.point = readPoint view record.read) ∧
    record.advice.isSome = hasAdvice ∧
    ∀ a, record.advice = some a → a.input = adviceInput view record.read

/-- **What the first two steps return.** They keep the oracle data and the read record, and the
record is `Wired`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem prefix_eval_facts (view : UpstreamView s.value R) (hasImage hasAdvice : Bool) (record : R)
    (d : s.value.Oracle.Data)
    (tr : OracleTranscript (FreeM.append (imageSpec s hasImage) fun _ => adviceSpec s hasAdvice)) :
    let out := ((imageStep view hasImage record).bind (adviceStep view hasAdvice)).eval d tr
    out.2.2 = d ∧ out.2.1.read = record ∧ Wired view hasImage hasAdvice out.2.1 := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest,
      tr = Generic.Transcript.append _ (fun _ => adviceSpec s hasAdvice) first rest :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  obtain ⟨d1, read1, fresh, someImage, point⟩ := imageStep_eval_facts view hasImage record d first
  obtain ⟨d2, read2, image2, someAdvice, input⟩ :=
    adviceStep_eval_facts view hasAdvice _ fresh _ rest
  dsimp only
  erw [Choreo.eval_bind]
  rw [read1] at input
  refine ⟨d2.trans d1, read2.trans read1, ?_, ?_, someAdvice, ?_⟩
  · rw [image2]
    exact someImage
  · rw [image2, read2, read1]
    exact point
  · rw [read2, read1]
    exact input

/-- **The image and advice steps' certificate.** They end with a forged image claim or a wrong
initial advice evaluation only after a bad challenge. The errors are the image step's, then the
advice step's.

Why it holds: the image step's certificate bounds its bad event (`imageStep_checked`). The
advice step leaves that event unchanged and bounds its own (`adviceStep_checked`), so
`Router.Slots.Checked.carry` joins them.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem prefix_checked (view : UpstreamView s.value R) (hasImage hasAdvice : Bool)
    (advice : ℕ → BitVec 64) (record : R) (d : s.value.Oracle.Data) :
    Router.Slots.Checked ((imageStep view hasImage record).bind (adviceStep view hasAdvice)) d
      False (fun r data => ImageForged r data ∨ AdviceWrong advice r data)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (imageSpec s hasImage)
        (fun _ => adviceSpec s hasAdvice) (imageErrors s hasImage) fun _ =>
          adviceErrors s hasAdvice) := by
  refine Router.Slots.Checked.bind_of_accepts (imageStep_checked view hasImage record d)
    fun tr _ => ?_
  obtain ⟨_, _, fresh, _, _⟩ := imageStep_eval_facts view hasImage record d tr
  refine Router.Slots.Checked.carry (adviceStep_checked view hasAdvice advice _ fresh _)
    fun tr' ⟨out, some_eq, forged⟩ => ?_
  obtain ⟨data, _, image, _, _⟩ := adviceStep_eval_facts view hasAdvice _ fresh _ tr'
  rw [image] at some_eq
  rw [data] at forged
  exact ⟨out, some_eq, forged⟩

/-- The table evaluation of the zero word is zero. -/
private theorem mleAt_lift_zero {n : ℕ} (aRam : Fin n → F128) (p : Fin 6 → F128) :
    (mleAt aRam fun _ => lift (0 : BitVec 64) p) = 0 := by
  have zero : ∀ i : ℕ, (0 : BitVec 64).getLsbD i = false := fun _ => BitVec.getLsbD_zero
  simp only [mleAt, lift, zero, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- **The image part outside a forged claim.** With the image batch, the claim is the image
RAM's evaluation at the read point. Without it, the part is the public image's evaluation. -/
theorem imageValue_eq_mleAt (view : UpstreamView s.value R) {hasImage hasAdvice : Bool}
    {imageWords : ℕ → BitVec 64} {record : StreamRecord s R} {data : s.value.Oracle.Data}
    (wired : Wired view hasImage hasAdvice record) (right : ¬ ImageForged record data)
    (partials : ∀ image, record.image = some image → (image, data) ∈ imagePartialOutput s.imageView)
    (encodes : hasImage = true → ImageEncodes s.imageView data imageWords) :
    (streamSource.image record).valueAt (projectInput view record.read).aRam
        (projectInput view record.read).p =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (if hasImage then imageWords k.val else s.publicImage k)
          (projectInput view record.read).p := by
  obtain ⟨read, image, adv, pv⟩ := record
  obtain ⟨someImage, point, _, _⟩ := wired
  cases image with
  | none =>
    subst someImage
    rfl
  | some out =>
    subst someImage
    have claim : out.claim = Memory.Image.imageClaimValue s.imageView out.point data :=
      Classical.byContradiction fun wrong => right ⟨out, rfl, wrong, partials out rfl⟩
    rw [point out rfl] at claim
    show out.claim = _
    rw [claim, imageClaimValue_eq_mleAt s.imageView data imageWords (encodes rfl)]
    rfl

/-- **The advice part outside a wrong evaluation.** With the advice batch, the evaluation is the
advice RAM's at the read point. Without it, the part is zero. -/
theorem adviceValue_eq_mleAt (view : UpstreamView s.value R) {hasImage hasAdvice : Bool}
    {advice : ℕ → BitVec 64} {record : StreamRecord s R} {data : s.value.Oracle.Data}
    (wired : Wired view hasImage hasAdvice record) (right : ¬ AdviceWrong advice record data)
    (partials : ∀ a, record.advice = some a →
      a.partials = truePartials s.checked.toConfig data a.rowPoint (a.columnPoint 7))
    (encodes : hasAdvice = true → s.checked.toConfig.Encodes data advice) :
    (streamSource.advice record).getD 0 =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (if hasAdvice then advice k.val else 0) (projectInput view record.read).p := by
  obtain ⟨read, image, adv, pv⟩ := record
  obtain ⟨_, _, someAdvice, input⟩ := wired
  cases adv with
  | none =>
    subst someAdvice
    exact (mleAt_lift_zero _ _).symm
  | some out =>
    subst someAdvice
    have evaluation : out.evaluation =
        mleAt out.input.aRam fun k => lift (advice k.val) out.input.p :=
      Classical.byContradiction fun wrong =>
        right ⟨out, rfl, encodes rfl, partials out rfl, wrong⟩
    rw [input out rfl] at evaluation
    exact evaluation

/-- **The genesis term outside the two bad events.** Let the record be wired, with true partials,
no forged image claim and no wrong advice evaluation. Then the genesis term is the evaluation of
$X \oplus A \oplus I$ at the read point.
`stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
theorem termAt_eq_startingWords (view : UpstreamView s.value R) {hasImage hasAdvice : Bool}
    {advice imageWords : ℕ → BitVec 64} {record : StreamRecord s R}
    (imageRight : (streamSource.image record).valueAt (projectInput view record.read).aRam
        (projectInput view record.read).p =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (if hasImage then imageWords k.val else s.publicImage k)
          (projectInput view record.read).p)
    (adviceRight : (streamSource.advice record).getD 0 =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (if hasAdvice then advice k.val else 0) (projectInput view record.read).p) :
    streamSource.termAt (streamView view) record =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (startingWords s hasImage hasAdvice advice imageWords k)
          (projectInput view record.read).p :=
  genesisTerm_eq_mleAt s.inputWords _ _ _ _ _ _ adviceRight imageRight

/-- The pair batch draws every challenge uniformly. -/
private instance pairUniform (logCycles portCount : ℕ) :
    Choreo.HasUniformChallenges (Memory.Value.valueProtocolSpec true logCycles portCount) :=
  Memory.Value.valueUniformChallenges true logCycles portCount

/-- With pair writes the value step is the pair batch, then the step that stores its values. -/
theorem valueStep_true (view : UpstreamView s.value R) :
    valueStep view true = fun record =>
      (valueProtocol true s.value s.high (projectInput (valueView view) record)).bind fun out =>
        Choreo.done (Memory.Value.updateOutput { record with pairValues := some out.2 } out.1)
          (OracleMap.id _) :=
  rfl

/-- With pair writes the value step's errors are the pair batch's, then none. -/
theorem valueErrors_true :
    valueErrors s true = combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (Memory.Value.valueProtocolSpec true s.value.logT s.value.portCount)
      (fun _ => OracleProtocolSpec.done) (valueRoundError true s.value.logT s.value.portCount)
      fun _ _ => 0 :=
  rfl

/-- **The partials in a stream record are true.** The image batch's partials are the committed
table's, and so are the advice batch's. -/
def PartialsRight (record : StreamRecord s R) (d : s.value.Oracle.Data) : Prop :=
  (∀ image, record.image = some image → (image, d) ∈ imagePartialOutput s.imageView) ∧
    ∀ a, record.advice = some a →
      a.partials = truePartials s.checked.toConfig d a.rowPoint (a.columnPoint 7)

/-- **The native value stage's certificate after the two steps.** Let the record be wired, and
let the read claims be wrong for the true starting RAM. Outside a forged image claim and a wrong
advice evaluation, the stream accepts with true outputs only after a bad value-stage challenge.

Why it holds: when the partials are false, the stream's output test fails, since the value stage
keeps the record (`record_evaluation_keeps_record`). When they are true, the genesis term is the
starting RAM's (`termAt_eq_startingWords`). Then the value stage starts outside its input
language, and `genesis_round_by_round_sound` bounds the rest.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem valueStep_checked (view : UpstreamView s.value R) {hasImage hasAdvice : Bool}
    {advice imageWords : ℕ → BitVec 64} (record : StreamRecord s R) (d : s.value.Oracle.Data)
    (wired : Wired view hasImage hasAdvice record)
    (encodesAdvice : hasAdvice = true → s.checked.toConfig.Encodes d advice)
    (encodesImage : hasImage = true → ImageEncodes s.imageView d imageWords)
    (wrongStart : ¬ StartsRight view false (startingWords s hasImage hasAdvice advice imageWords)
      record.read d) :
    Router.Slots.Checked (valueStep view false record) d
      (ImageForged record d ∨ AdviceWrong advice record d) (StreamAccepts view false)
      (valueErrors s false) := by
  by_cases bad : ImageForged record d ∨ AdviceWrong advice record d
  · exact Router.Slots.Checked.of_holds bad
  by_cases partials : PartialsRight record d
  · have term := termAt_eq_startingWords view
      (imageValue_eq_mleAt view wired (fun h => bad (.inl h)) partials.1 encodesImage)
      (adviceValue_eq_mleAt view wired (fun h => bad (.inr h)) partials.2 encodesAdvice)
    refine (Router.Slots.Checked.of_sound
      (post := fun out data => (out, data) ∈ recordOutputLanguage s.value (streamView view)
        fun _ _ => True)
      ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
        (genesis_round_by_round_sound s.value (streamView view)
          (streamSource.termAt (streamView view)) fun _ _ => True))
      (fun inside => (wrongStart ?_).elim) fun _ accepts => by
        rwa [Prod.mk.eta] at accepts).weaken id fun _ _ accepts => accepts.1
    obtain ⟨⟨register, value, final⟩, _⟩ := inside
    refine ⟨register, ?_, ?_⟩
    · change Memory.Value.RamValueIdentityWith s.value
        (streamSource.termAt (streamView view) record) _ d at value
      rw [term] at value
      exact value
    · change Memory.Value.RamFinalIdentityWith s.value
        (streamSource.termAt (streamView view) record) _ d at final
      rw [term] at final
      exact final
  · refine Router.Slots.Checked.impossible fun tr accepts => partials ?_
    obtain ⟨_, kept, data, _⟩ := record_evaluation_keeps_record s.value (StreamRecord s R)
      (Memory.Value.genesisView s.value (streamView view) (streamSource.termAt (streamView view)))
      record d tr
    obtain ⟨_, image, adv, _⟩ := accepts
    have keptRecord : ((valueStep view false record).eval d tr).2.1.1 = record :=
      congrArg Prod.fst kept
    have keptData : ((valueStep view false record).eval d tr).2.2 = d := data
    rw [keptRecord, keptData] at image
    rw [keptRecord, keptData] at adv
    exact ⟨image, adv⟩

/-- **The pair batch's start on a record.** If the record's input is in the pair batch's input
language, and the genesis term is the evaluation of `words`, the read claims are right for
`words` with pair writes. -/
theorem startsRight_of_pairInput (view : UpstreamView s.value R) {record : StreamRecord s R}
    {d : s.value.Oracle.Data} {words : Fin (2 ^ s.value.logKRam) → BitVec 64}
    (term : streamSource.termAt (streamView view) record =
      mleAt (projectInput view record.read).aRam fun k =>
        lift (words k) (projectInput view record.read).p)
    (inside : (projectInput (valueView view) record, d) ∈
      Memory.Value.valueInputLanguage true s.value s.high) :
    StartsRight view true words record.read d := by
  obtain ⟨register, value, final⟩ := inside
  have value := (ramValue_valueView view record d).1 value
  have final := (ramFinal_valueView view record d).1 final
  rw [term] at value final
  exact ⟨register, value, final⟩

/-- **The step that stores the pair values.** It returns the record with the pair batch's two
extra values and the batch's claims. Let the batch's output `out` be at the record's RAM point,
on the data `d`. If the stream accepts with true outputs after this step, then `out` is in the
pair batch's output language and the record's partials are true. -/
theorem storeStep_checked (view : UpstreamView s.value R) (record : StreamRecord s R)
    (out : Memory.Value.ValueOutputOf s.value true) {d data : s.value.Oracle.Data}
    {err : Router.Slots.Errors OracleProtocolSpec.done}
    (address : out.1.aRam = (projectInput (valueView view) record).aRam)
    (bit : out.1.p = (projectInput (valueView view) record).p) (kept : data = d) :
    Router.Slots.Checked
      (Choreo.done (Memory.Value.updateOutput { record with pairValues := some out.2 } out.1)
        (OracleMap.id s.value.Oracle) : Choreo .oracle (.base s.value.Oracle) s.value.Oracle Unit
          Unit (StreamRecord s R × Memory.Value.ValueClaims s.value) OracleProtocolSpec.done) data
      ((out, d) ∈ valueOutputLanguage true s.value s.high ∧ PartialsRight record d)
      (StreamAccepts view true) err := by
  by_cases holds : (out, d) ∈ valueOutputLanguage true s.value s.high ∧ PartialsRight record d
  · exact Router.Slots.Checked.of_holds holds
  refine Router.Slots.Checked.impossible fun _ accepts => holds ?_
  obtain ⟨⟨a, p, r, v, w⟩, rest⟩ := out
  dsimp only at address bit
  subst address bit kept
  obtain ⟨⟨output, _⟩, image, adv, pairValues⟩ := accepts
  exact ⟨⟨output, Option.some.inj (pairValues rfl)⟩, image, adv⟩

/-- **The pair value stage's certificate after the two steps**, as `valueStep_checked` with pair
writes. Let the record be wired, and let the read claims be wrong for the true starting RAM.
Outside a forged image claim and a wrong advice evaluation, the stream accepts with true outputs
and true values `rd_reflected` and `inc_hi` only after a bad value-stage challenge.

Why it holds: the step is the pair batch, then a step that stores the two extra values. When the
partials are true, the genesis term is the starting RAM's (`termAt_eq_startingWords`), so the pair
batch starts outside its input language (`startsRight_of_pairInput`), and
`pairValue_round_by_round_sound` bounds it. The pair batch keeps the RAM point and the data
(`pairBatch_eval_keeps`), so the stream's output test gives the pair batch's output language.
When the partials are false, the output test fails, since the step keeps them.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`;
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem pairStep_checked (view : UpstreamView s.value R) {hasImage hasAdvice : Bool}
    {advice imageWords : ℕ → BitVec 64} (record : StreamRecord s R) (d : s.value.Oracle.Data)
    (wired : Wired view hasImage hasAdvice record)
    (encodesAdvice : hasAdvice = true → s.checked.toConfig.Encodes d advice)
    (encodesImage : hasImage = true → ImageEncodes s.imageView d imageWords)
    (wrongStart : ¬ StartsRight view true (startingWords s hasImage hasAdvice advice imageWords)
      record.read d) :
    Router.Slots.Checked (valueStep view true record) d
      (ImageForged record d ∨ AdviceWrong advice record d) (StreamAccepts view true)
      (valueErrors s true) := by
  by_cases bad : ImageForged record d ∨ AdviceWrong advice record d
  · exact Router.Slots.Checked.of_holds bad
  rw [valueStep_true, valueErrors_true]
  let input := projectInput (valueView view) record
  have first : Router.Slots.Checked (valueProtocol true s.value s.high input) d
      (ImageForged record d ∨ AdviceWrong advice record d)
      (fun out _ => (out, d) ∈ valueOutputLanguage true s.value s.high ∧ PartialsRight record d)
      (valueRoundError true s.value.logT s.value.portCount) := by
    by_cases partials : PartialsRight record d
    · have term := termAt_eq_startingWords view
        (imageValue_eq_mleAt view wired (fun h => bad (.inl h)) partials.1 encodesImage)
        (adviceValue_eq_mleAt view wired (fun h => bad (.inr h)) partials.2 encodesAdvice)
      refine (Router.Slots.Checked.of_sound
        (post := fun out _ => (out, d) ∈ valueOutputLanguage true s.value s.high)
        ((Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).1
          (pairValue_round_by_round_sound true s.value s.high))
        (fun inside => (wrongStart (startsRight_of_pairInput view term inside)).elim)
        fun tr accepts => ?_).weaken id fun _ _ accepts => accepts.1
      have same : ((valueProtocol true s.value s.high input).eval d tr).2 =
          (((valueProtocol true s.value s.high input).eval d tr).2.1, d) :=
        Prod.ext rfl (pairBatch_eval_keeps s.value s.high input d tr).2.2
      rw [same]
      exact accepts
    · exact Router.Slots.Checked.impossible fun _ accepts => partials accepts.2
  refine Router.Slots.Checked.bind_of_accepts first fun tr _ => ?_
  obtain ⟨address, bit, data⟩ := pairBatch_eval_keeps s.value s.high input d tr
  exact storeStep_checked view record _ address bit data

/-- **The memory stream's certificate holds.** See `MemoryStreamChecked`: from wrong read claims
for the true starting RAM, the stream accepts with true outputs only after a bad challenge. The
error is the image batch's, then the advice batch's, then the value stage's.

Why it holds: the image and advice steps reach their bad events only after a bad challenge
(`prefix_checked`). Outside them, the value stage starts outside its input language
(`valueStep_checked`, `pairStep_checked`). `Router.Slots.Checked.bind_of_accepts` composes the
two.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memoryStreamChecked (s : StreamConfig) : MemoryStreamChecked s := by
  intro R view hasImage hasAdvice pair advice imageWords record data encodesAdvice encodesImage
  by_cases start :
      StartsRight view pair (startingWords s hasImage hasAdvice advice imageWords) record data
  · exact Router.Slots.Checked.of_holds start
  refine Router.Slots.Checked.bind_of_accepts
    ((prefix_checked view hasImage hasAdvice advice record data).weaken False.elim
      fun _ _ bad => bad) fun tr _ => ?_
  obtain ⟨kept, read, wired⟩ := prefix_eval_facts view hasImage hasAdvice record data tr
  rw [kept]
  rw [← read] at start
  cases pair with
  | false => exact valueStep_checked view _ data wired encodesAdvice encodesImage start
  | true => exact pairStep_checked view _ data wired encodesAdvice encodesImage start

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
