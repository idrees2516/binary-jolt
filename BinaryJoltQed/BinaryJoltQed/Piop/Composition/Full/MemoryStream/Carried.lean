import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Soundness

/-!
# The memory stream's certificate with a carried read test

`memory.read` hands the memory stream its read record. The stream's certificate
(`memoryStreamChecked`) starts from the value stage's identities with the true starting RAM
(`StartsRight`), not from the read batch's own output test. This file restates that certificate
from any read test `readOk`, so that it composes after a certificate of the read batch.

The value stage's genesis term is the image claim, the advice evaluation and the input words.
It is right only when the image and advice batches' outputs are right. So the value stage alone
has no certificate at every output of those two batches: a forged image claim moves the genesis
term. The certificate here covers the image batch, the advice batch and the value stage
together, as `memoryStreamChecked` does.

## Main results

* `valueStep_keeps`, `memoryStream_keeps`: the value stage and the whole stream return the data
  they start from.
* `memoryStream_checked_carrying`: from a false read test, the stream accepts with true outputs
  and with "the right start gives the read test" only after a bad challenge.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open Interactive Interaction PFunctor
open BinaryJoltQed.Piop.Memory.Value (ImageEncodes UpstreamView valueProtocol
  record_evaluation_keeps_record)

variable {s : StreamConfig} {R : Type}

/-- **The value stage keeps the oracle data**, with or without pair writes, on every run.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem valueStep_keeps (view : UpstreamView s.value R) (pair : Bool) (record : StreamRecord s R)
    (d : s.value.Oracle.Data) (tr : OracleTranscript (valueSpec s pair)) :
    ((valueStep view pair record).eval d tr).2.2 = d := by
  cases pair with
  | false => exact (record_evaluation_keeps_record s.value _ _ record d tr).2.2.1
  | true =>
    obtain ⟨first, rest, rfl⟩ : ∃ first rest,
        tr = Generic.Transcript.append _ (fun _ => OracleProtocolSpec.done) first rest :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    rw [valueStep_true]
    erw [Choreo.eval_bind]
    have keeps := (pairBatch_eval_keeps s.value s.high
      (Memory.Value.projectInput (valueView view) record) d first).2.2
    revert keeps
    generalize (valueProtocol true s.value s.high
      (Memory.Value.projectInput (valueView view) record)).eval d first = run
    obtain ⟨_, _, _⟩ := run
    rintro rfl
    rfl

/-- **The memory stream keeps the oracle data.** The image and advice steps keep it
(`prefix_eval_facts`), and so does the value stage (`valueStep_keeps`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:55`, `:63`, `:87` -/
theorem memoryStream_keeps (view : UpstreamView s.value R) (hasImage hasAdvice pair : Bool)
    (record : R) (d : s.value.Oracle.Data)
    (tr : OracleTranscript (streamSpec s hasImage hasAdvice pair)) :
    ((memoryStream view hasImage hasAdvice pair record).eval d tr).2.2 = d := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest,
      tr = Generic.Transcript.append _ (fun _ => valueSpec s pair) first rest :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  unfold memoryStream
  erw [Choreo.eval_bind]
  rw [valueStep_keeps]
  exact (prefix_eval_facts view hasImage hasAdvice record d first).1

/-- **The memory stream checks a carried read test.** Let `readOk` be the read batch's output
test on the record. If it is false, the stream accepts with true outputs (`StreamAccepts`) and
with "the right start gives `readOk`" only after a bad challenge, at the stream's errors.

How to read it: the right start is `StartsRight` with the true starting RAM
$X \oplus A \oplus I$. When `readOk` is false, the carried implication says the start is wrong,
and `memoryStreamChecked` bounds that case. The output test reads the starting data `d`, which
the stream returns (`memoryStream_keeps`).

Why each premise is there: `encodesAdvice` and `encodesImage` are those of
`MemoryStreamChecked`: the committed tables encode the advice and image RAMs.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45` (`memory_read::verify`)
and `:87` (`memory_value::verify`) -/
theorem memoryStream_checked_carrying (view : UpstreamView s.value R)
    (hasImage hasAdvice pair : Bool) (advice imageWords : ℕ → BitVec 64) (record : R)
    (d : s.value.Oracle.Data) (readOk : Prop)
    (encodesAdvice : hasAdvice = true → s.checked.toConfig.Encodes d advice)
    (encodesImage : hasImage = true → ImageEncodes s.imageView d imageWords) :
    Router.Slots.Checked (memoryStream view hasImage hasAdvice pair record) d readOk
      (fun out _ => StreamAccepts view pair out d ∧
        (StartsRight view pair (startingWords s hasImage hasAdvice advice imageWords) record d →
          readOk))
      (streamErrors s hasImage hasAdvice pair) := by
  by_cases ok : readOk
  · exact Router.Slots.Checked.of_holds ok
  by_cases start :
      StartsRight view pair (startingWords s hasImage hasAdvice advice imageWords) record d
  · exact Router.Slots.Checked.impossible fun _ accepts => ok (accepts.2 start)
  refine (memoryStreamChecked s R view hasImage hasAdvice pair advice imageWords record d
    encodesAdvice encodesImage).weaken_run (fun h => (start h).elim) fun tr accepts => ?_
  rw [memoryStream_keeps]
  exact accepts.1

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
