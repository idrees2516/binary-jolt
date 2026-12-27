import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Wiring

/-!
# One certificate for the memory stream

The stream's bad event: the read claims fail the RAM identities with the true starting RAM, yet
the stream accepts with true partials and true value outputs. The true starting RAM is
$X \oplus A \oplus I$: input, advice and image words, with $A = 0$ without advice and $I$ the
public image without the image batch.

The certificate's error is the image batch's error, then the advice batch's, then the value
stage's (`streamErrors`). An empty step costs nothing. With pair writes the value stage is the
pair batch, whose errors are those of the native batch: the pair term keeps the round degree at
four (`Memory.Value.pairValueRoundError`).

Why it should hold. Outside the image batch's bad event the image claim is right. Outside the
advice batch's bad event the advice evaluation is right. Then the genesis term is the true one
(`genesisTerm_eq_of_streamRight`), with no wiring premise. So the value stage starts outside its
input language, and `genesis_round_by_round_sound` bounds the rest. With pair writes,
`pairValue_round_by_round_sound` does.

`memoryStreamChecked` (in `MemoryStream.Soundness`) proves it.

## Main definitions

* `imageErrors`, `adviceErrors`, `valueErrors`, `streamErrors`: the stream's errors at each
  challenge.
* `startingWords`: the true starting RAM, $X \oplus A \oplus I$.
* `RegisterRight`: the register identity, with the pair term under pair writes.
* `StartsRight`: the read claims satisfy the identities with the true starting RAM.
* `StreamAccepts`: true value outputs, true pair values and true partials of both batches.
* `MemoryStreamChecked`: the stream's certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Piop.Memory.Image (imageBatchProtocolSpec imageBatchError
  imagePartialOutput)
open BinaryJoltQed.Piop.Memory.Advice (adviceProtocolSpec adviceRoundError truePartials)
open BinaryJoltQed.Piop.Memory.Value (ImageEncodes UpstreamView ValueInput projectInput
  pendingOutput recordOutputLanguage valueEvaluationRoundError valueProtocolSpec valueRoundError
  RegisterIdentity PairRegisterIdentity RamValueIdentityWith RamFinalIdentityWith pairValuesAt)

variable (s : StreamConfig) {R : Type}

/-- **The image step's errors**: the image batch's `imageBatchError`, or nothing when it is off.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageErrors : (hasImage : Bool) → ChallengeNode oracleRoles (imageSpec s hasImage) → ℝ≥0∞
  | true => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (imageBatchProtocolSpec s.imageShape)
      (fun _ => OracleProtocolSpec.done) (imageBatchError s.imageShape) fun _ _ => 0
  | false => fun _ => 0

/-- **The advice step's errors**: the advice batch's `adviceRoundError`, or nothing when it is
off.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def adviceErrors : (hasAdvice : Bool) → ChallengeNode oracleRoles (adviceSpec s hasAdvice) → ℝ≥0∞
  | true => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (adviceProtocolSpec s.checked.toConfig.region.logWords)
      (fun _ => OracleProtocolSpec.done) (adviceRoundError s.checked.toConfig.region.logWords)
      fun _ _ => 0
  | false => fun _ => 0

/-- **The value step's errors**: the native batch's `valueEvaluationRoundError`, or with pair
writes the pair batch's `valueRoundError true`. Each is $1/q$ for a coefficient pair and $4/q$
for a round challenge.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def valueErrors : (pair : Bool) → ChallengeNode oracleRoles (valueSpec s pair) → ℝ≥0∞
  | false => valueEvaluationRoundError s.value.logT s.value.portCount
  | true => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
      (valueProtocolSpec true s.value.logT s.value.portCount) (fun _ => OracleProtocolSpec.done)
      (valueRoundError true s.value.logT s.value.portCount) fun _ _ => 0

/-- **The stream's errors**: the image step's, then the advice step's, then the value step's.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def streamErrors (hasImage hasAdvice pair : Bool) :
    ChallengeNode oracleRoles (streamSpec s hasImage hasAdvice pair) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (FreeM.append (imageSpec s hasImage) fun _ => adviceSpec s hasAdvice)
    (fun _ => valueSpec s pair)
    (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (imageSpec s hasImage)
      (fun _ => adviceSpec s hasAdvice) (imageErrors s hasImage) fun _ => adviceErrors s hasAdvice)
    fun _ => valueErrors s pair

/-- **The true starting RAM**, $X \oplus A \oplus I$. $A$ is the advice RAM with advice, else
zero. $I$ is the committed image with the image batch, else the public image.
`stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
def startingWords (hasImage hasAdvice : Bool) (advice imageWords : ℕ → BitVec 64) :
    Fin (2 ^ s.value.logKRam) → BitVec 64 :=
  fun k => s.inputWords k ^^^ (if hasAdvice then advice k.val else 0) ^^^
    (if hasImage then imageWords k.val else s.publicImage k)

/-- **The register identity of the value stage**: `RegisterIdentity` without pair writes, and
with them `PairRegisterIdentity`, which adds the high half that a pair write stores in the
partner register.
`stages/memory/value/mod.rs::MemoryValueBatchSumchecks::from_points`, `:155`
(`with_pair_writes`) -/
def RegisterRight : (pair : Bool) → ValueInput s.value → s.value.Oracle.Data → Prop
  | false => RegisterIdentity s.value
  | true => PairRegisterIdentity s.value s.high

variable {s}

/-- **The read claims are right.** The read record satisfies the register identity
(`RegisterRight`) and both RAM identities, with the genesis term the evaluation of `words` at
the record's RAM point.
`claims/val_evaluation.rs::RamValEvaluationSymbolic::input_expression` -/
def StartsRight (view : UpstreamView s.value R) (pair : Bool)
    (words : Fin (2 ^ s.value.logKRam) → BitVec 64) (record : R) (data : s.value.Oracle.Data) :
    Prop :=
  RegisterRight s pair (projectInput view record) data ∧
    RamValueIdentityWith s.value
      (mleAt (projectInput view record).aRam fun k => lift (words k) (projectInput view record).p)
      (projectInput view record) data ∧
    RamFinalIdentityWith s.value
      (mleAt (projectInput view record).aRam fun k => lift (words k) (projectInput view record).p)
      (projectInput view record) data

/-- **The stream accepts with true outputs.** The value stage's claims are true openings. The
image batch's partials are the committed table's, and so are the advice batch's. The later
openings check the partials. With pair writes, the record holds the true values
`rd_reflected` and `inc_hi` at the value stage's point (`pairValuesAt`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`;
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def StreamAccepts (view : UpstreamView s.value R) (pair : Bool)
    (out : StreamRecord s R × Memory.Value.ValueClaims s.value) (data : s.value.Oracle.Data) :
    Prop :=
  (out, data) ∈ recordOutputLanguage s.value (streamView view) (fun _ _ => True) ∧
    (∀ image, out.1.image = some image → (image, data) ∈ imagePartialOutput s.imageView) ∧
    (∀ advice, out.1.advice = some advice →
      advice.partials = truePartials s.checked.toConfig data advice.rowPoint (advice.columnPoint 7))
    ∧ (pair = true → out.1.pairValues = some (pairValuesAt s.value s.high
      (pendingOutput (streamView view) out).aRam (pendingOutput (streamView view) out).p
      out.2.r₅ data))

variable (s)

/-- **The memory stream's certificate.** For each choice of the two gates and of `pair`, read
view, advice RAM, image words, read record and committed data: let the tables encode the advice
and image RAMs. If the read claims are wrong for the true starting RAM, the stream accepts with
true outputs only after a bad challenge. A challenge costs `streamErrors`.

How to read the Lean: `Router.Slots.Checked s d state post err` with `state` the right start and
`post` acceptance with true outputs. A host composes it with `Router.Slots.Checked.bind`.

Why each premise is there: `encodesAdvice` turns the batch's right evaluation into the advice
RAM's (`CheckedConfig.adviceEvalAt_eq_mleAt`). `encodesImage` does the same for the image claim
(`imageClaimValue_eq_mleAt`).

`memoryStreamChecked` proves it.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def MemoryStreamChecked : Prop :=
  ∀ (R : Type) (view : UpstreamView s.value R) (hasImage hasAdvice pair : Bool)
    (advice imageWords : ℕ → BitVec 64) (record : R) (data : s.value.Oracle.Data),
    (hasAdvice = true → s.checked.toConfig.Encodes data advice) →
    (hasImage = true → ImageEncodes s.imageView data imageWords) →
    Router.Slots.Checked (memoryStream view hasImage hasAdvice pair record) data
      (StartsRight view pair (startingWords s hasImage hasAdvice advice imageWords) record data)
      (StreamAccepts view pair) (streamErrors s hasImage hasAdvice pair)

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
