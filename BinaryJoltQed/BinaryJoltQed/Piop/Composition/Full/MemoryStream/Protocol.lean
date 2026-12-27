import BinaryJoltQed.Piop.Composition.Full.AdviceStage.Certificate
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.ImageCertified
import BinaryJoltQed.Piop.Memory.Value.Proofs.GenesisRecord
import BinaryJoltQed.Piop.Memory.Value.Defs.Pair

/-!
# The memory stream as one composed protocol

Rust's `verify` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`) runs three
batches after `memory.read`, in this order. The Lean stream covers them, `stream.rs::verify`,
`:55-104`.

1. `memory.image`, when the key has a static geometry and the role has no input
   (`stream.rs::verify`, `:55`).
2. The advice batch, when the proof has advice and starts from genesis (`stream.rs::verify`, `:63`).
3. `memory.value`, which reads the image claim and the advice evaluation (`stream.rs::verify`,
   `:87`).

`memory.bytecode` follows in the same Rust function, from `stream.rs::verify`, `:106`. It is not
part of this stream.

The two gates are facts of the shape. This module takes them as two Booleans, `hasImage` and
`hasAdvice`, and defines the stream for all four cases. A batch that is off is an empty step.

A third Boolean, `pair`, says whether the registers have pair writes. Rust sets it from the
GF(2^128) family's link presence
(`stages/memory/value/mod.rs::MemoryValueBatchSumchecks::from_points`, `:155`). With pair writes
the value batch reads two more values after `inc`, `rd_reflected` and `inc_hi`
(`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared::claims`,
`:391`). The value step is then the pair batch `Memory.Value.valueProtocol true`, and the record
keeps the two values.

Two links to the binary product are open: no theorem states them. A host must set `pair` from
the presence of the Xgf128 family, and must take `StreamConfig.high` and the record's
`pairValues.incHi` to be the binary product's high increment. Rust's product preparation reads
the value stage's own `inc_hi`
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:150`, the `prepare` call),
while the Lean product reads it from the bytecode draws (`Spine.gfHighIncrement`). A stream with
`pair = false` at an Xgf128 shape, or with another `high` table, still meets
`memoryStreamChecked`, but it certifies a message stream that differs from Rust's. The binary
port exit's `Binary.readThenValue` is a second model of the read and value batches, without the
genesis term, and no theorem relates it to this stream.

All three batches read one oracle bundle, the value stage's. The image view and the advice table
are views of it. The stream carries one record, `StreamRecord`: the read record, the image
batch's output and the advice batch's output. The value stage reads its genesis term from that
record (`streamSource`). So the wiring of Rust's `stream.rs::verify` from `:87` to `:95` is part of
the definition here.

Continuation requests run between the advice and value batches in Rust (`stream.rs::verify`,
`:70-80`). The full configuration runs from genesis, so they are out of scope here.

## Main definitions

* `StreamConfig`: the value stage's configuration with the image view and the advice table.
* `StreamRecord`: the record that the stream carries.
* `imageStep`, `adviceStep`: the image and advice batches, or an empty step.
* `streamView`, `streamSource`: how the value stage reads the record.
* `valueStep`: the value batch, without or with pair writes.
* `memoryStream`: the three steps composed, for each choice of the three Booleans.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.MemoryStream

open scoped ENNReal
open Interactive Interaction PFunctor
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Memory.Image (ImageShape ImageView ImagePoint ImageOutput imageBatch
  imageBatchProtocolSpec)
open BinaryJoltQed.Piop.Memory.Advice (CheckedConfig InputStatement OutputStatement
  adviceProtocolSpec)
open BinaryJoltQed.Piop.Memory.Value (ValueConfig UpstreamView GenesisSource ImageSource
  ValueClaims projectInput genesisProtocol genesisView valueEvaluationProtocolSpec
  HighIncrementTable PairValues valueProtocol valueProtocolSpec updateOutput)

/-- **The configuration of the memory stream.** It is the value stage's configuration, with the
image table and the advice table as views of the same committed data.

* `value`: the value stage's configuration. Its oracle bundle holds every table.
* `imageRowBits`, `imageStart`, `imageFits`, `imageCells`: the image table and where it sits.
* `adviceShape`, `adviceTable` and the three bounds: the advice batch's checked configuration.
* `inputWords`: the public input words of the starting RAM.
* `publicImage`: the public image words, read when the image batch is off.
* `high`: the high-increment table, read when the registers have pair writes.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
structure StreamConfig where
  /-- The value stage's configuration. -/
  value : ValueConfig
  /-- The number of row bits of the image table. -/
  imageRowBits : ℕ
  /-- The word address where the image starts. -/
  imageStart : ℕ
  /-- The image lies inside the RAM. -/
  imageFits : imageStart + 2 ^ (2 + imageRowBits) ≤ 2 ^ value.logKRam
  /-- The image table in the committed data. -/
  imageCells : value.Oracle.Data → Fin (2 ^ imageRowBits) → Fin 256 → F128
  /-- The advice shape of the statement. -/
  adviceShape : Spec.Full.Epoch1.AdviceShape
  /-- The advice table in the committed data. -/
  adviceTable : value.Oracle.Data → Fin (2 ^ adviceShape.toRegion.logRows) → Fin 256 → F128
  /-- The RAM address point has at least $w$ coordinates. -/
  variables_le : adviceShape.logWords ≤ value.logKRam
  /-- The RAM address point has at most 61 coordinates. -/
  address_le : value.logKRam ≤ 61
  /-- The advice capacity ends inside the RAM. -/
  inRam : adviceShape.InRam value.logKRam
  /-- The public input words of the starting RAM. -/
  inputWords : Fin (2 ^ value.logKRam) → BitVec 64
  /-- The public image words, read when the image batch is off. -/
  publicImage : Fin (2 ^ value.logKRam) → BitVec 64
  /-- The high-increment table in the committed data, read when the registers have pair
  writes. -/
  high : HighIncrementTable value

namespace StreamConfig

variable (s : StreamConfig)

/-- The image shape of the stream: the value stage's RAM, with the stream's image table. -/
@[reducible] def imageShape : ImageShape where
  logKRam := s.value.logKRam
  rowBits := s.imageRowBits
  start := s.imageStart
  fits := s.imageFits

/-- The image table as a view of the committed data. -/
@[reducible] def imageView : ImageView s.value.Oracle s.imageShape := ⟨s.imageCells⟩

/-- The advice batch's checked configuration on the committed data. -/
@[reducible] def checked : CheckedConfig where
  shape := s.adviceShape
  logKRam := s.value.logKRam
  Oracle := s.value.Oracle
  table := s.adviceTable
  variables_le := s.variables_le
  address_le := s.address_le
  inRam := s.inRam

end StreamConfig

variable (s : StreamConfig) {R : Type}

/-- **The record that the stream carries.** The read record of `memory.read`, the image batch's
output when it runs, the advice batch's output when it runs, and the two extra values of the
value batch when the registers have pair writes.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:55`, `:63`;
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
structure StreamRecord (R : Type) where
  /-- The read record of `memory.read`. -/
  read : R
  /-- The image batch's output, or `none` when it is off. -/
  image : Option (ImageOutput s.imageShape)
  /-- The advice batch's output, or `none` when it is off. -/
  advice : Option (OutputStatement s.checked.toConfig Unit)
  /-- The values `rd_reflected` and `inc_hi` of the pair batch, or `none` without pair writes. -/
  pairValues : Option PairValues

variable {s}

/-- **The read point of a record**: the RAM address point $a$ and the bit point $p$ that the
value stage reads. The image and advice batches start at this point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:36`, `:61` -/
def readPoint (view : UpstreamView s.value R) (record : R) : ImagePoint s.imageShape :=
  ⟨(projectInput view record).aRam, (projectInput view record).p⟩

/-- **The advice batch's input on a record**: the read point, with no carried record.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def adviceInput (view : UpstreamView s.value R) (record : R) :
    InputStatement s.checked.toConfig Unit :=
  ⟨(), (projectInput view record).aRam, (projectInput view record).p⟩

variable (s)

/-- The image step's protocol: the image batch then an empty step, or only an empty step. -/
def imageSpec : Bool → OracleProtocolSpec
  | true => FreeM.append (imageBatchProtocolSpec s.imageShape) fun _ => OracleProtocolSpec.done
  | false => OracleProtocolSpec.done

/-- The advice step's protocol: the advice batch then an empty step, or only an empty step. -/
def adviceSpec : Bool → OracleProtocolSpec
  | true => FreeM.append (adviceProtocolSpec s.checked.toConfig.region.logWords) fun _ =>
      OracleProtocolSpec.done
  | false => OracleProtocolSpec.done

/-- The value step's protocol: the native value batch, or the pair batch then an empty step. -/
def valueSpec : Bool → OracleProtocolSpec
  | false => valueEvaluationProtocolSpec s.value.logT s.value.portCount
  | true => FreeM.append (valueProtocolSpec true s.value.logT s.value.portCount) fun _ =>
      OracleProtocolSpec.done

/-- The stream's protocol: the image step, the advice step, then the value step. -/
def streamSpec (hasImage hasAdvice pair : Bool) : OracleProtocolSpec :=
  FreeM.append (FreeM.append (imageSpec s hasImage) fun _ => adviceSpec s hasAdvice) fun _ =>
    valueSpec s pair

instance imageSpec_uniform (b : Bool) : Choreo.HasUniformChallenges (imageSpec s b) := by
  cases b <;> unfold imageSpec <;> infer_instance

instance adviceSpec_uniform (b : Bool) : Choreo.HasUniformChallenges (adviceSpec s b) := by
  cases b <;> unfold adviceSpec <;> infer_instance

instance valueSpec_uniform : (b : Bool) → Choreo.HasUniformChallenges (valueSpec s b)
  | false => Memory.Value.valueEvaluationUniformChallenges s.value.logT s.value.portCount
  | true => @Choreo.HasUniformChallenges.append _ _
      (Memory.Value.valueUniformChallenges true s.value.logT s.value.portCount) fun _ =>
        inferInstance

instance streamSpec_uniform (hasImage hasAdvice pair : Bool) :
    Choreo.HasUniformChallenges (streamSpec s hasImage hasAdvice pair) := by
  unfold streamSpec
  infer_instance

variable {s}

/-- **The image step.** With `hasImage`, the image batch runs at the read point and its output
goes into the record. Without it, the step is empty and the record has no image output.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def imageStep (view : UpstreamView s.value R) : (hasImage : Bool) →
    Choreo.OracleScript R s.value.Oracle (StreamRecord s R) s.value.Oracle (imageSpec s hasImage)
      Unit Unit
  | true => fun record => (imageBatch s.imageView (readPoint view record)).bind fun out =>
      Choreo.done ⟨record, some out, none, none⟩ (OracleMap.id _)
  | false => fun record => Choreo.done ⟨record, none, none, none⟩ (OracleMap.id _)

/-- **The advice step.** With `hasAdvice`, the advice batch runs at the read point and its output
goes into the record. Without it, the step is empty and keeps the record.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def adviceStep (view : UpstreamView s.value R) : (hasAdvice : Bool) →
    Choreo.OracleScript (StreamRecord s R) s.value.Oracle (StreamRecord s R) s.value.Oracle
      (adviceSpec s hasAdvice) Unit Unit
  | true => fun record =>
      (Memory.Advice.«protocol» s.checked.toConfig Unit (adviceInput view record.read)).bind
        fun out => Choreo.done { record with advice := some out } (OracleMap.id _)
  | false => fun record => Choreo.done record (OracleMap.id _)

/-- **How the value stage reads the stream's record**: as `view` reads its read record.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def streamView (view : UpstreamView s.value R) : UpstreamView s.value (StreamRecord s R) where
  registersVal record := view.registersVal record.read
  ramVal record := view.ramVal record.read
  ramFinal record := view.ramFinal record.read
  readPoint record := view.readPoint record.read
  routerPoint record := view.routerPoint record.read
  γp record := view.γp record.read

/-- **Where the value stage's genesis term comes from.** The image part is the image batch's
claim when it ran, else the public image. The advice part is the advice batch's evaluation when
it ran, else none. This is Rust's wiring: `image.as_ref()` and `advice_eval` go straight into
`memory.value`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:92`, `:95` -/
def streamSource : GenesisSource s.value (StreamRecord s R) where
  inputWords := s.inputWords
  image record := match record.image with
    | some out => .checkedClaim out.claim
    | none => .publicImage s.publicImage
  advice record := record.advice.map (·.evaluation)

/-- **The view on which the value stage runs**: `streamView`, with the RAM claims changed to
carry the genesis term of `streamSource` (`genesisView`). -/
def valueView (view : UpstreamView s.value R) : UpstreamView s.value (StreamRecord s R) :=
  genesisView s.value (streamView view) (streamSource.termAt (streamView view))

/-- **The value stage of the stream**: `memory.value` with the genesis term read from the
record. Without pair writes it is the native batch on records (`genesisProtocol`). With them it
is the pair batch `valueProtocol true` on the record's input. The record then keeps the pair
batch's two extra values, `rd_reflected` and `inc_hi`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`;
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
def valueStep (view : UpstreamView s.value R) : (pair : Bool) →
    Choreo.OracleScript (StreamRecord s R) s.value.Oracle
      (StreamRecord s R × ValueClaims s.value) s.value.Oracle (valueSpec s pair) Unit Unit
  | false => genesisProtocol s.value (streamView view) (streamSource.termAt (streamView view))
  | true => fun record =>
      (valueProtocol true s.value s.high (projectInput (valueView view) record)).bind fun out =>
        Choreo.done (updateOutput { record with pairValues := some out.2 } out.1)
          (OracleMap.id _)

/-- **The memory stream.** The image step, the advice step and the value stage, in Rust's order.
`hasImage` and `hasAdvice` are the shape's two gates, and `pair` says whether the registers have
pair writes.

How to read the Lean: the input is the read record of `memory.read`. The output is the stream's
record and the value stage's claims. The oracle data is the value stage's throughout.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def memoryStream (view : UpstreamView s.value R) (hasImage hasAdvice pair : Bool) :
    Choreo.OracleScript R s.value.Oracle (StreamRecord s R × ValueClaims s.value) s.value.Oracle
      (streamSpec s hasImage hasAdvice pair) Unit Unit :=
  fun record => ((imageStep view hasImage record).bind (adviceStep view hasAdvice)).bind
    (valueStep view pair)

end BinaryJoltQed.Piop.Composition.Full.MemoryStream
