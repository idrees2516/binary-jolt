import BinaryJoltQed.Piop.Keccak.Defs.Claim
import BinaryJoltQed.Piop.Ledger.Defs.Full.Events
import BinaryJoltQed.Piop.Ports.Defs.KeccakStep
import BinaryJoltQed.Protocol.Tables.Succinct
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The native Keccak statement and the routing of port records to lanes

The Keccak GKR proves a claim about the 25 output lanes of many permutation calls at one
instance point. The link stage builds that claim from the prover's per-partition messages. Each
occupied partition sends its 25 output lanes and its 2 output flags at the instance point. When
both partitions are occupied, the verifier then draws one partition coordinate. The joint lanes
are the partition lanes weighted by the equality factor of each partition's corner.

The routing says which RAM word feeds which lane. Every port of the partition's full flavour
that reads memory covers the lanes from its first slot on. The written port's words are the
first output lanes. A record's virtual input is the XOR of its read port words lane by lane,
plus the padding constants of its flavour. Ports that the record's flavour does not use, and
inactive records, contribute zero.

## Main definitions

* `eqIndex`, `topFactor`, `extensionFactor`: the equality factors of the joint instance.
* `fullFlavour`, `partitionPorts`, `inputPorts`, `writerIndex`, `writerPort`, `writerWords`,
  `weightOffset`: the port geometry of a partition.
* `gkrShape`, `instancePoint`, `NativeOutputs`, `outputMessages`, `jointLanes`,
  `nativeStatement`: the native statement.
* `portWord`, `constantWord`, `routedInput`, `routedOutput`: the lanes a record names in RAM.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open BinaryJoltQed.Ext
open Rv64i (Word)
open Ledger.Full (KeccakShape Partition)
open Ports (KeccakPortRecord Ram keccakFlavour keccakWrittenPort)
open Verifier.Transcript (F128)

/-! ## Equality factors -/

/-- **The equality polynomial at a Boolean index.** It is the product over coordinates of
$r_i$ where bit $i$ of `index` is set and $1 + r_i$ elsewhere. Coordinates come least
significant first. In characteristic two, $1 + r_i = 1 - r_i$.
`crates/binary-jolt-verifier/src/points.rs:97`, `eq_index` -/
def eqIndex {n : ℕ} (point : Fin n → F128) (index : ℕ) : F128 :=
  ∏ i : Fin n, if index.testBit i.val then point i else 1 + point i

/-- **The corner factor of a partition**: the equality factor of the partition coordinates at
the partition's position `corner`. With one partition there is no coordinate, and the factor
is one.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:283`, `Routing::factors` -/
def topFactor {m : ℕ} (top : Fin m → F128) (corner : ℕ) : F128 :=
  eqIndex top corner

/-- **The zero-extension factor of a partition** with `records` local coordinates. A partition
smaller than the joint instance occupies the records whose high low-coordinates are zero. The
factor is the product of $1 + r_i$ over those high coordinates.

Rust takes `eq_index(low[records..], 0)` and fails when `records` exceeds the low coordinates.
The partition geometry rules that case out, and here the product is then simply empty.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:283`, `Routing::factors` -/
def extensionFactor {n : ℕ} (low : Fin n → F128) (records : ℕ) : F128 :=
  ∏ i : Fin n, if records ≤ i.val then 1 + low i else 1

/-! ## The ports of a partition -/

/-- Whether a partition is the sponge partition. -/
def partitionSponge : Partition → Bool
  | .short => false
  | .sponge => true

/-- **The full flavour of a partition**: the flavour that occupies every port. It is
`KECCAK256_64` for the short partition and `KECCAKF_XOR` for the sponge partition.
`crates/binary-jolt-arith/src/keccak.rs:38`, `KeccakPartition::full_flavour` -/
def fullFlavour (p : Partition) : Ext.Keccak.Call :=
  keccakFlavour (partitionSponge p) 1

/-- **The ports of a partition**: those of its full flavour, in `rs1`, `rs2`, `rd` order.
`crates/binary-jolt-arith/src/keccak.rs:43`, `KeccakPartition::ports` -/
def partitionPorts (p : Partition) : List Ext.Port :=
  (fullFlavour p).ports

/-- **The ports that feed the virtual input**, with their positions. Every port except a
write-only one feeds it. A read-write port feeds the input with its old words.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:97`, `RamGatherPoint::add_input` -/
def inputPorts (p : Partition) : List (ℕ × Ext.Port) :=
  (List.range (partitionPorts p).length).filterMap fun i =>
    ((partitionPorts p)[i]?).bind fun port =>
      if port.direction = .write then none else some (i, port)

/-- **The position of the written port**: `rd` for the short partition and `rs1` for the sponge
partition. `ports_writerIndex` shows it names `writerPort`.
`crates/binary-jolt-arith/src/keccak.rs:47`, `KeccakPartition::writer` -/
def writerIndex : Partition → ℕ
  | .short => 2
  | .sponge => 0

/-- **The written port** of a partition: the 4 digest words or the 25 state words.
`crates/binary-jolt-arith/src/keccak.rs:47`, `KeccakPartition::writer` -/
def writerPort (p : Partition) : Ext.Port :=
  keccakWrittenPort (fullFlavour p)

/-- The number of words of the written port: 4 or 25. -/
def writerWords (p : Partition) : ℕ :=
  (writerPort p).words

/-- **The pointer offset of a port lane.** Each port reserves the writer's width of offsets,
including narrower read ports. So lane `lane` of port `port` has offset
`port * writerWords + lane`.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:16`, `weight_offset` -/
def weightOffset (writerWords port lane : ℕ) : ℕ :=
  port * writerWords + lane

/-- The written port sits at `writerIndex` among the partition's ports.
`crates/binary-jolt-arith/src/keccak.rs:47`, `KeccakPartition::writer` -/
theorem ports_writerIndex (p : Partition) :
    (partitionPorts p)[writerIndex p]? = some (writerPort p) := by
  cases p <;> rfl

/-! ## The native statement -/

/-- The joint instance exponent is at least nine.
`crates/binary-jolt-arith/src/keccak.rs:82`, `KeccakNative::from_local_logs` -/
theorem nine_le_instanceLog (keccak : KeccakShape) : 9 ≤ keccak.instanceLog :=
  le_max_left _ _

/-- The low coordinates and the partition coordinate make up the joint instance point. -/
theorem low_add_top (keccak : KeccakShape) :
    keccak.low + keccak.top.toNat = keccak.instanceLog := by
  have nine := nine_le_instanceLog keccak
  have one : keccak.top.toNat ≤ 1 := by cases keccak.top <;> decide
  unfold KeccakShape.low
  omega

/-- **The GKR shape of the joint statement**: $2^n$ instances for the joint exponent $n$, and
segments of 12 rounds.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:179`, `Routing::work_shape` -/
def gkrShape (keccak : KeccakShape) : Piop.Keccak.Shape where
  nLog := keccak.instanceLog
  depth := Ledger.Full.keccakDepth
  depth_pos := by decide
  depth_dvd := by decide
  pack_le := le_trans (by decide) (nine_le_instanceLog keccak)

/-- **The joint instance point**: the low coordinates, then the partition coordinate when both
partitions are occupied.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:213-218`, `Routing::native_statement` -/
def instancePoint (keccak : KeccakShape) (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) : Fin keccak.instanceLog → F128 :=
  fun i => Fin.append low top (Fin.cast (low_add_top keccak).symm i)

/-- **The prover's per-partition output messages**: 25 output lanes and 2 output flags per
occupied partition, at the joint instance point. Partitions come short first.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:105`, `Proof` -/
structure NativeOutputs (keccak : KeccakShape) where
  /-- The output lanes of each partition. -/
  lanes : Fin keccak.partitions.length → Fin 25 → F128
  /-- The output flags of each partition. -/
  flags : Fin keccak.partitions.length → Fin 2 → F128

/-- **The absorbed output messages**, in transcript order: per partition its 25 lanes, then its
2 flags. The verifier absorbs them before it draws the partition coordinate.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:208-212`, `Routing::native_statement` -/
def outputMessages {keccak : KeccakShape} (outputs : NativeOutputs keccak) : List F128 :=
  (List.finRange keccak.partitions.length).flatMap fun c =>
    List.ofFn (outputs.lanes c) ++ List.ofFn (outputs.flags c)

/-- **The joint output lanes**: each lane is the sum over partitions of the corner factor times
that partition's lane.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:231-247`, `Routing::joint_lanes` -/
def jointLanes {keccak : KeccakShape} (top : Fin keccak.top.toNat → F128)
    (outputs : NativeOutputs keccak) : Fin 25 → F128 :=
  fun lane => ∑ c : Fin keccak.partitions.length, topFactor top c.val * outputs.lanes c lane

/-- **The native statement of the Keccak GKR.** It claims the joint output lanes at the joint
instance point. `low` is the `KeccakLow` draw. `top` is the `KeccakTop` draw, empty unless both
partitions are occupied.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:196`, `Routing::native_statement` -/
def nativeStatement (keccak : KeccakShape) (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) (outputs : NativeOutputs keccak) :
    Piop.Keccak.OutputClaim (gkrShape keccak) F128 :=
  ⟨instancePoint keccak low top, jointLanes top outputs⟩

/-! ## The lanes a record names -/

/-- **Port word `lane` of port `port` that a record names in `ram`.** It is RAM word
`bases[port] + lane` when the record's flavour uses the port. It is zero for an unused port and
for an inactive record. This is the word the RAM sources select at the record.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:131`, `PortFamily::plan_access` -/
def portWord (p : Partition) (record : KeccakPortRecord) (ram : Ram) (port : Fin 3)
    (lane : ℕ) : Word :=
  match record.flavour? (partitionSponge p) with
  | some call => if port.val < call.ports.length then ram (record.bases[port] + lane) else 0
  | none => 0

/-- **The padding constant of lane `lane`** for the record's flavour, zero for an inactive
record. Only the short flavours have nonzero constants.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:85`, `RamGatherPoint::add_input` -/
def constantWord (p : Partition) (record : KeccakPortRecord) (lane : ℕ) : Word :=
  match record.flavour? (partitionSponge p) with
  | some call => call.initConstant lane
  | none => 0

/-- **The contribution of one input port to lane `lane`**: the port word at `lane` minus the
port's first slot, inside the port's lanes, and zero outside them. -/
def inputPortWord (p : Partition) (record : KeccakPortRecord) (ram : Ram)
    (entry : ℕ × Ext.Port) (lane : ℕ) : Word :=
  if h : entry.1 < 3 then
    if entry.2.firstSlot ≤ lane ∧ lane < entry.2.firstSlot + entry.2.words then
      portWord p record ram ⟨entry.1, h⟩ (lane - entry.2.firstSlot)
    else 0
  else 0

/-- **The virtual input lanes of a record.** Lane `lane` is the XOR of the input ports' words at
that lane, XOR the flavour's padding constant. The RAM pre-state gathers check this input
against the GKR's input openings.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:74`, `RamGatherPoint::add_input` -/
def routedInput (p : Partition) (record : KeccakPortRecord) (ram : Ram) (lane : ℕ) : Word :=
  ((inputPorts p).map fun entry => inputPortWord p record ram entry lane).foldl (· ^^^ ·) 0 ^^^
    constantWord p record lane

/-- **The output lanes of a record in the RAM after the call.** Lane `lane` below the written
port's width is word `bases[writer] + lane` of `ram'`, when the record is active. Other lanes
are zero. The RAM post-state gathers check these lanes against the GKR's output opening.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117`, `RamGatherPoint::output` -/
def routedOutput (p : Partition) (record : KeccakPortRecord) (ram' : Ram) (lane : ℕ) : Word :=
  if lane < writerWords p then
    portWord p record ram' ⟨writerIndex p, by cases p <;> decide⟩ lane
  else 0

end BinaryJoltQed.Piop.Keccak.Link
