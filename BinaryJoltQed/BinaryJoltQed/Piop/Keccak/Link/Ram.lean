import BinaryJoltQed.Piop.Keccak.Link.Routing
import BinaryJoltQed.Piop.Router.Slots.Defs.Virtual

/-!
# The two Keccak RAM gathers

After the GKR the verifier holds three kinds of claims that name RAM words. The middle and the
input openings each split into a virtual input target. The output opening gives the output lanes
of each partition. Each claim becomes one RAM equation, an endpoint. An input endpoint pairs the
old words of the read ports with record and bit equality weights. An output endpoint pairs the
new words of the written port. Rust then draws one coefficient per endpoint and adds the
endpoints by source into two gathers: the pre-state gather and the post-state gather.

Both gathers are RAM gathers of `router.slots`. Their products stay on the records and route to
the memory and increment targets, so they add no trace term. The provider number of a weight is
the partition's position among the occupied partitions. That is its position among the increment
targets, since the Keccak flag families come first there.

## Main definitions

* `bitOf`, `wordValue`, `wordWeight`, `laneConstant`: words at the word-bit point.
* `Endpoint`, `OpeningPoint`, `OutputPoint`, `RamOpenings`: the RAM equations and their points.
* `inputEndpoint`, `outputEndpoint`, `ramEndpoints`: the endpoints in Rust's order.
* `scaleWeight`, `sideGather`, `coefficientPairs`, `registerGathers`: the two gathers for
  `router.slots`, with one coefficient per endpoint.
* `ramEndpoints_length`, `ramEvents_eq_endpoints`: one ledger draw per endpoint.

## Implementation notes

Rust merges the weights of all endpoints that share a provider and offset into one weight. Here
the gather keeps one scaled weight per endpoint and offset. The pairings, and so the residuals,
are linear in the weight, so both forms give the same gather sums.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open BinaryJoltQed.Ext
open Rv64i (Word)
open Ledger.Full (KeccakShape Partition)
open Ports (keccakFlavour)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable Weight)
open Router.Slots.Virtual (RoutedGather RamSide RamSources OffsetWeight)

variable {bundle : Interactive.OracleBundle}

/-! ## Words at the word-bit point -/

/-- Bit `b` of a word as a field element. -/
def bitOf (w : Word) (b : ℕ) : F128 :=
  if w.getLsbD b then 1 else 0

/-- **The value of a word at the word-bit point**: $\sum_b \mathrm{eq}(r, b)\, w_b$ over its 64
bits. It is the multilinear extension of the word's bits.
`crates/binary-jolt-verifier/src/points.rs:525`, `WordLift::evaluate` -/
def wordValue (bit : Fin 6 → F128) (w : Word) : F128 :=
  ∑ b ∈ Finset.range 64, eqIndex bit b * bitOf w b

/-- **The weight of one port lane**: `factor` times the record equality factor times the bit
equality factor. It is a rank-one word window at record zero.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:220`, `OmegaTensor::word_window`,
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:57`, `RamGatherPoint::weight` -/
def wordWeight {d : ℕ} (factor : F128) (record : Fin d → F128) (bit : Fin 6 → F128) :
    Weight F128 :=
  fun r b => factor * eqIndex record r * eqIndex bit b

/-- **The padding constants of a flavour at the lane and bit point**: the sum over the 32 lane
slots of the lane equality factor times the constant's value.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:86`, `RamGatherPoint::add_input` -/
def laneConstant (lane : Fin 5 → F128) (bit : Fin 6 → F128) (call : Ext.Keccak.Call) : F128 :=
  ∑ L ∈ Finset.range 32, eqIndex lane L * wordValue bit (call.initConstant L)

/-- The first `d` coordinates of a point, padded with zeros. -/
def lowPrefix {n : ℕ} (low : Fin n → F128) (d : ℕ) : Fin d → F128 :=
  fun i => if h : i.val < n then low ⟨i.val, h⟩ else 0

/-- A lane vector read at a natural index, zero past lane 24. -/
def laneAt (v : Fin 25 → F128) (lane : ℕ) : F128 :=
  if h : lane < 25 then v ⟨lane, h⟩ else 0

/-- **Word `lane` of the output of the dead state**: the permutation of the all-zero state. The
GKR includes it at every unallocated record.
`crates/binary-jolt-arith/src/records.rs:93`, `KeccakRecord::DEAD_OUTPUT` -/
def deadOutputWord (lane : ℕ) : Word :=
  if h : lane < 25 then (Ext.Keccak.permute (Vector.replicate 25 0))[lane] else 0

/-- **A word as a field element by its coefficient bits**, Rust's `F128::from_raw`. -/
def rawWord (w : Word) : F128 :=
  BF128Ghash.ofBitVec (BitVec.ofNat 128 w.toNat)

/-! ## The corners -/

/-- The partition at corner `c`. -/
def cornerPartition (keccak : KeccakShape) (c : Fin keccak.partitions.length) : Partition :=
  (keccak.partitions.get c).1

/-- The local record exponent at corner `c`. -/
def cornerLog (keccak : KeccakShape) (c : Fin keccak.partitions.length) : ℕ :=
  (keccak.partitions.get c).2.localLog

/-- **The joint factor of corner `c`** at an instance point: corner factor times zero-extension
factor. A joint target carries it on every term.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:84`, `RamGatherPoint::add_input` -/
def cornerFactor (keccak : KeccakShape) (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) (c : Fin keccak.partitions.length) : F128 :=
  topFactor top c.val * extensionFactor low (cornerLog keccak c)

/-! ## Endpoints -/

/-- **One RAM equation**: its source side, its value and its weights. It claims that the value
equals the sum of the weights' pairings with the RAM words.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:169`, `PortGatherEndpoint` -/
structure Endpoint where
  /-- The pre-state or post-state source. -/
  side : RamSide
  /-- The claimed value. -/
  value : F128
  /-- The weights, one per provider, offset and term. -/
  weights : List OffsetWeight

/-- **The point of a boundary opening**: the low and partition instance coordinates, then 5 lane
and 6 bit coordinates. Rust also reads a segment selector between lanes and bits. The selector
enters only the boundary split check, which belongs to the GKR finish.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:410-424`, `Routing::finish` -/
structure OpeningPoint (keccak : KeccakShape) where
  /-- The low instance coordinates. -/
  low : Fin keccak.low → F128
  /-- The partition coordinate, when both partitions are occupied. -/
  top : Fin keccak.top.toNat → F128
  /-- The lane coordinates. -/
  lane : Fin 5 → F128
  /-- The word-bit coordinates. -/
  bit : Fin 6 → F128

/-- **The weights of one corner in an input endpoint.** For each input port and each lane `ℓ` of
it, the weight reads offset `port * writerWords + ℓ`. Its factor is the corner factor times the
lane equality factor at the port's first slot plus `ℓ`.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:97`, `RamGatherPoint::add_input` -/
def inputWeights (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) : List OffsetWeight :=
  let p := cornerPartition keccak c
  (inputPorts p).flatMap fun entry => (List.range entry.2.words).map fun ℓ =>
    { provider := c.val
      offset := weightOffset (writerWords p) entry.1 ℓ
      table := tables c
      weight := wordWeight (cornerFactor keccak o.low o.top c * eqIndex o.lane
        (entry.2.firstSlot + ℓ)) (lowPrefix o.low (cornerLog keccak c)) o.bit }

/-- **The constants of one corner in an input endpoint.** A short corner adds, per flavour, the
corner factor times the flavour's input flag times its padding constants. A sponge corner adds
nothing.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:85`, `RamGatherPoint::add_input` -/
def inputConstants (keccak : KeccakShape) (o : OpeningPoint keccak)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) (c : Fin keccak.partitions.length) :
    F128 :=
  if cornerPartition keccak c = .short then
    ∑ f : Fin 2, cornerFactor keccak o.low o.top c * flags c f *
      laneConstant o.lane o.bit (keccakFlavour false f)
  else 0

/-- **The input endpoint of one boundary opening**, on the pre-state source. Its value is the
virtual input target plus every corner's constants. Its weights are every corner's input weights,
corner by corner. `flags` are the input flags of each corner.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-459`, `Routing::finish` -/
def inputEndpoint (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (o : OpeningPoint keccak) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) : Endpoint where
  side := .pre
  value := target + ∑ c, inputConstants keccak o flags c
  weights := (List.finRange keccak.partitions.length).flatMap (inputWeights keccak tables o)

/-- **The points of the output opening at each corner**, after Rust permutes the opening into
the partition's record order: the record and bit coordinates per corner, and the shared lane
coordinates.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:478-485`, `Routing::finish` -/
structure OutputPoint (keccak : KeccakShape) where
  /-- The record coordinates of each corner. -/
  record : Fin keccak.partitions.length → ℕ → F128
  /-- The lane coordinates of the output opening. -/
  lane : Fin 5 → F128
  /-- The word-bit coordinates of each corner. -/
  bit : Fin keccak.partitions.length → Fin 6 → F128

/-- **The output endpoint of corner `c`**, on the post-state source. Its value sums, over the
written lanes, the word scale times the lane factor times the claimed output plus the padded
dead output. Its weights read the written port's lanes with the zero-extension factor only.
`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117`, `RamGatherPoint::output` -/
def outputEndpoint (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) : Endpoint :=
  let p := cornerPartition keccak c
  let extension := extensionFactor low (cornerLog keccak c)
  let padding := 1 + extension * (outputs.flags c 0 + outputs.flags c 1)
  { side := .post
    value := ∑ ℓ ∈ Finset.range (writerWords p), eqIndex (q.bit c) 0 * eqIndex q.lane ℓ *
      (laneAt (outputs.lanes c) ℓ + padding * rawWord (deadOutputWord ℓ))
    weights := (List.range (writerWords p)).map fun ℓ =>
      { provider := c.val
        offset := weightOffset (writerWords p) (writerIndex p) ℓ
        table := tables c
        weight := wordWeight (extension * eqIndex q.lane ℓ)
          (fun i : Fin (cornerLog keccak c) => q.record c i.val) (q.bit c) } }

/-- **The RAM claims after the GKR**: the middle and input opening points with their virtual
input targets, the short partition's input flags, and the output points. The short flags are
zero when no short partition is occupied.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:59`, `SplitTargets` -/
structure RamOpenings (keccak : KeccakShape) where
  /-- The middle opening's point. -/
  middle : OpeningPoint keccak
  /-- The middle opening's virtual input target. -/
  middleTarget : F128
  /-- The input opening's point. -/
  inputs : OpeningPoint keccak
  /-- The input opening's virtual input target. -/
  inputTarget : F128
  /-- The input flags of the short partition. -/
  shortFlags : Fin 2 → F128
  /-- The output opening's points. -/
  output : OutputPoint keccak

/-- **The RAM endpoints in Rust's order**: the middle input endpoint, the input endpoint, then
one output endpoint per corner. The middle opening's input flags are the output flags. The input
opening's flags are the short flags on a short corner and zero on a sponge corner.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-491`, `Routing::finish` -/
def ramEndpoints (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    List Endpoint :=
  [inputEndpoint keccak tables r.middle r.middleTarget outputs.flags,
    inputEndpoint keccak tables r.inputs r.inputTarget fun c =>
      if cornerPartition keccak c = .short then r.shortFlags else 0] ++
    (List.finRange keccak.partitions.length).map (outputEndpoint keccak tables low outputs r.output)

/-! ## Registration -/

/-- A weight scaled by a coefficient. -/
def scaleWeight (coefficient : F128) (w : OffsetWeight) : OffsetWeight :=
  { w with weight := fun r b => coefficient * w.weight r b }

/-- **The gather of one source side**: the endpoints on that side, each scaled by its
coefficient. Its share is the sum of the scaled values.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:190-216`, `register_port_gathers_with` -/
def sideGather (sources : RamSources bundle) (side : RamSide)
    (pairs : List (F128 × Endpoint)) : RoutedGather bundle :=
  let own := pairs.filter fun ce => decide (ce.2.side = side)
  RoutedGather.ofRam side sources (own.map fun ce => ce.1 * ce.2.value).sum
    (own.flatMap fun ce => ce.2.weights.map (scaleWeight ce.1))

/-- **Each endpoint with its own coefficient.** Rust draws one coefficient per endpoint. So the
coefficients are a function on the endpoint positions, and no endpoint goes without one.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:192-197`, `register_port_gathers_with` -/
def coefficientPairs (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128) :
    List (F128 × Endpoint) :=
  List.ofFn fun i => (coefficients i, endpoints[i])

/-- **The two Keccak RAM gathers**, pre-state first. Endpoint `i` takes coefficient `i`. These
are the Keccak gathers that `router.slots` receives.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:177`, `register_port_gathers`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:131-140`, `RoutedClaims::register_ram` -/
def registerGathers (sources : RamSources bundle) (endpoints : List Endpoint)
    (coefficients : Fin endpoints.length → F128) : List (RoutedGather bundle) :=
  [sideGather sources .pre (coefficientPairs endpoints coefficients),
    sideGather sources .post (coefficientPairs endpoints coefficients)]

/-! ## The ledger draws -/

/-- **There are two endpoints plus one per partition.** -/
theorem ramEndpoints_length (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    (ramEndpoints keccak tables low outputs r).length = 2 + keccak.partitions.length := by
  simp [ramEndpoints]
  omega

/-- **The ledger's RAM row draws one coefficient per endpoint**: one linear group of two plus
one per partition, as `register_port_gathers` draws them.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::register_ram` -/
theorem ramEvents_eq_endpoints (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) :
    keccak.ramEvents =
      Ledger.Full.plainLinear .keccakRam (ramEndpoints keccak tables low outputs r).length := by
  rw [ramEndpoints_length]
  rfl

/-! ## What the sources name -/

/-- Port word `lane` of port position `port`, zero past the third port. -/
def portWordAt (p : Partition) (record : Ports.KeccakPortRecord) (ram : Ports.Ram) (port : ℕ)
    (lane : ℕ) : Word :=
  if h : port < 3 then portWord p record ram ⟨port, h⟩ lane else 0

/-- **The increment word of a record at lane `lane`**: the record's own committed increment, zero
past lane 24. On the written port it is the old word XOR the new word.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs:51`, `KeccakPortRecord::place` -/
def incrementWord (record : Ports.KeccakPortRecord) (lane : ℕ) : Word :=
  if h : lane < 25 then record.increment[lane] else 0

/-- **The output word of the written port at lane `lane`**: the old word in `ram` XOR the record's
own increment. This is the port-local output word of the access, as `PortAccess.readAfter`
defines it. It is not the RAM after the cycle when another access of that cycle writes the word.
The record's increment is the old word XOR the word the call writes
(`crates/binary-jolt-arith/src/records.rs:177-181`, `KeccakRecord::from_ports_with_output`). -/
def writtenWord (p : Partition) (record : Ports.KeccakPortRecord) (ram : Ports.Ram) (lane : ℕ) :
    Word :=
  portWordAt p record ram (writerIndex p) lane ^^^ incrementWord record lane

/-- **The RAM sources name the records' port words.** Take a live record of corner `c` and a
bit below 64. At each lane of each input port, the old source holds that bit of the port word
in the RAM before the record's cycle. At each lane of the written port, the old source plus the
increment holds that bit of the old word XOR the record's own increment. `ramAt t` is the RAM
before cycle `t`.

Why the RAM depends on the cycle: two calls that touch the same words at different cycles read
different values, as when one sponge absorbs twice. Why the lanes are each port's own lanes:
offset `port * width + lane` names one port and lane only for those lanes, and the endpoints
use no others. A port that the record's flavour does not use names the zero word.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:131`, `PortFamily::plan_access` -/
structure SourcesName (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (sources : RamSources bundle) (data : bundle.Data) : Prop where
  /-- The old source holds the old word of each input port lane. -/
  old : ∀ c, ∀ entry ∈ inputPorts (cornerPartition keccak c), ∀ lane < entry.2.words,
    ∀ record < (tables c).live, ∀ bit < 64,
    sources.old data c.val (weightOffset (writerWords (cornerPartition keccak c)) entry.1 lane)
      record bit =
      bitOf (portWordAt (cornerPartition keccak c) (records c record)
        (ramAt (records c record).cycle) entry.1 lane) bit
  /-- The old source plus the increment holds the output word of each written lane. -/
  new : ∀ c, ∀ lane < writerWords (cornerPartition keccak c), ∀ record < (tables c).live,
    ∀ bit < 64,
    sources.old data c.val (weightOffset (writerWords (cornerPartition keccak c))
        (writerIndex (cornerPartition keccak c)) lane) record bit +
      sources.increment data c.val (weightOffset (writerWords (cornerPartition keccak c))
        (writerIndex (cornerPartition keccak c)) lane) record bit =
      bitOf (writtenWord (cornerPartition keccak c) (records c record)
        (ramAt (records c record).cycle) lane) bit

/-- **The input port words of the records at an opening point.** Per corner, input port and
port lane, it takes the corner factor times the lane factor times the sum over live records of the
record factor times the port word. Each record reads the RAM before its cycle. The order of the
sums follows the endpoint's weights. -/
def inputValue (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (o : OpeningPoint keccak) : F128 :=
  ∑ c, ((inputPorts (cornerPartition keccak c)).map fun entry =>
    ((List.range entry.2.words).map fun ℓ =>
      cornerFactor keccak o.low o.top c * eqIndex o.lane (entry.2.firstSlot + ℓ) *
        ∑ r ∈ Finset.range (tables c).live, eqIndex (lowPrefix o.low (cornerLog keccak c)) r *
          wordValue o.bit
            (portWordAt (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
              entry.1 ℓ)).sum).sum

/-- **The written words of corner `c`'s records at the output point.** Per written lane, it takes
the extension factor times the lane factor times the sum over live records of the record factor
times the record's output word: its old word before its cycle XOR its own increment. -/
def outputValue (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (low : Fin keccak.low → F128) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) : F128 :=
  ((List.range (writerWords (cornerPartition keccak c))).map fun ℓ =>
    extensionFactor low (cornerLog keccak c) * eqIndex q.lane ℓ *
      ∑ r ∈ Finset.range (tables c).live,
        eqIndex (fun i : Fin (cornerLog keccak c) => q.record c i.val) r *
          wordValue (q.bit c) (writtenWord (cornerPartition keccak c) (records c r)
            (ramAt (records c r).cycle) ℓ)).sum

end BinaryJoltQed.Piop.Keccak.Link
