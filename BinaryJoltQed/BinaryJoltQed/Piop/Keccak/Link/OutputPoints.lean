import BinaryJoltQed.Piop.Keccak.Link.Ram

/-!
# The RAM points that Rust derives from the GKR openings

The Keccak GKR ends with three openings. The middle and input openings have the coordinates
(instance, lane, segment, bit). The output opening has the coordinates (instance, lane, bit).
Here there are $n$ instance coordinates, 5 lane coordinates, one segment coordinate and 6 bit
coordinates.

Each output endpoint reads the output opening in its partition's local order. Rust keeps the
first `records` instance coordinates and the lane and bit coordinates. It then permutes them into
the order (bit, lane, record). The first 6 coordinates are the bit point, and the coordinates from
position 11 on are the record point.

This module transcribes those steps on lists, as Rust computes them on slices. It also gives the
points as functions of the openings, and the RAM endpoints at them with no free point parameter.
`Proofs/OutputPoints.lean` proves that the two forms agree.

## Main definitions

* `outputPermutation`, `permuteOutput`, `partitionPoint`, `cornerOutputPoint`, `lanePoint`:
  Rust's derivation of the output points.
* `outputPointOf`, `openingPointOf`: the points of the openings as functions.
* `ramEndpointsAt`: the RAM endpoints at the points of the three openings.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)

/-! ## Rust's derivation on lists -/

/-- **Rust's output permutation.** Position `k` of the permuted point reads coordinate `k` of this
list. The list names the 6 bit coordinates, then the 5 lane coordinates, then the `records`
record coordinates of a local point in (record, lane, bit) order.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/keccak/shard.rs:16`,
`KeccakRecordShape::output_permutation` -/
def outputPermutation (records : ℕ) : List ℕ :=
  List.range' (records + 5) 6 ++ List.range' records 5 ++ List.range records

/-- **Rust's permuted output point.** It fails unless the local point has `records + 11`
coordinates. Rust also fails when a permutation entry is out of range. That cannot happen after
the length check, by `outputPermutation_lt`, so here a read past the end gives zero.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/keccak/shard.rs:22`,
`KeccakRecordShape::permute_output` -/
def permuteOutput (records : ℕ) (point : List F128) : Option (List F128) :=
  if point.length = records + 11 then
    some ((outputPermutation records).map fun i => point.getD i 0)
  else none

/-- **Rust's local point of a partition**: the first `records` coordinates of the opening, then
its coordinates from `nLog` on. `nLog` is the joint instance exponent. Rust fails when either
slice is out of range.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:320`, `Routing::partition_point` -/
def partitionPoint (nLog records : ℕ) (opening : List F128) : Option (List F128) :=
  if records ≤ opening.length ∧ nLog ≤ opening.length then
    some (opening.take records ++ opening.drop nLog)
  else none

/-- **Rust's bit point and record point of one corner**, from the output opening. Rust permutes
the local point, reads the bit point from its first 6 coordinates and the record point from
position 11 on. It fails when the point is too short for either read.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:478-485`, `Routing::finish` -/
def cornerOutputPoint (nLog records : ℕ) (opening : List F128) :
    Option (List F128 × List F128) :=
  ((partitionPoint nLog records opening).bind (permuteOutput records)).bind fun point =>
    if 6 ≤ point.length ∧ 11 ≤ point.length then some (point.take 6, point.drop 11) else none

/-- **Rust's lane point of the output opening**: the 5 coordinates that follow the instance
coordinates, which are all but the last 11.
`crates/binary-jolt-keccak-gkr/src/claims.rs:42`, `Claims::lane_point` -/
def lanePoint (opening : List F128) : List F128 :=
  (opening.drop (opening.length - 11)).take 5

/-! ## The points as functions of the openings -/

/-- **The output points at the output opening.** The opening has $n + 11$ coordinates for the
joint instance exponent $n$. Every corner reads its record point from the first instance
coordinates. Every corner reads the same bit point, the last 6 coordinates. The lane point is
the 5 coordinates after the instance. `cornerOutputPoint_eq` shows that Rust computes these. -/
def outputPointOf (keccak : KeccakShape) (opening : Fin (keccak.instanceLog + 11) → F128) :
    OutputPoint keccak where
  record _ i := if h : i < keccak.instanceLog + 11 then opening ⟨i, h⟩ else 0
  lane l := opening ⟨keccak.instanceLog + l.val, by omega⟩
  bit _ b := opening ⟨keccak.instanceLog + 5 + b.val, by omega⟩

/-- The low instance coordinates are among the instance coordinates. -/
theorem low_le_instanceLog (keccak : KeccakShape) : keccak.low ≤ keccak.instanceLog := by
  have := low_add_top keccak
  omega

/-- **The point of a middle or input opening.** The opening has $n + 12$ coordinates: the
instance, 5 lane coordinates, the segment selector and 6 bit coordinates. The instance splits
into the low coordinates and the partition coordinate.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:410-424`, `Routing::finish` -/
def openingPointOf (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128) :
    OpeningPoint keccak where
  low i := point ⟨i.val, by have := low_le_instanceLog keccak; omega⟩
  top i := point ⟨keccak.low + i.val, by have := low_add_top keccak; omega⟩
  lane l := point ⟨keccak.instanceLog + l.val, by omega⟩
  bit b := point ⟨keccak.instanceLog + 6 + b.val, by omega⟩

/-- **The RAM endpoints at the GKR openings**, in Rust's order. The points come from the middle,
input and output openings, as Rust derives them. The other arguments are the claimed values:
the virtual input targets, the short partition's input flags and the partition outputs.
`low` is the `KeccakLow` draw, which gives the output endpoints' extension factors.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-491`, `Routing::finish` -/
def ramEndpointsAt (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)
    (middle inputs : Fin (keccak.instanceLog + 12) → F128) (middleTarget inputTarget : F128)
    (shortFlags : Fin 2 → F128) (output : Fin (keccak.instanceLog + 11) → F128) :
    List Endpoint :=
  ramEndpoints keccak tables low outputs
    { middle := openingPointOf keccak middle
      middleTarget := middleTarget
      inputs := openingPointOf keccak inputs
      inputTarget := inputTarget
      shortFlags := shortFlags
      output := outputPointOf keccak output }

end BinaryJoltQed.Piop.Keccak.Link
