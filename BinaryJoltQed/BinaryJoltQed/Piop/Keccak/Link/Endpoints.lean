import BinaryJoltQed.Piop.Keccak.Defs.Opening
import BinaryJoltQed.Piop.Keccak.Link.Split
import BinaryJoltQed.Spec.Full.Defs.Header
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The Keccak RAM endpoints from the partition geometry and the GKR claims

`ramEndpointsAt` takes the record tables, the GKR points and the partition shape as separate
arguments. They need not match: a corner of local exponent 0 could get a table of two records.
Rust reads each partition's capacity from its record entry in the header. The table spans that
capacity, padding included, and its record exponent is derived from it. A Keccak entry carries no
live count, so the gathers read no shorter prefix. This module builds the endpoints that way. The
tables come from the occupied partitions and their header capacities. The points come from the
openings of one successful GKR tail, run on the native statement of the same output messages. The
targets come from the split values that pass Rust's boundary split check (`Split.lean`).

## Main definitions

* `cornerType`, `cornerCapacity`: the header record type and admitted capacity of a corner.
* `CornerRecords`: the records of each occupied partition, over the header's capacities.
* `CornerRecords.tables`: the record tables, each as long as its corner's capacity.
* `NativeTail`: a successful GKR tail on the native statement.
* `checkedOpenings`: the RAM openings at the GKR claims and the checked split.
* `checkedEndpoints`: the RAM endpoints from the geometry and the native tail.

## Main statements

* `CornerRecords.capacity_le`: a capacity fits the cube of its exponent.
* `CornerRecords.tables_logRecords`, `CornerRecords.tables_live`, `CornerRecords.tables_pointer`,
  `CornerRecords.tables_live_le`: the tables fit the corners, span their capacities and point at
  the records' cycles.
* `checkedEndpoints_eq`: the checked endpoints are `ramEndpoints` at the claims' points.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open BinaryJoltQed.Full.Epoch1 (RecordEntries RecordType)

/-- **The header record type of corner `c`**: the Keccak type of the corner's partition.
`crates/binary-jolt-arith/src/family/capacity/entries.rs:12`, `RecordType` -/
def cornerType (keccak : KeccakShape) (c : Fin keccak.partitions.length) : RecordType :=
  .keccak (cornerPartition keccak c == .sponge)

/-- **The admitted capacity of corner `c`**: the capacity of its partition's record entry in the
header `entries`. It is zero when the header has no such entry.

Rust reads the same number from the header. It becomes the port shape's capacity, then the
partition geometry's capacity, which fixes the table length and the record exponent.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs:83`,
`RecordEntries::capacity`;
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs:16`, `build_keccak`;
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::LinkGeometry::routing` -/
def cornerCapacity (keccak : KeccakShape) (entries : RecordEntries)
    (c : Fin keccak.partitions.length) : ℕ :=
  entries.capacityOf (cornerType keccak c)

/-- **The records of each occupied partition, over the header's capacities.** Corner `c` reads
`records c n` at each rank `n` below its admitted capacity `cornerCapacity keccak entries c`.

How to read it: the records are the prover's records in cycle order, padded with the dead record
up to the capacity. Every rank below the capacity is read. A Keccak entry has no live count, so
there is no shorter prefix. The capacity comes from the header, not from the exponent: capacities
three and four share exponent two.

Why each premise: `capacity_pos` holds because the header admits only positive capacities, so
each occupied partition has an entry. `cornerLog_eq` is Rust's exponent rule, the bit width of
`capacity - 1`, which is `clog2`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:581`, `Routing::partition`;
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs:119`,
`KeccakPortShape::records`;
`crates/binary-jolt-arith/src/family/capacity/entries.rs:110`, `RecordType::has_count` -/
structure CornerRecords (keccak : KeccakShape) (entries : RecordEntries) where
  /-- Every occupied partition has a record entry of positive capacity. -/
  capacity_pos : ∀ c, 0 < cornerCapacity keccak entries c
  /-- Each corner's local exponent is the bit width of its capacity minus one. -/
  cornerLog_eq : ∀ c,
    cornerLog keccak c = BinaryJoltQed.Full.clog2 (cornerCapacity keccak entries c)
  /-- The records of each corner, by rank. They are supplied: nothing here identifies them with
  the committed checkpoint and flag rectangles whose geometry Rust checks. -/
  records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord

section Tables

variable {keccak : KeccakShape} {entries : RecordEntries}

/-- **A capacity fits its exponent's cube**: `capacity ≤ 2 ^ cornerLog`. -/
theorem CornerRecords.capacity_le (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) :
    cornerCapacity keccak entries c ≤ 2 ^ cornerLog keccak c := by
  rw [g.cornerLog_eq c]
  exact BinaryJoltQed.Full.le_two_pow_clog2 _

/-- **The record tables of the corners.** Corner `c`'s table has the partition's local exponent
as its record exponent, the admitted capacity as its length, and each record's own cycle as its
pointer. Rust's table length is the partition geometry's `capacity`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:545`, `Routing::new`;
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:581`, `Routing::partition` -/
def CornerRecords.tables (g : CornerRecords keccak entries) (c : Fin keccak.partitions.length) :
    RecordTable :=
  ⟨cornerLog keccak c, cornerCapacity keccak entries c, fun n => (g.records c n).cycle⟩

/-- Corner `c`'s table has the corner's exponent. -/
theorem CornerRecords.tables_logRecords (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) : (g.tables c).logRecords = cornerLog keccak c :=
  rfl

/-- Corner `c`'s table spans the corner's admitted capacity. -/
theorem CornerRecords.tables_live (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) : (g.tables c).live = cornerCapacity keccak entries c :=
  rfl

/-- Each pointer of corner `c`'s table is the cycle of that record. -/
theorem CornerRecords.tables_pointer (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (n : ℕ) : (g.tables c).pointer n = (g.records c n).cycle :=
  rfl

/-- **Corner `c`'s records fit its table**, from `capacity ≤ 2 ^ cornerLog`. -/
theorem CornerRecords.tables_live_le (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) : (g.tables c).live ≤ 2 ^ (g.tables c).logRecords :=
  g.capacity_le c

end Tables

/-- **The RAM openings at the GKR claims.** The middle and input points come from the claims'
boundary openings, the output points from the output opening. The targets and the short flags
are the checked split values.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-424`, `Routing::finish` -/
def checkedOpenings (keccak : KeccakShape) (claims : Piop.Keccak.Claims (gkrShape keccak) F128)
    (split : CheckedSplit keccak claims) : RamOpenings keccak where
  middle := openingPointOf keccak (boundaryPoint split.middle)
  middleTarget := split.targets.middle.input
  inputs := openingPointOf keccak (boundaryPoint claims.inputs)
  inputTarget := split.targets.inputs.input
  shortFlags := split.targets.shortFlags
  output := outputPointOf keccak fun i => claims.output.point (Fin.cast rfl i)

/-- **A successful GKR tail on the native statement.** The native statement comes from the
`KeccakLow` draw, the `KeccakTop` draw and the output messages. The tail verifier accepts it and
returns `claims`. Rust then passes the same output messages to the finish.

How to read it: the head and the layers are not checked here. `head`, `committed` and `claim`
are their results, which the tail reads.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:621-630`, `Routing::verify` -/
structure NativeTail (keccak : KeccakShape) (params : Piop.Keccak.Params F128) where
  /-- The `KeccakLow` draw. -/
  low : Fin keccak.low → F128
  /-- The `KeccakTop` draw, empty unless both partitions are occupied. -/
  top : Fin keccak.top.toNat → F128
  /-- The prover's output lanes and flags. -/
  outputs : NativeOutputs keccak
  /-- The head challenges: the segment point, then the lane point. -/
  head : Piop.Keccak.HeadChallenges (gkrShape keccak) F128
  /-- The first committed scalar. -/
  committed : F128
  /-- The last layer claim. -/
  claim : Piop.Keccak.Claim (gkrShape keccak) F128
  /-- The tail messages. -/
  messages : Piop.Keccak.TailMessages (gkrShape keccak) F128
  /-- The tail challenges. -/
  challenges : Piop.Keccak.TailChallenges (gkrShape keccak) F128
  /-- The openings that the tail returns. -/
  claims : Piop.Keccak.Claims (gkrShape keccak) F128
  /-- The tail accepts the native statement and returns `claims`. -/
  accepts : Piop.Keccak.verifyTail params (nativeStatement keccak low top outputs) head committed
    claim messages challenges = some claims

/-- **The RAM endpoints from the partition geometry, the native tail and the checked split**, in
Rust's order. The tables come from `records`. The middle, input and output points come from the
tail's openings. The `KeccakLow` draw and the output messages are the tail's own. The targets
and the short flags come from the split values that passed Rust's check.

A checked split exists only with a middle opening, as in Rust: depth 12 always has two segments.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-491`, `Routing::finish` -/
def checkedEndpoints (keccak : KeccakShape) {params : Piop.Keccak.Params F128}
    {entries : RecordEntries} (records : CornerRecords keccak entries)
    (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) : List Endpoint :=
  ramEndpoints keccak records.tables run.low run.outputs (checkedOpenings keccak run.claims split)

/-- **The checked endpoints are `ramEndpoints` over the corner tables**, at the checked
openings. So every statement about `ramEndpoints` holds for them, with tables that fit the
partitions. -/
theorem checkedEndpoints_eq (keccak : KeccakShape) {params : Piop.Keccak.Params F128}
    {entries : RecordEntries} (records : CornerRecords keccak entries)
    (run : NativeTail keccak params)
    (split : CheckedSplit keccak run.claims) :
    checkedEndpoints keccak records run split =
      ramEndpoints keccak records.tables run.low run.outputs
        (checkedOpenings keccak run.claims split) :=
  rfl

end BinaryJoltQed.Piop.Keccak.Link
