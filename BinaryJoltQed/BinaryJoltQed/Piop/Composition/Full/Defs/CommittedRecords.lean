import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Spec.Full.Defs.Placement.RecordCells
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Endpoints

/-!
# The Keccak and Xbigint records of a run, read from the committed sheets

The committed trace sheets hold every Keccak record and every Xbigint port record, in the
rectangles that `Full.Epoch1.keccakPartitionCells` and `Full.Epoch1.bigintClassCells` name. This
file reads them from the sheets of a full shape.

* A Keccak corner reads its partition's records by rank. The prover fills the ranks below the
  capacity, padding the live records with the dead record.
* An Xbigint class table is the class's live prefix: one record per rank below the header's live
  count.

## Ranks at or above the capacity

Rust gives these ranks no cells (`family/pointer/packed.rs::RecordRects`), so no committed bit backs
them. The readings here give them no cells either, and read them as zeros. No port table reads them:
a Keccak corner's table stops at the capacity, and an Xbigint class table stops at the live count,
which is at most the capacity.

## Main definitions

* `sheetKeccakRecords`: the record of each Keccak corner at each rank.
* `sheetClassTable`: the live port records of an Xbigint class.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Ports (BigintPortRecord KeccakPortRecord)
open BinaryJoltQed.Piop.Keccak.Link (cornerPartition)
open Ledger.Full (KeccakShape)

/-- **The cells of the Keccak partition `sponge`** of a full shape, `none` when the partition is
absent. -/
def keccakCells (s : Shape) (sponge : Bool) :
    Option _root_.BinaryJoltQed.Full.Epoch1.KeccakPartitionCells :=
  _root_.BinaryJoltQed.Full.Epoch1.keccakPartitionCells s.placement s.logT s.logKRam.toNat
    s.logKBytecode s.records sponge

/-- **The cells of Xbigint class `flavour`** of a full shape, `none` without a capacity.

Why `mirrors`: the digit widths of the Xbigint cycle pointer are a mirror of Rust's record
layout, as in the placement's admission. They depend on the trace exponent only, not on the
placement. The admission asks only that they form a balanced pointer.
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::geometry` -/
def classCells (s : Shape) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (flavour : Fin 10) : Option _root_.BinaryJoltQed.Full.Epoch1.BigintClassCells :=
  _root_.BinaryJoltQed.Full.Epoch1.bigintClassCells s.placement mirrors s.logT s.logKRam.toNat
    s.logKBytecode s.records flavour

/-- **The Keccak record of corner `c` at rank `rank`**, read from the sheets. A corner whose
partition has no cells reads the dead record.

How to read it: corner `c` is a partition of the Keccak shape `keccak`.
`crates/binary-jolt-prover/src/family.rs::FamilyWitness::write_committed_rows` -/
def sheetKeccakRecords {s : Shape} (keccak : KeccakShape) (sheets : TraceSheets s)
    (c : Fin keccak.partitions.length) (rank : ℕ) : KeccakPortRecord :=
  match keccakCells s (cornerPartition keccak c == .sponge) with
  | some cells => cells.readRecord (_root_.BinaryJoltQed.Full.Epoch1.readCell sheets) rank
  | none => KeccakPortRecord.dead

/-- **The table of Xbigint class `flavour`**, read from the sheets: the port records at the
ranks below the class's live count. A class without cells has an empty table.
`crates/binary-jolt-prover/src/prover/bigint.rs::collect_jobs`,
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType::has_count` -/
def sheetClassTable {s : Shape} (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (flavour : Fin 10) (sheets : TraceSheets s) : List (BigintPortRecord flavour) :=
  match classCells s mirrors flavour with
  | some cells =>
    (List.range (s.records.liveCount (.bigint flavour))).map
      (cells.readRecord (_root_.BinaryJoltQed.Full.Epoch1.readCell sheets) flavour)
  | none => []

end BinaryJoltQed.Piop.Composition.Full
