import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.IdleRows
import BinaryJoltQed.Piop.Keccak.Link.Endpoints
import BinaryJoltQed.Piop.Keccak.Link.Proofs.PortBridge
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The Keccak descriptor reads the committed table of its corner

`keccakDescriptor` takes its records as a parameter. This file names them: the committed Keccak
table of one corner of the Keccak link, padding included. A corner's table spans its admitted
capacity, so it fits the descriptor's capacity, and its record exponent is the corner's.

The committed records of this table are the ones the Keccak link's RAM gathers read
(`cornerCommitted`), and their cycles are the link table's pointers.

## Main definitions

* `cornerPortTable`: the committed Keccak table of a corner, as a list of records.

## Main statements

* `cornerPortTable_fits`: the table fits the corner's admitted capacity.
* `keccakRecordBits_cornerCapacity`: the descriptor's record bits are the corner's exponent.
* `keccakReads_cornerPortTable`: the descriptor's reads are the link's committed records.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open BinaryJoltQed.Piop.Ports (KeccakPortRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerCapacity cornerLog cornerPartition
  partitionSponge cornerCommitted)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open Memory.Read.Epoch1 (Endpoint)

variable {keccak : KeccakShape} {entries : RecordEntries}

/-- **The committed Keccak table of corner `c`**: its records at every rank below the corner's
admitted capacity. The prover pads the live records with the dead record up to that capacity, so
the table may hold idle rows.

Read `g.records c n` as the record at rank `n` of corner `c`. The partition of the corner fixes
the descriptor's `sponge` as `partitionSponge (cornerPartition keccak c)`.

`keccak_port/record.rs::KeccakPortShape::records` -/
def cornerPortTable (g : CornerRecords keccak entries) (c : Fin keccak.partitions.length) :
    List KeccakPortRecord :=
  List.ofFn fun n : Fin (cornerCapacity keccak entries c) => g.records c n

/-- Corner `c`'s table has one row per rank below its admitted capacity. -/
theorem cornerPortTable_length (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) :
    (cornerPortTable g c).length = cornerCapacity keccak entries c := by
  simp [cornerPortTable]

/-- **The table fits the corner's capacity**: the premise `fits` of the Keccak descriptor's laws,
with the corner's admitted capacity as the descriptor's capacity. -/
theorem cornerPortTable_fits (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) :
    (cornerPortTable g c).length ≤ cornerCapacity keccak entries c :=
  (cornerPortTable_length g c).le

/-- The table fits the record cube of the corner's exponent. -/
theorem cornerPortTable_length_le (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) :
    (cornerPortTable g c).length ≤ 2 ^ cornerLog keccak c :=
  (cornerPortTable_length g c).trans_le (g.capacity_le c)

/-- **The descriptor's record bits are the corner's exponent**: the bit width of `capacity - 1`
is the corner's local exponent, by Rust's exponent rule.

`keccak_port/shape.rs::KeccakPortShape::record_bits` -/
theorem keccakRecordBits_cornerCapacity (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) :
    keccakRecordBits (cornerCapacity keccak entries c) = cornerLog keccak c := by
  rw [g.cornerLog_eq c, BinaryJoltQed.Full.clog2, BinaryJoltQed.Full.bitWidth_eq_size]
  rfl

/-- **The descriptor's reads are the link's committed records**: the reads of corner `c`'s table
are `cornerCommitted`, which the Keccak RAM gathers read. -/
theorem keccakReads_cornerPortTable (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (endpoints : List Endpoint) :
    (keccakReads (partitionSponge (cornerPartition keccak c)) (cornerPortTable g c)
        endpoints).records = cornerCommitted keccak g.tables g.records c := by
  simp only [keccakReads, cornerPortTable, cornerCommitted, List.map_ofFn]
  rfl

/-- Row `n` of corner `c`'s table has the link table's pointer `n` as its cycle. -/
theorem cornerPortTable_cycle (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (n : ℕ) (h : n < (cornerPortTable g c).length) :
    (cornerPortTable g c)[n].cycle = (g.tables c).pointer n := by
  simp only [cornerPortTable, List.getElem_ofFn, CornerRecords.tables_pointer]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
