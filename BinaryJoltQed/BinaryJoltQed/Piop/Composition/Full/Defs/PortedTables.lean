import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Piop.Composition.Full.Defs.CommittedRecords
import BinaryJoltQed.Piop.Composition.Full.Defs.CrossingRecords
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.RunInventory
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Epoch1.Rows
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Endpoints
import BinaryJoltQed.Piop.Keccak.Link.Proofs.ExtensionFactor

/-!
# The port tables of a run, read from the full composition's committed data

The port exit reads a run's port families through a `PortInventory`. This file builds that
inventory over the committed oracles of the full verifier, `committedBundle s`. It reads from
the committed data whatever the Lean bundle can name. It takes the RAM history as an argument.

## Where Rust commits each input

Rust writes every family's records into rectangles of the committed trace sheets. One
commitment binds them all (`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace`).

* Keccak corner records. Each occupied partition's padded records go into the partition's
  rectangles (`crates/binary-jolt-prover/src/family.rs::FamilyWitness::write_committed_rows`;
  `crates/binary-jolt-prover/src/family/keccak_port.rs::collect_jobs`).
* Xbigint class tables. Each class's records go into the class's rectangles
  (`crates/binary-jolt-prover/src/prover/bigint.rs::collect_jobs`). The live count is
  public: it is the header entry's count
  (`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType::has_count`).
* Crossing records. Each crossing family's rows go into its rectangles
  (`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`).
* RAM history. Rust commits no RAM history. The memory batches certify the words that the
  readers read.
* The occupied families. Public: Rust reads them from the family exponents of the descriptor
  (`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::occupied`).

## What the Lean bundle names

`committedBundle s` holds the program's input oracle, the trace sheets and the advice table.
The sheets hold every committed bit, the record rectangles included. So:

* the crossing records are read from the sheets at the shape's crossing offset, after the
  Xgf128, Keccak and Zbc rectangles (`crossingRecords`);
* the Keccak corners take their capacities and exponents from the admitted shape, and their
  records from the sheets (`sheetKeccakRecords`, over the cells `Full.Epoch1.KeccakPartitionCells`);
* the Xbigint live counts come from the header (`classLive`), and the class tables from the
  sheets (`sheetClassTable`, over the cells `Full.Epoch1.BigintClassCells`);
* the RAM history is an argument `ram` here. No committed oracle carries it, in Rust or in Lean.
  `committedInventory` reads it from the memory read batch's history;
* the occupied families are read from the header's record entries (`occupied`).

## Main definitions

* `committedSheets`: the trace sheets.
* `committedCorners`, `classLive`: the Keccak corners and the Xbigint live counts.
* `occupied`: the port families that the run occupies.
* `baseInventory`, `committedTables`, `recordInventory`: the port inventory of a run over a
  given RAM history.

## Main statements

* `committedBy_recordInventory`: the inventory commits the run's tables.

The run's inventory with the memory read batch's history, and the port exit's claims over it,
are in `Defs/PortExit.lean`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Ports (BigintPortRecord KeccakPortRecord PortId Ram)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords LocalLogsOf)
open BinaryJoltQed.Piop.Reduce.Ports.Ported (PortedTables)
open BinaryJoltQed.Piop.Binary (PortInventory)
open Ledger.Full (KeccakShape)

variable {s : Shape}

/-! ## Readings of the committed data -/

/-- **The committed trace sheets** inside the full verifier's committed data. They follow the
program's input oracle, and the advice table follows them. -/
def committedSheets (data : (committedBundle s).Data) : TraceSheets s :=
  data.2.1

/-- **The Keccak corners of a run.** Each occupied partition takes its capacity and exponent
from the admitted shape's record entries, and its records from `keccakRecords`.

Why each premise: `admitted` makes every capacity positive. `hlogs` ties the Keccak shape's
local exponents to the same entries.
`crates/binary-jolt-prover/src/family.rs::FamilyWitness::write_committed_rows` -/
def committedCorners (admitted : s.IndexCompatible) {keccak : KeccakShape}
    (hlogs : LocalLogsOf keccak s.records)
    (keccakRecords : (committedBundle s).Data → Fin keccak.partitions.length → ℕ →
      KeccakPortRecord) (data : (committedBundle s).Data) : CornerRecords keccak s.records :=
  CornerRecords.ofAdmitted admitted hlogs (keccakRecords data)

/-- **The live count of Xbigint class `flavour`**: the count of the class's header entry, or zero
when the header has none. It is public.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType::has_count` -/
def classLive (s : Shape) (flavour : Fin 10) : ℕ :=
  s.records.liveCount (.bigint flavour)

/-- **The port families that a full shape occupies.** Rust lists a family in its RAM port plan
exactly when the family's record exponent is nonzero. That holds in three cases.

* A Keccak partition is occupied when the header has an entry for it. Its exponent is the record
  bits plus one, so it is never zero.
* An Xbigint class is occupied when its capacity is nonzero. Rust plans the key's ports from the
  placed class capacities, so a class with an empty live prefix still participates.
* A crossing family is occupied when its family capacity, the sum of its class capacities, is
  positive. Rust builds no record table for a zero capacity.

How to read it: `s.records` is the header's record entries.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::occupied`,
`crates/binary-jolt-verifier/src/statement/ports.rs::FamilyDescriptor::key_port_plan`,
`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::class_exponents`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::bigint_capacities`,
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_records` -/
def occupied (s : Shape) : PortId → Bool
  | .keccak sponge => (s.records.get (.keccak sponge)).isSome
  | .bigint flavour => decide (s.records.capacityOf (.bigint flavour) ≠ 0)
  | .straddleLoad =>
    decide (_root_.BinaryJoltQed.Full.Epoch1.familyCapacity s.records .straddleLoad ≠ 0)
  | .straddleStore =>
    decide (_root_.BinaryJoltQed.Full.Epoch1.familyCapacity s.records .straddleStore ≠ 0)

/-! ## The inventory of a run -/

variable (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (ram : (committedBundle s).Data → ℕ → Ram)

/-- **The base inventory of a run.** It holds the RAM history `ram`, the occupied families and the
crossing records read from the sheets. Its Keccak and Xbigint records are empty here:
`recordInventory` replaces them with the run's tables.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
def baseInventory : PortInventory (committedBundle s) where
  ram := ram
  present := occupied s
  records id data := match id with
    | .straddleLoad => crossingRecords s .load data
    | .straddleStore => crossingRecords s .store data
    | _ => []

/-- **The Keccak records of a run**, read from the committed sheets: corner `c`'s record at rank
`n`. -/
def committedKeccakRecords (data : (committedBundle s).Data) :
    Fin keccak.partitions.length → ℕ → KeccakPortRecord :=
  sheetKeccakRecords keccak (committedSheets data)

/-- **The Xbigint class tables of a run**, read from the committed sheets. -/
def committedClassTables (flavour : Fin 10) (data : (committedBundle s).Data) :
    List (BigintPortRecord flavour) :=
  sheetClassTable mirrors flavour (committedSheets data)

/-- **The record tables of a run**: the Keccak corners' padded tables and the Xbigint class
tables with their header live counts, all read from the committed sheets. -/
def committedTables : PortedTables (committedBundle s) :=
  PortedTables.ofCorners
    (committedCorners admitted hlogs (committedKeccakRecords (keccak := keccak)))
    (committedClassTables mirrors) (classLive s)

/-- **The port inventory of a run over the RAM history `ram`**: the base inventory, with every
Keccak partition and Xbigint class reading its records from `committedTables`. The run's own
history is the memory read batch's (`committedInventory`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
def recordInventory : PortInventory (committedBundle s) :=
  PortedTables.runInventory
    (committedCorners admitted hlogs (committedKeccakRecords (keccak := keccak)))
    (committedClassTables mirrors) (classLive s) (baseInventory ram)

/-- **The inventory of a run commits the run's tables.** This is the premise `committedBy` of the
provider laws. -/
theorem committedBy_recordInventory :
    (committedTables admitted hlogs mirrors).CommittedBy
      (recordInventory admitted hlogs mirrors ram) :=
  PortedTables.committedBy_runInventory _ _ _ _

end BinaryJoltQed.Piop.Composition.Full
