import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ProviderLaws
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.CornerTable
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.Flags

/-!
# The port inventory of a run, from the committed record tables

The port exit reads the run's families through a `PortInventory`. Its Keccak and Xbigint records
must be the tables that the run commits (`PortedTables.CommittedBy`). This file builds those
tables from the committed records that the other stages already read:
* a Keccak partition's table is its corner's table in the Keccak link, padding included
  (`cornerPortTable`), which is what the link's `GroupFlags` member checks;
* an Xbigint class's table and live count are those of the class's record phase.

The inventory of a run then keeps the RAM history, the occupied families and the crossing
records of a base inventory, and takes the Keccak and Xbigint records from these tables. It
commits them by construction.

No definition of the full composition reads these tables from its oracle data yet. So the
corner records, the class tables and the base inventory are parameters here.

## Main definitions

* `cornerOf`, `cornerTableOf`: the corner of a partition and its committed table.
* `PortedTables.ofCorners`: the tables of a run from the Keccak corners and the class tables.
* `PortedTables.runInventory`: the inventory of a run.

## Main statements

* `cornerOf_cornerPartition`: the corner of a corner's own partition is that corner.
* `PortedTables.ofCorners_keccak`: a partition's table is its corner's committed table.
* `PortedTables.ofCorners_exclusive`: at most one flag per row, from every corner's tables.
* `PortedTables.committedBy_runInventory`: the inventory of a run commits its tables.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (BigintPortRecord KeccakPortRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerCapacity cornerPartition
  partitionSponge)
open Ledger.Full (KeccakShape Partition)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open BinaryJoltQed.Piop.Binary (PortInventory)

variable {O : OracleBundle} {keccak : KeccakShape} {entries : RecordEntries}

/-! ## The corner of a partition -/

/-- The occupied partitions are distinct. -/
theorem nodup_partitions (keccak : KeccakShape) : (keccak.partitions.map Prod.fst).Nodup := by
  rcases keccak with ⟨_ | _, _ | _, _⟩ <;> simp [KeccakShape.partitions]

/-- `partitionSponge` tells the two partitions apart. -/
theorem partitionSponge_injective : Function.Injective partitionSponge := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **Two corners of the same partition are the same corner.** -/
theorem cornerPartition_eq {c c' : Fin keccak.partitions.length}
    (same : partitionSponge (cornerPartition keccak c) =
      partitionSponge (cornerPartition keccak c')) : c = c' := by
  have h := partitionSponge_injective same
  unfold cornerPartition at h
  have hc : (keccak.partitions.map Prod.fst)[(c : ℕ)]'(by simp) =
      (keccak.partitions.map Prod.fst)[(c' : ℕ)]'(by simp) := by
    simpa using h
  exact Fin.ext ((nodup_partitions keccak).getElem_inj_iff.mp hc)

/-- **The corner of partition `sponge`**: the corner whose partition is `sponge`, if the
partition is occupied. Read `sponge = true` as the sponge partition, `false` as the short one.

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::partition` -/
def cornerOf (keccak : KeccakShape) (sponge : Bool) : Option (Fin keccak.partitions.length) :=
  (List.finRange keccak.partitions.length).find? fun c =>
    partitionSponge (cornerPartition keccak c) == sponge

/-- **The corner of a corner's own partition is that corner.** -/
theorem cornerOf_cornerPartition (c : Fin keccak.partitions.length) :
    cornerOf keccak (partitionSponge (cornerPartition keccak c)) = some c := by
  unfold cornerOf
  have found : ((List.finRange keccak.partitions.length).find? fun c' =>
      partitionSponge (cornerPartition keccak c') ==
        partitionSponge (cornerPartition keccak c)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, List.mem_finRange c, by simp⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp found
  rw [hc']
  have holds := List.find?_some hc'
  simp only [beq_iff_eq] at holds
  rw [cornerPartition_eq holds]

/-- **The committed table of partition `sponge`** in a run: its corner's table, padding
included, or no rows when the partition is not occupied. -/
def cornerTableOf (g : CornerRecords keccak entries) (sponge : Bool) : List KeccakPortRecord :=
  match cornerOf keccak sponge with
  | some c => cornerPortTable g c
  | none => []

/-- **The admitted capacity of partition `sponge`**: its corner's capacity, or zero when the
partition is not occupied. -/
def cornerCapacityOf (keccak : KeccakShape) (entries : RecordEntries) (sponge : Bool) : ℕ :=
  match cornerOf keccak sponge with
  | some c => cornerCapacity keccak entries c
  | none => 0

/-- A partition's table fits the partition's admitted capacity. -/
theorem cornerTableOf_fits (g : CornerRecords keccak entries) (sponge : Bool) :
    (cornerTableOf g sponge).length ≤ cornerCapacityOf keccak entries sponge := by
  unfold cornerTableOf cornerCapacityOf
  split
  · exact cornerPortTable_fits g _
  · exact le_rfl

/-! ## The tables and the inventory of a run -/

/-- **The record tables of a run.** A Keccak partition's table is its corner's committed table in
the Keccak link, padding included. A row with no flag may hold any words. An Xbigint class keeps
its table `bigint flavour` and live count `live flavour`.

How to read it. `corner data` is the Keccak records that `data` commits, by corner and rank.

`keccak_port/record.rs::KeccakPortShape::records` -/
def PortedTables.ofCorners (corner : O.Data → CornerRecords keccak entries)
    (bigint : (flavour : Fin 10) → O.Data → List (BigintPortRecord flavour))
    (live : Fin 10 → ℕ) : PortedTables O where
  keccak sponge data := cornerTableOf (corner data) sponge
  bigint := bigint
  live := live

variable (corner : O.Data → CornerRecords keccak entries)
  (bigint : (flavour : Fin 10) → O.Data → List (BigintPortRecord flavour)) (live : Fin 10 → ℕ)

/-- **A partition's table is its corner's committed table.** -/
theorem PortedTables.ofCorners_keccak (c : Fin keccak.partitions.length) (data : O.Data) :
    (PortedTables.ofCorners corner bigint live).keccak
        (partitionSponge (cornerPartition keccak c)) data =
      cornerPortTable (corner data) c := by
  show cornerTableOf (corner data) _ = _
  unfold cornerTableOf
  rw [cornerOf_cornerPartition]

/-- **Every partition's table fits its admitted capacity.** This is the premise `fits` of the
provider laws, with `cornerCapacityOf` as each partition's capacity. -/
theorem PortedTables.ofCorners_fits (data : O.Data) (sponge : Bool) :
    ((PortedTables.ofCorners corner bigint live).keccak sponge data).length ≤
      cornerCapacityOf keccak entries sponge :=
  cornerTableOf_fits (corner data) sponge

/-- **At most one flag per row of every partition's table**, when each corner's table has at
most one flag per row. `keccakCorner_flagsExclusive_of_groupFlags` gives the premise from the
link's `GroupFlags` check, corner by corner. -/
theorem PortedTables.ofCorners_exclusive (data : O.Data)
    (corners : ∀ c, ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record)
    (sponge : Bool) (record : KeccakPortRecord)
    (mem : record ∈ (PortedTables.ofCorners corner bigint live).keccak sponge data) :
    KeccakFlagsExclusive record := by
  change record ∈ cornerTableOf (corner data) sponge at mem
  unfold cornerTableOf at mem
  split at mem
  · exact corners _ record mem
  · simp at mem

/-- **The port inventory of a run.** It keeps the RAM history, the occupied families and the
crossing records of `base`. Every Keccak partition and Xbigint class takes its records from the
run's tables (`PortedTables.ofCorners`).

`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
def PortedTables.runInventory (base : PortInventory O) : PortInventory O :=
  (PortedTables.ofCorners corner bigint live).inventory base

/-- **The inventory of a run commits the run's tables.** This is the premise `committedBy` of
`PortedTables.provider_incrementLaws` and of `PortedTables.cubeSum_providers`. -/
theorem PortedTables.committedBy_runInventory (base : PortInventory O) :
    (PortedTables.ofCorners corner bigint live).CommittedBy
      (PortedTables.runInventory corner bigint live base) :=
  (PortedTables.ofCorners corner bigint live).committedBy_inventory base

end BinaryJoltQed.Piop.Reduce.Ports.Ported
