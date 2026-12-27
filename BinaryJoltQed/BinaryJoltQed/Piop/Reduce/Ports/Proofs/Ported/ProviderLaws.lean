import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.FromDescriptor
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Bigint
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak

/-!
# The descriptor laws of the port exit's providers

The port exit checks each provider's increment claim when the provider's ported family sums to
the provider's true increment. `PortInventory.trueIncrement_of_descriptors` gives that sum from
the descriptor's increment laws, taken against the provider's reads in the inventory. This file
proves those laws for the two ported families, a Keccak partition and an Xbigint class.

The laws were proved against the reads built from the descriptor's own records
(`keccakDescriptor_incrementLaws`, `bigintDescriptor_incrementLaws`). What remains is to identify
those reads with the provider's reads. Two facts do it:
* the data: the inventory's committed records of the family are the descriptor's live records;
* the registration: the descriptor's endpoints are those that the router gives the family, at
  the router's word-bit point.

## Main statements

* `keccakProvider_incrementLaws`, `bigintProvider_incrementLaws`: the increment laws against the
  provider's reads.
* `cubeSum_keccakProvider`, `cubeSum_bigintProvider`: the family's increment summand sums to the
  provider's true increment. These discharge the premise of `trueIncrement_of_descriptors` for
  a Keccak or an Xbigint provider.
* `PortedTables.provider_incrementLaws`, `PortedTables.cubeSum_providers`: the same for every
  provider slot at once, when the inventory commits the families' record tables
  (`PortedTables.CommittedBy`). The family, the data and the registration then follow: a
  provider is a partition or a class, the inventory's records are the tables', and the
  descriptor's endpoints are the router's by construction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (BigintPortRecord KeccakPortRecord PortId PortRecord)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open Memory.Read.Epoch1 (Endpoint FamilyReads)
open BinaryJoltQed.Piop.Binary (PortInventory RouterPrefix)

variable {O : OracleBundle} {S : Type}

/-- **The increment laws move along equal reads.** Laws against `reads'` hold against equal
reads `reads`, with the same flavour of each record. -/
theorem PortedDescriptor.IncrementLaws.of_reads_eq {descriptor : PortedDescriptor O S}
    {statement : S} {data : O.Data} {p : Fin 6 → F128} {reads reads' : FamilyReads}
    (same : reads = reads') {flavourOf' : Fin reads'.records.length → Fin descriptor.flavours}
    (laws : descriptor.IncrementLaws statement data reads' p flavourOf')
    (flavourOf : Fin reads.records.length → Fin descriptor.flavours)
    (agree : ∀ r, flavourOf r = flavourOf' ⟨r, same ▸ r.2⟩) :
    descriptor.IncrementLaws statement data reads p flavourOf := by
  subst same
  have : flavourOf = flavourOf' := funext agree
  subst this
  exact laws

/-- The flavour of row `r` of a Keccak provider: the flag index of row `r` of the table. -/
def keccakProviderFlavour (records : List KeccakPortRecord) (reads : FamilyReads)
    (r : Fin reads.records.length) : Fin 2 :=
  keccakFlagOf (keccakRow records r)

/-- **A Keccak provider's reads are the reads of its records.** The provider at slot `k` is the
partition `sponge`. The inventory commits the partition's active records `records`, and the
descriptor's endpoints are those that the router gives the partition. -/
theorem provider_eq_keccakReads (inventory : PortInventory O) (router : RouterPrefix)
    (k : Fin inventory.providerCount) (data : O.Data) (statement : S) (sponge : Bool)
    (records : List KeccakPortRecord) (endpoints : S → List Endpoint)
    (named : inventory.providerId k = .keccak sponge)
    (committed : inventory.records (.keccak sponge) data =
      records.map fun record => CommittedRecord.ofPort (.keccak sponge record))
    (registered : endpoints statement = router.endpoints (.keccak sponge)) :
    inventory.provider router k data = keccakReads sponge records (endpoints statement) := by
  rw [Binary.PortInventory.provider, named, committed, registered]
  rfl

/-- **An Xbigint provider's reads are the reads of its live records.** The provider at slot `k`
is the class `flavour`. The inventory commits the first `live` rows of the class's table, and
the descriptor's endpoints are those that the router gives the class. -/
theorem provider_eq_bigintReads (inventory : PortInventory O) (router : RouterPrefix)
    (k : Fin inventory.providerCount) (data : O.Data) (statement : S) (flavour : Fin 10)
    (live : ℕ) (table : List (BigintPortRecord flavour)) (endpoints : S → List Endpoint)
    (named : inventory.providerId k = .bigint flavour)
    (committed : inventory.records (.bigint flavour) data =
      (table.take live).map fun record => CommittedRecord.ofPort (.bigint flavour record))
    (registered : endpoints statement = router.endpoints (.bigint flavour)) :
    inventory.provider router k data =
      bigintReads flavour (table.take live) (endpoints statement) := by
  rw [Binary.PortInventory.provider, named, committed, registered]
  rfl

section Keccak

variable (inventory : PortInventory O) (router : RouterPrefix) (k : Fin inventory.providerCount)
  (sponge : Bool) (capacity : ℕ) (records : O.Data → List KeccakPortRecord)
  (endpoints : S → List Endpoint)
  (geometry : PortedGeometry O S (keccakLaneBits sponge keccakKeyCalls)
    (keccakRecordBits capacity) 2 (keccakPortCount sponge))

/-- **A Keccak provider meets the increment laws** of its descriptor under the key's plan.

How to read it. The descriptor is that of partition `sponge` under `keccakKeyCalls`, the plan of
a key, at the router's word-bit point. The laws are taken against the provider's reads.

Why each premise is there:
* `named`, `committed`, `registered`: the provider is the partition, the inventory commits the
  descriptor's active records, and the descriptor's endpoints are the router's.
* `fits`: the table's admitted capacity holds every active record.
* `oneFlag`: every active record sets exactly one flag. Rust's record admission checks it. The
  key's plan activates both flavours, so no other condition on the flavour is needed.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
theorem keccakProvider_incrementLaws (data : O.Data) (statement : S)
    (named : inventory.providerId k = .keccak sponge)
    (committed : inventory.records (.keccak sponge) data =
      (records data).map fun record => CommittedRecord.ofPort (.keccak sponge record))
    (registered : endpoints statement = router.endpoints (.keccak sponge))
    (fits : (records data).length ≤ capacity)
    (oneFlag : ∀ record ∈ records data,
      record.flags = #v[true, false] ∨ record.flags = #v[false, true]) :
    (keccakDescriptor sponge keccakKeyCalls capacity records router.point endpoints
      geometry).IncrementLaws statement data (inventory.provider router k data) router.point
      (keccakProviderFlavour (records data) _) :=
  PortedDescriptor.IncrementLaws.of_reads_eq
    (provider_eq_keccakReads inventory router k data statement sponge (records data) endpoints
      named committed registered)
    (keccakDescriptor_incrementLaws sponge keccakKeyCalls capacity records router.point endpoints
      geometry statement data fits fun record mem => by
        rcases oneFlag record mem with h | h
        exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl⟩])
    _ fun _ => rfl

/-- **A Keccak provider's family sums to its true increment.** The cube sum of the family's
increment summand is the provider's increment part at the router's point. This is the premise
`trueIncrement` of `incrementsChecked_of_ports` for a Keccak provider. The premises are those of
`keccakProvider_incrementLaws`, and `degreeLaws` builds the family. -/
theorem cubeSum_keccakProvider (data : O.Data) (statement : S)
    (degreeLaws : (keccakDescriptor sponge keccakKeyCalls capacity records router.point endpoints
      geometry).DegreeLaws)
    (named : inventory.providerId k = .keccak sponge)
    (committed : inventory.records (.keccak sponge) data =
      (records data).map fun record => CommittedRecord.ofPort (.keccak sponge record))
    (registered : endpoints statement = router.endpoints (.keccak sponge))
    (fits : (records data).length ≤ capacity)
    (oneFlag : ∀ record ∈ records data,
      record.flags = #v[true, false] ∨ record.flags = #v[false, true]) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ degreeLaws).incrementSummand statement data) =
      (inventory.provider router k data).incrementPart router.point :=
  PortedDescriptor.cubeSum_incrementSummand
    (keccakProvider_incrementLaws inventory router k sponge capacity records endpoints geometry
      data statement named committed registered fits oneFlag)

end Keccak

section Bigint

variable (inventory : PortInventory O) (router : RouterPrefix) (k : Fin inventory.providerCount)
  (flavour : Fin 10) (capacity live : ℕ) (records : O.Data → List (BigintPortRecord flavour))
  (endpoints : S → List Endpoint)
  (geometry : PortedGeometry O S (bigintLaneBits flavour) (bigintRecordBits capacity) 1
    (bigintPortCount flavour))

/-- **An Xbigint provider meets the increment laws** of its descriptor, at the router's word-bit
point, against the provider's reads.

Why each premise is there:
* `named`, `committed`, `registered`: the provider is the class, the inventory commits the first
  `live` rows of the class's table, and the descriptor's endpoints are the router's.
* `fits`, `table`: the capacity holds the live records, and the table has a row for each.

`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::port_family`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
theorem bigintProvider_incrementLaws (data : O.Data) (statement : S)
    (named : inventory.providerId k = .bigint flavour)
    (committed : inventory.records (.bigint flavour) data =
      ((records data).take live).map fun record => CommittedRecord.ofPort (.bigint flavour record))
    (registered : endpoints statement = router.endpoints (.bigint flavour))
    (fits : live ≤ capacity) (table : live ≤ (records data).length) :
    (bigintDescriptor flavour capacity live records router.point endpoints geometry).IncrementLaws
      statement data (inventory.provider router k data) router.point (fun _ => (0 : Fin 1)) :=
  PortedDescriptor.IncrementLaws.of_reads_eq
    (provider_eq_bigintReads inventory router k data statement flavour live (records data)
      endpoints named committed registered)
    (bigintDescriptor_incrementLaws flavour capacity live records router.point endpoints geometry
      statement data fits table)
    _ fun _ => rfl

/-- **An Xbigint provider's family sums to its true increment.** The cube sum of the family's
increment summand is the provider's increment part at the router's point. This is the premise
`trueIncrement` of `incrementsChecked_of_ports` for an Xbigint provider. The premises are those
of `bigintProvider_incrementLaws`, and `degreeLaws` builds the family. -/
theorem cubeSum_bigintProvider (data : O.Data) (statement : S)
    (degreeLaws : (bigintDescriptor flavour capacity live records router.point endpoints
      geometry).DegreeLaws)
    (named : inventory.providerId k = .bigint flavour)
    (committed : inventory.records (.bigint flavour) data =
      ((records data).take live).map fun record => CommittedRecord.ofPort (.bigint flavour record))
    (registered : endpoints statement = router.endpoints (.bigint flavour))
    (fits : live ≤ capacity) (table : live ≤ (records data).length) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ degreeLaws).incrementSummand statement data) =
      (inventory.provider router k data).incrementPart router.point :=
  PortedDescriptor.cubeSum_incrementSummand
    (bigintProvider_incrementLaws inventory router k flavour capacity live records endpoints
      geometry data statement named committed registered fits table)

end Bigint

/-! ## Every provider at once -/

/-- **A provider is not a crossing family**: a crossing family has no output port, so it sends no
increment claim. -/
theorem providerId_notCrossing (inventory : PortInventory O) (k : Fin inventory.providerCount) :
    (inventory.providerId k).straddle? = none :=
  ((inventory.mem_providerIds _).mp (List.getElem_mem k.isLt)).2

/-- **The record tables of a run's ported families.** `keccak sponge` holds the committed table
of a Keccak partition. `bigint flavour` holds the table of an Xbigint class, whose first
`live flavour` rows are live.

The laws in this file ask every Keccak row to set one flag (`oneFlag`). A padded table has rows
with no flag, and Rust lets those hold any words. `cubeSum_providers_of_exclusive` drops
`oneFlag` for that case. -/
structure PortedTables (O : OracleBundle) where
  /-- The active records of each Keccak partition. -/
  keccak : Bool → O.Data → List KeccakPortRecord
  /-- The table of each Xbigint class. -/
  bigint : (flavour : Fin 10) → O.Data → List (BigintPortRecord flavour)
  /-- The live count of each Xbigint class. -/
  live : Fin 10 → ℕ

namespace PortedTables

variable (tables : PortedTables O)

/-- **The committed records of a ported family**: a partition's active records, or a class's
live rows, each read as a committed record. A crossing family has none here: its records do not
come from these tables. -/
def committed : PortId → O.Data → List CommittedRecord
  | .keccak sponge, data =>
    (tables.keccak sponge data).map fun record => CommittedRecord.ofPort (.keccak sponge record)
  | .bigint flavour, data =>
    ((tables.bigint flavour data).take (tables.live flavour)).map fun record =>
      CommittedRecord.ofPort (.bigint flavour record)
  | .straddleLoad, _ => []
  | .straddleStore, _ => []

/-- **An inventory commits the tables**: every Keccak partition and Xbigint class of the
inventory holds the tables' committed records. Crossing families are not constrained. -/
def CommittedBy (inventory : PortInventory O) : Prop :=
  ∀ id, id.straddle? = none → ∀ data, inventory.records id data = tables.committed id data

/-- **The inventory built from the tables.** It keeps the RAM history, the occupied families and
the crossing records of `base`, and takes every other family's records from the tables. -/
def inventory (base : PortInventory O) : PortInventory O :=
  { base with
    records := fun id => match id with
      | .straddleLoad => base.records .straddleLoad
      | .straddleStore => base.records .straddleStore
      | other => tables.committed other }

/-- The inventory built from the tables commits them. -/
theorem committedBy_inventory (base : PortInventory O) :
    tables.CommittedBy (tables.inventory base) := by
  rintro (_ | _ | sponge | flavour) notCrossing data
  · simp [PortId.straddle?] at notCrossing
  · simp [PortId.straddle?] at notCrossing
  · rfl
  · rfl

variable (capacity : PortId → ℕ) (router : RouterPrefix)
  (keccakGeometry : (sponge : Bool) → PortedGeometry O S (keccakLaneBits sponge keccakKeyCalls)
    (keccakRecordBits (capacity (.keccak sponge))) 2 (keccakPortCount sponge))
  (bigintGeometry : (flavour : Fin 10) → PortedGeometry O S (bigintLaneBits flavour)
    (bigintRecordBits (capacity (.bigint flavour))) 1 (bigintPortCount flavour))

/-- **The descriptor of a provider family.** A Keccak partition takes the key's plan
`keccakKeyCalls`; an Xbigint class takes its live count. Both read the router's word-bit point,
and their endpoints are the router's endpoints for the family.

Why `notCrossing` is there: a crossing family has no output port, so it is never a provider
(`PortInventory.mem_providerIds`) and has no descriptor here. -/
def descriptor : (id : PortId) → id.straddle? = none → PortedDescriptor O S
  | .keccak sponge, _ => keccakDescriptor sponge keccakKeyCalls (capacity (.keccak sponge))
      (tables.keccak sponge) router.point (fun _ => router.endpoints (.keccak sponge))
      (keccakGeometry sponge)
  | .bigint flavour, _ => bigintDescriptor flavour (capacity (.bigint flavour))
      (tables.live flavour) (tables.bigint flavour) router.point
      (fun _ => router.endpoints (.bigint flavour)) (bigintGeometry flavour)
  | .straddleLoad, notCrossing => absurd notCrossing (by simp [PortId.straddle?])
  | .straddleStore, notCrossing => absurd notCrossing (by simp [PortId.straddle?])

/-- **The flavour of each row of a provider's reads.** A Keccak row takes the flag index of its
record; an Xbigint class has one flavour. -/
def flavourOf (data : O.Data) (reads : FamilyReads) :
    (id : PortId) → (notCrossing : id.straddle? = none) → Fin reads.records.length →
      Fin (tables.descriptor capacity router keccakGeometry bigintGeometry id notCrossing).flavours
  | .keccak sponge, _ => keccakProviderFlavour (tables.keccak sponge data) reads
  | .bigint _, _ => fun _ => (0 : Fin 1)
  | .straddleLoad, notCrossing => absurd notCrossing (by simp [PortId.straddle?])
  | .straddleStore, notCrossing => absurd notCrossing (by simp [PortId.straddle?])

/-- **A family's increment laws from the tables.** Take a Keccak partition or an Xbigint class,
and the reads of the records an inventory commits for it. When those records are the tables'
records, the family's descriptor meets its increment laws against these reads.

Why each premise is there:
* `notCrossing`: a crossing family has no increment laws; a provider is never one.
* `committed`: the reads hold the tables' committed records of the family.
* `fits`, `oneFlag`: as in `keccakProvider_incrementLaws`, for every Keccak partition.
* `bigintFits`, `bigintTable`: as in `bigintProvider_incrementLaws`, for every Xbigint class. -/
theorem family_incrementLaws (data : O.Data) (statement : S) (id : PortId)
    (notCrossing : id.straddle? = none) (records : List CommittedRecord)
    (committed : records = tables.committed id data)
    (fits : ∀ sponge, (tables.keccak sponge data).length ≤ capacity (.keccak sponge))
    (oneFlag : ∀ sponge, ∀ record ∈ tables.keccak sponge data,
      record.flags = #v[true, false] ∨ record.flags = #v[false, true])
    (bigintFits : ∀ flavour, tables.live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, tables.live flavour ≤ (tables.bigint flavour data).length) :
    (tables.descriptor capacity router keccakGeometry bigintGeometry id notCrossing).IncrementLaws
      statement data (router.familyReads id records) router.point
      (tables.flavourOf capacity router keccakGeometry bigintGeometry data
        (router.familyReads id records) id notCrossing) := by
  subst committed
  rcases id with _ | _ | sponge | flavour
  · simp [PortId.straddle?] at notCrossing
  · simp [PortId.straddle?] at notCrossing
  · exact PortedDescriptor.IncrementLaws.of_reads_eq rfl
      (keccakDescriptor_incrementLaws sponge keccakKeyCalls (capacity (.keccak sponge))
        (tables.keccak sponge) router.point (fun _ => router.endpoints (.keccak sponge))
        (keccakGeometry sponge) statement data (fits sponge) fun record mem => by
          rcases oneFlag sponge record mem with h | h
          exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl⟩])
      _ fun _ => rfl
  · exact bigintDescriptor_incrementLaws flavour (capacity (.bigint flavour))
      (tables.live flavour) (tables.bigint flavour) router.point
      (fun _ => router.endpoints (.bigint flavour)) (bigintGeometry flavour) statement data
      (bigintFits flavour) (bigintTable flavour)

/-- **Every provider meets its increment laws.** Let an inventory commit the tables. Then the
provider at every slot `k` meets the increment laws of its family's descriptor, against the
provider's reads at the router's point. This is the premise `laws` of
`PortInventory.trueIncrement_of_descriptors`, with `descriptor k` the descriptor of the family
at slot `k`.

How the three facts about one provider come out:
* the family: a provider is a Keccak partition or an Xbigint class (`mem_providerIds`);
* the data: `committedBy` gives the provider's records as the tables' records;
* the registration: the descriptor's endpoints are the router's by construction.

The other premises are those of `family_incrementLaws`.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
theorem provider_incrementLaws (inventory : PortInventory O)
    (committedBy : tables.CommittedBy inventory) (data : O.Data) (statement : S)
    (fits : ∀ sponge, (tables.keccak sponge data).length ≤ capacity (.keccak sponge))
    (oneFlag : ∀ sponge, ∀ record ∈ tables.keccak sponge data,
      record.flags = #v[true, false] ∨ record.flags = #v[false, true])
    (bigintFits : ∀ flavour, tables.live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, tables.live flavour ≤ (tables.bigint flavour data).length)
    (k : Fin inventory.providerCount) :
    (tables.descriptor capacity router keccakGeometry bigintGeometry (inventory.providerId k)
        (providerId_notCrossing inventory k)).IncrementLaws statement data
      (inventory.provider router k data) router.point
      (tables.flavourOf capacity router keccakGeometry bigintGeometry data
        (inventory.provider router k data) (inventory.providerId k)
        (providerId_notCrossing inventory k)) :=
  tables.family_incrementLaws capacity router keccakGeometry bigintGeometry data statement
    (inventory.providerId k) (providerId_notCrossing inventory k) _
    (committedBy _ (providerId_notCrossing inventory k) data) fits oneFlag bigintFits bigintTable

/-- **Every provider's family sums to its true increment.** This is the premise `trueIncrement`
of `PortInventory.incrementsChecked_of_ports` for all providers at once. The premises are those
of `provider_incrementLaws`, and `degreeLaws` builds each provider's family. -/
theorem cubeSum_providers (inventory : PortInventory O)
    (committedBy : tables.CommittedBy inventory) (data : O.Data) (statement : S)
    (degreeLaws : ∀ k : Fin inventory.providerCount, (tables.descriptor capacity router
      keccakGeometry bigintGeometry (inventory.providerId k)
      (providerId_notCrossing inventory k)).DegreeLaws)
    (fits : ∀ sponge, (tables.keccak sponge data).length ≤ capacity (.keccak sponge))
    (oneFlag : ∀ sponge, ∀ record ∈ tables.keccak sponge data,
      record.flags = #v[true, false] ∨ record.flags = #v[false, true])
    (bigintFits : ∀ flavour, tables.live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, tables.live flavour ≤ (tables.bigint flavour data).length)
    (k : Fin inventory.providerCount) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ (degreeLaws k)).incrementSummand statement
      data) = (inventory.provider router k data).incrementPart router.point :=
  PortedDescriptor.cubeSum_incrementSummand
    (tables.provider_incrementLaws capacity router keccakGeometry bigintGeometry inventory
      committedBy data statement fits oneFlag bigintFits bigintTable k)

end PortedTables

end BinaryJoltQed.Piop.Reduce.Ports.Ported
