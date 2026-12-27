import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.RunInventory
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.IdleRows

/-!
# The providers' true increments, with Keccak rows that set no flag

Rust's Keccak selector is the record's flag columns. The increment column reads every row of the
table with no selector, and the summand multiplies it by the selector. So a row with no flag adds
nothing to the increment, whatever its words. This file uses only that fact about the increment.
It makes no claim about the other checks that read such a row; `GroupFlags` is one, and it
forbids two flags.

`PortedTables.provider_incrementLaws` asks every row of a Keccak table to set exactly one flag
(`oneFlag`). A committed table is padded to its admitted capacity, so its padding rows set no
flag, and their words need not be zero. This file proves the statement that the port exit
consumes, the providers' true increments, under what Rust checks:
* every row of a Keccak table sets at most one flag, with any words on a row with no flag;
* the table fits its admitted capacity.

The rows past the admitted capacity are a public suffix of the record cube. They are not
committed, and the Lean column reads them as the dead record, whose words are zero.

## Main statements

* `cubeSum_keccakProvider_of_exclusive`: one Keccak provider sums to its true increment.
* `PortedTables.family_cubeSum`: one Keccak partition or Xbigint class sums to its true
  increment, against the reads of its committed records.
* `PortedTables.cubeSum_providers_of_exclusive`: every provider sums to its true increment. This
  is the premise `trueIncrement` of `PortInventory.incrementsChecked_of_ports`.
* `PortedTables.cubeSum_runProviders`: the same for the inventory of a run, with at most one
  flag per row from each Keccak corner.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (BigintPortRecord KeccakPortRecord PortId)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open Memory.Read.Epoch1 (Endpoint)
open BinaryJoltQed.Piop.Binary (PortInventory RouterPrefix)

variable {O : OracleBundle} {S : Type}

/-- **A Keccak provider's family sums to its true increment, with padding rows.** The cube sum of
the family's increment summand is the provider's increment part at the router's point.

Why each premise is there:
* `named`, `committed`, `registered`: as in `keccakProvider_incrementLaws`. Here `records data` is
  the whole committed table, padding included.
* `fits`: the table's admitted capacity holds every row.
* `exclusive`: every row sets at most one flag, which the link's `GroupFlags` member checks. A
  row with no flag may hold any words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::Selector::Flags`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_reads` -/
theorem cubeSum_keccakProvider_of_exclusive (inventory : PortInventory O) (router : RouterPrefix)
    (k : Fin inventory.providerCount) (sponge : Bool) (capacity : ℕ)
    (records : O.Data → List KeccakPortRecord) (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (keccakLaneBits sponge keccakKeyCalls)
      (keccakRecordBits capacity) 2 (keccakPortCount sponge))
    (data : O.Data) (statement : S)
    (degreeLaws : (keccakDescriptor sponge keccakKeyCalls capacity records router.point endpoints
      geometry).DegreeLaws)
    (named : inventory.providerId k = .keccak sponge)
    (committed : inventory.records (.keccak sponge) data =
      (records data).map fun record => CommittedRecord.ofPort (.keccak sponge record))
    (registered : endpoints statement = router.endpoints (.keccak sponge))
    (fits : (records data).length ≤ capacity)
    (exclusive : ∀ record ∈ records data, KeccakFlagsExclusive record) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ degreeLaws).incrementSummand statement data) =
      (inventory.provider router k data).incrementPart router.point := by
  rw [provider_eq_keccakReads inventory router k data statement sponge (records data) endpoints
    named committed registered]
  exact cubeSum_keccakIncrement_of_idle sponge keccakKeyCalls capacity records router.point
    endpoints geometry statement data fits fun record mem =>
      keccakCalledOrIdle_of_flags (exclusive record mem) (keccakFlagsCalled_keyCalls record)

namespace PortedTables

variable (tables : PortedTables O) (capacity : PortId → ℕ) (router : RouterPrefix)
  (keccakGeometry : (sponge : Bool) → PortedGeometry O S (keccakLaneBits sponge keccakKeyCalls)
    (keccakRecordBits (capacity (.keccak sponge))) 2 (keccakPortCount sponge))
  (bigintGeometry : (flavour : Fin 10) → PortedGeometry O S (bigintLaneBits flavour)
    (bigintRecordBits (capacity (.bigint flavour))) 1 (bigintPortCount flavour))

/-- **A family's increment summand sums to its true increment.** Take a Keccak partition or an
Xbigint class, and the reads of the tables' committed records for it. The cube sum of the
family's increment summand is the increment part of those reads at the router's point.

Why each premise is there:
* `committed`: the reads hold the tables' committed records of the family.
* `fits`, `exclusive`: every Keccak table fits its capacity and sets at most one flag per row.
* `bigintFits`, `bigintTable`: as in `bigintProvider_incrementLaws`, for every Xbigint class. -/
theorem family_cubeSum (data : O.Data) (statement : S) (id : PortId)
    (notCrossing : id.straddle? = none) (records : List CommittedRecord)
    (committed : records = tables.committed id data)
    (degreeLaws : (tables.descriptor capacity router keccakGeometry bigintGeometry id
      notCrossing).DegreeLaws)
    (fits : ∀ sponge, (tables.keccak sponge data).length ≤ capacity (.keccak sponge))
    (exclusive : ∀ sponge, ∀ record ∈ tables.keccak sponge data, KeccakFlagsExclusive record)
    (bigintFits : ∀ flavour, tables.live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, tables.live flavour ≤ (tables.bigint flavour data).length) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ degreeLaws).incrementSummand statement data) =
      (router.familyReads id records).incrementPart router.point := by
  subst committed
  rcases id with _ | _ | sponge | flavour
  · simp [PortId.straddle?] at notCrossing
  · simp [PortId.straddle?] at notCrossing
  · exact cubeSum_keccakIncrement_of_idle sponge keccakKeyCalls (capacity (.keccak sponge))
      (tables.keccak sponge) router.point (fun _ => router.endpoints (.keccak sponge))
      (keccakGeometry sponge) statement data (fits sponge) fun record mem =>
        keccakCalledOrIdle_of_flags (exclusive sponge record mem)
          (keccakFlagsCalled_keyCalls record)
  · exact PortedDescriptor.cubeSum_incrementSummand
      (bigintDescriptor_incrementLaws flavour (capacity (.bigint flavour)) (tables.live flavour)
        (tables.bigint flavour) router.point (fun _ => router.endpoints (.bigint flavour))
        (bigintGeometry flavour) statement data (bigintFits flavour) (bigintTable flavour))

/-- **Every provider's family sums to its true increment, with padding rows.** This is the
premise `trueIncrement` of `PortInventory.incrementsChecked_of_ports` for all providers at once.
It is `cubeSum_providers` with `oneFlag` weakened to `exclusive`: a Keccak table may hold rows
with no flag and any words, as Rust allows.

Why each premise is there:
* `committedBy`: the inventory's records are the tables' committed records.
* `degreeLaws`: builds each provider's family from its descriptor.
* `fits`, `exclusive`, `bigintFits`, `bigintTable`: as in `family_cubeSum`.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
theorem cubeSum_providers_of_exclusive (inventory : PortInventory O)
    (committedBy : tables.CommittedBy inventory) (data : O.Data) (statement : S)
    (degreeLaws : ∀ k : Fin inventory.providerCount, (tables.descriptor capacity router
      keccakGeometry bigintGeometry (inventory.providerId k)
      (providerId_notCrossing inventory k)).DegreeLaws)
    (fits : ∀ sponge, (tables.keccak sponge data).length ≤ capacity (.keccak sponge))
    (exclusive : ∀ sponge, ∀ record ∈ tables.keccak sponge data, KeccakFlagsExclusive record)
    (bigintFits : ∀ flavour, tables.live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, tables.live flavour ≤ (tables.bigint flavour data).length)
    (k : Fin inventory.providerCount) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ (degreeLaws k)).incrementSummand statement
      data) = (inventory.provider router k data).incrementPart router.point :=
  tables.family_cubeSum capacity router keccakGeometry bigintGeometry data statement
    (inventory.providerId k) (providerId_notCrossing inventory k) _
    (committedBy _ (providerId_notCrossing inventory k) data) (degreeLaws k) fits exclusive
    bigintFits bigintTable

end PortedTables

section Run

variable {keccak : KeccakShape} {entries : RecordEntries}
  (corner : O.Data → CornerRecords keccak entries)
  (bigint : (flavour : Fin 10) → O.Data → List (BigintPortRecord flavour)) (live : Fin 10 → ℕ)
  (capacity : PortId → ℕ) (router : RouterPrefix)
  (keccakGeometry : (sponge : Bool) → PortedGeometry O S (keccakLaneBits sponge keccakKeyCalls)
    (keccakRecordBits (capacity (.keccak sponge))) 2 (keccakPortCount sponge))
  (bigintGeometry : (flavour : Fin 10) → PortedGeometry O S (bigintLaneBits flavour)
    (bigintRecordBits (capacity (.bigint flavour))) 1 (bigintPortCount flavour))

/-- **Every provider of a run sums to its true increment.** The inventory is the run's
(`PortedTables.runInventory`), built from the Keccak corners and the Xbigint class tables.

Why each premise is there:
* `degreeLaws`: builds each provider's family from its descriptor.
* `keccakCapacity`: a partition's descriptor capacity is its corner's admitted capacity.
* `corners`: every corner's table sets at most one flag per row, which
  `keccakCorner_flagsExclusive_of_groupFlags` gives from the link's `GroupFlags` check.
* `bigintFits`, `bigintTable`: as in `bigintProvider_incrementLaws`, for every Xbigint class. -/
theorem PortedTables.cubeSum_runProviders (base : PortInventory O) (data : O.Data)
    (statement : S)
    (degreeLaws : ∀ k : Fin (PortedTables.runInventory corner bigint live base).providerCount,
      ((PortedTables.ofCorners corner bigint live).descriptor capacity router keccakGeometry
        bigintGeometry ((PortedTables.runInventory corner bigint live base).providerId k)
        (providerId_notCrossing _ k)).DegreeLaws)
    (keccakCapacity : ∀ sponge, capacity (.keccak sponge) = cornerCapacityOf keccak entries sponge)
    (corners : ∀ c, ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record)
    (bigintFits : ∀ flavour, live flavour ≤ capacity (.bigint flavour))
    (bigintTable : ∀ flavour, live flavour ≤ (bigint flavour data).length)
    (k : Fin (PortedTables.runInventory corner bigint live base).providerCount) :
    Hosted.cubeSum ((PortedFamily.ofDescriptor _ (degreeLaws k)).incrementSummand statement
      data) = ((PortedTables.runInventory corner bigint live base).provider router k
        data).incrementPart router.point :=
  (PortedTables.ofCorners corner bigint live).cubeSum_providers_of_exclusive capacity router
    keccakGeometry bigintGeometry _ (PortedTables.committedBy_runInventory corner bigint live base)
    data statement degreeLaws
    (fun sponge => (keccakCapacity sponge).symm ▸
      PortedTables.ofCorners_fits corner bigint live data sponge)
    (PortedTables.ofCorners_exclusive corner bigint live data corners) bigintFits bigintTable k

end Run

end BinaryJoltQed.Piop.Reduce.Ports.Ported
