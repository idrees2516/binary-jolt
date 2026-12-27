import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Blocks

/-!
# The batch obligations for shapes with crossing capacity

A shape with no M reservation may reserve physical ranks for loads that cross a word boundary,
for stores that cross one, or for both. This module names the cases of that reservation. The
proof module states the six blocks of `Obligations` in each case.

The header records fix the reservation and the counts in use. Every instance of a shape therefore
falls in the same case. A shape with crossing capacity falls in exactly one of four cases.

* Idle tables. Some family reserves ranks, and neither family has a record in use.
* Loads only. The load table has a record in use, and no store rank is reserved.
* Stores only. The store table has a record in use, and no load rank is reserved.
* Both tables reserved, and at least one has a record in use. The other may be idle.

The memory proof differs between these cases. With a store reservation or only idle tables, the
memory read of `ProjectedRead.checked_reservations` gives the uncorrected read claims. With loads
in use and no store rank, the read gives only the corrected claim. The step to the uncorrected
claim then needs the separation fact `ProjectedRead.ZeroOverlap`. `Proofs/Overlap.lean` derives
it from the one-hot, lane-row and key-link identities.

## Main definitions

* `HasCrossingCapacity`: some crossing family reserves a physical rank.
* `IdleCrossings`, `LiveLoadsOnly`, `LiveStoresOnly`, `LiveBothTables`: the four cases.

`Proofs/Blocks.lean` states the blocks in each case and assembles them with the blocks at zero
capacity. It then proves `ExtractionRate.LocalIdentities` and knowledge soundness for every
shape with no M reservation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Spec.Epoch1 (Instance Shape)

variable {s : Shape}

/-- **The instance reserves crossing capacity.** Some crossing family has a nonzero count of
physical ranks.

`i.frame.ranks family` is the family's reservation in the header records. The shape fixes those
records. The negation at one instance is therefore `NativeObligations.NoCrossingCapacity s`.
A family with a nonzero reservation is an occupied family of `portGeometry i.frame`.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
def HasCrossingCapacity (i : Instance s) : Prop :=
  ∃ family : Straddle.Family, i.frame.ranks family ≠ 0

/-- **Every reserved crossing table is idle.** Some family reserves ranks, but neither family
has a record in use.

`(i.frame.census family).live` is the count of records in use. It never exceeds the
reservation. An idle table has rows on its physical ranks but no record in its census. A store
table's committed increment must still vanish on those ranks.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles` -/
def IdleCrossings (i : Instance s) : Prop :=
  HasCrossingCapacity i ∧ ∀ family : Straddle.Family, (i.frame.census family).live = 0

/-- **Loads in use and no store table.** The load table has a record in use, and the store family
reserves no rank.

The memory read then has no port writer. Its check gives only the corrected read claim, as
`ProjectedRead.checked_reservations` states.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
def LiveLoadsOnly (i : Instance s) : Prop :=
  i.frame.ranks .store = 0 ∧ 0 < (i.frame.census .load).live

/-- **Stores in use and no load table.** The store table has a record in use, and the load family
reserves no rank.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
def LiveStoresOnly (i : Instance s) : Prop :=
  i.frame.ranks .load = 0 ∧ 0 < (i.frame.census .store).live

/-- **Both tables, at least one in use.** Both families reserve ranks. Some family has a record in
use.

One of the two tables may be idle. The slot exchange then closes the load gather before the
store gather.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
def LiveBothTables (i : Instance s) : Prop :=
  i.frame.ranks .load ≠ 0 ∧ i.frame.ranks .store ≠ 0 ∧
    ∃ family : Straddle.Family, 0 < (i.frame.census family).live

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
