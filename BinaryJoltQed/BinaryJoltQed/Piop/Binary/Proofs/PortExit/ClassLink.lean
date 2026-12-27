import BinaryJoltQed.Piop.Composition.Full.Defs.CommittedRecords
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Bigint
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Address
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.ReadPlan

/-!
# The Xbigint inputs of the port exit that the router's class link fixes

The two-family port exit asks three things of the Xbigint class that the read plans do not
derive. The read plan's class-link flag is set (`bigintLinked`). The class's link members use
some register count (`bigintRegisters`). The placement gives the class its cells
(`bigintCells`). This file derives each from what Rust fixes.

* The register count is the class's port count. Rust's class link takes one register per port,
  so the count fits the ports and `LinkedBigint.onRouter_followsLink` applies with `le_rfl`.
* The class-link flag is set when the batch's links hold a class link. Rust passes
  `!links.classes.is_empty()` to every read plan. Lean's read plan is an input, so the agreement
  of its flag with the batch stays one named statement, `ReadPlanFollowsBatch`.
* The class has cells when its capacity is positive and the placement is admitted. The
  admission lists every class's rectangles in class order.

## Main definitions

* `bigintClassLink`: the router's link of an Xbigint class.
* `ReadPlanFollowsBatch`: the read plan's class-link flag is the batch's.

## Main statements

* `batchLinksClasses_of_mem`, `linked_of_classLink`: a class link sets the flag.
* `classCells_isSome`: an admitted placement gives a class with capacity its cells.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Reduce.Ports.Ported (RouterLink batchLinksClasses FamilyReadPlan bigintPortCount)
open Spec.Full.Epoch1 (Shape)
open Composition.Full (classCells)
open _root_.BinaryJoltQed.Full.Epoch1 (Mirrors PlacementAdmitted classRectCount
  classSegmentsOf bigintClassCells)

/-- **The router's link of Xbigint class `flavour`**: a class link over all the class's ports.

Why all ports: Rust takes the base register of every port of the class's call. A class whose
port lacks one gets no links at all.

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::ClassLink::new` -/
def bigintClassLink (flavour : Fin 10) : RouterLink :=
  .classLink (bigintPortCount flavour)

/-- **A batch with a class link links classes.** If some family's link is a class link, the
batch's class-link flag is set. -/
theorem batchLinksClasses_of_mem {links : List (Option RouterLink)} {registers : ℕ}
    (mem : some (RouterLink.classLink registers) ∈ links) : batchLinksClasses links = true :=
  List.any_eq_true.mpr ⟨_, mem, rfl⟩

/-- **The read plan's class-link flag is the batch's.** Rust builds every family's read plan
with the flag `!links.classes.is_empty()`. Lean takes the read plan as an input, so this
statement records the agreement.

`batch/geometry.rs::PortContribution::project`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new` -/
def ReadPlanFollowsBatch {ports : ℕ} (reads : FamilyReadPlan ports)
    (links : List (Option RouterLink)) : Prop :=
  reads.linked = batchLinksClasses links

/-- **A class link in the batch sets the read plan's class-link flag.** This gives the premise
`bigintLinked` of the port exit.

Why each premise is there:
* `follows`: the read plan takes the batch's flag, as in Rust.
* `mem`: the batch holds a class link, for example the class's own `bigintClassLink`. -/
theorem linked_of_classLink {ports : ℕ} {reads : FamilyReadPlan ports}
    {links : List (Option RouterLink)} (follows : ReadPlanFollowsBatch reads links)
    {registers : ℕ} (mem : some (RouterLink.classLink registers) ∈ links) :
    reads.linked = true :=
  follows.trans (batchLinksClasses_of_mem mem)

/-- The classes before `flavour` and `flavour` itself take at most all the values of `c`. -/
theorem sum_filter_lt_add_le {n : ℕ} (c : Fin n → ℕ) (flavour : Fin n) :
    (((List.finRange n).filter (· < flavour)).map c).sum + c flavour ≤
      ((List.finRange n).map c).sum := by
  classical
  have nd := List.nodup_finRange n
  rw [← List.sum_toFinset _ (nd.filter _), ← List.sum_toFinset _ nd, List.toFinset_filter,
    List.toFinset_finRange, add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **The admitted placement holds every class's rectangles**: its class rectangles number
the sum of the classes' rectangle counts. -/
theorem classRects_length {mirrors : Mirrors} {logT logKRam logKBytecode : ℕ}
    {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    (admitted : PlacementAdmitted mirrors logT logKRam logKBytecode entries placement) :
    placement.classRects.length = ((List.finRange 10).map
      (classRectCount placement mirrors logT logKRam logKBytecode entries)).sum := by
  have h := congrArg List.length admitted.classRects
  rw [List.length_map] at h
  rw [h, classSegmentsOf, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun flavour _ => ?_
  by_cases h0 : entries.capacityOf (.bigint flavour) = 0 <;> simp [classRectCount, h0]

/-- **An admitted placement gives an Xbigint class with capacity its cells.** This gives the
premise `bigintCells` of the port exit.

Why each premise is there:
* `admitted`: the placement's class rectangles are the classes' segments, in class order.
* `capacity`: a class without capacity has no cells.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
theorem classCells_isSome {shape : Shape} {mirrors : Mirrors} {flavour : Fin 10}
    (admitted : PlacementAdmitted mirrors shape.logT shape.logKRam.toNat shape.logKBytecode
      shape.records shape.placement)
    (capacity : shape.records.capacityOf (.bigint flavour) ≠ 0) :
    (classCells shape mirrors flavour).isSome = true := by
  have total := classRects_length admitted
  have hle := sum_filter_lt_add_le (classRectCount shape.placement mirrors shape.logT
    shape.logKRam.toNat shape.logKBytecode shape.records) flavour
  have hlen : ((shape.placement.classRects.drop (((List.finRange 10).filter (· < flavour)).map
      (classRectCount shape.placement mirrors shape.logT shape.logKRam.toNat shape.logKBytecode
        shape.records)).sum).take (classRectCount shape.placement mirrors shape.logT
          shape.logKRam.toNat shape.logKBytecode shape.records flavour)).length =
      classRectCount shape.placement mirrors shape.logT shape.logKRam.toNat shape.logKBytecode
        shape.records flavour := by
    rw [List.length_take, List.length_drop, total]
    omega
  simp only [classCells, bigintClassCells]
  simp [capacity, hlen]

end BinaryJoltQed.Piop.Binary
