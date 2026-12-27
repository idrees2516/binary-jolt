import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Blocks

/-!
# Knowledge soundness for every shape with no M reservation

This module states the six batch blocks for shapes with crossing capacity and no M reservation.
It combines them with the blocks at zero capacity from `NativeObligations`. The result is
knowledge soundness of the verifier for every shape with no M reservation.

The header records fix the crossing reservation and the counts in use. Each instance therefore
falls in one case of `Crossing/Blocks.lean`, or has zero capacity. The outer, reduction,
bytecode and integer blocks have one statement for all shapes with capacity. The slot and cycle
block and the memory block have one statement per case, because their proofs differ.

* Idle tables: the key links hold with no record, and coverage asks for no crossing access.
  A reserved store must still commit a zero increment on its ranks.
* Loads only: the memory read has no port writer. `truth_of_keys` recovers its uncorrected
  claims from the identities that the memory block assumes.
* Stores only and both tables: the memory read has a port writer and gives the uncorrected
  claims directly.

## Main results

* `crossing_cases`: an instance with crossing capacity falls in one of the four cases.
* `noCrossingCapacity_of_not`: an instance with no capacity makes the shape have none.
* `exchangeContinuation`, `reductionBlock_of_capacity`, `bytecodeBlock_of_capacity`,
  `nativeIntegerBlock_of_capacity`: the blocks common to all cases with capacity.
* `slotCycleBlock_of_idle`, `slotCycleBlock_of_liveLoads`, `slotCycleBlock_of_liveStores`,
  `slotCycleBlock_of_liveBoth`: the slot and cycle block in each case.
* `memoryBlock_of_idle`, `memoryBlock_of_liveLoads`, `memoryBlock_of_liveStores`,
  `memoryBlock_of_liveBoth`: the memory block in each case.
* `outerBlock`, `reductionBlock`, `bytecodeBlock`, `slotCycleBlock`, `memoryBlock`,
  `integerBlock`: the six blocks for every shape with no M reservation.
* `localIdentities` and `knowledge_sound`: the assembly, with no capacity premise.

The block statements with capacity are open. The assemblies are proved from them, from the
zero-capacity blocks and from `Obligations.lanesHold_of_residual`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction
open Spec.Epoch1 (Instance Shape HaltingSailRun)
open Commitment (Bundle)
open CrossingRegistration.AdmittedShape (Auxiliary)
open CompressedBudget (sheetRate)
open UnreservedVerifier (Route)
open Obligations
open NativeObligations (NoCrossingCapacity NativeIntegerBlock integerClauseHolds_of_unreserved)

open private idle_slots load_slots store_slots from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots
open private checked_input checked_batches checked_advice from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Exchange

variable {s : Shape}

/-! ### The cases of the crossing reservation -/

/-- **The shape fixes the reservation.** Two instances of one shape reserve the same count of
physical ranks for each crossing family.

The reservation is the family's capacity in the header records. The header of an instance
differs from the shape's only in the final PC, which the capacity does not read. -/
theorem ranks_eq (i j : Instance s) (family : Straddle.Family) :
    i.frame.ranks family = j.frame.ranks family :=
  rfl

/-- **One instance with no capacity gives a shape with no capacity.** If an instance reserves no
crossing rank, then no instance of the shape does. The reservation is the same at every
instance by `ranks_eq`. -/
theorem noCrossingCapacity_of_not {i : Instance s} (none : ¬HasCrossingCapacity i) :
    NoCrossingCapacity s := by
  have zero : ∀ family, i.frame.ranks family = 0 := fun family =>
    Classical.byContradiction fun reserved => none ⟨family, reserved⟩
  intro j
  exact ⟨(ranks_eq j i .load).trans (zero .load), (ranks_eq j i .store).trans (zero .store)⟩

/-- **The four cases cover all crossing capacity.** An instance with capacity falls in one case.
It has idle tables, loads only, stores only, or both tables with a record in use.

A family's count in use never exceeds its reservation. A record in use therefore lies in a reserved
family. The split is on which families reserve ranks. -/
theorem crossing_cases {i : Instance s} (capacity : HasCrossingCapacity i) :
    IdleCrossings i ∨ LiveLoadsOnly i ∨ LiveStoresOnly i ∨ LiveBothTables i := by
  have bound := i.frame.census_live_le_ranks
  by_cases idle : ∀ family : Straddle.Family, (i.frame.census family).live = 0
  · exact Or.inl ⟨capacity, idle⟩
  obtain ⟨family, live⟩ := not_forall.mp idle
  have pos : 0 < (i.frame.census family).live := Nat.pos_of_ne_zero live
  have boundLoad := bound .load
  have boundStore := bound .store
  by_cases load : i.frame.ranks .load = 0
  · by_cases store : i.frame.ranks .store = 0
    · exfalso
      cases family <;> omega
    · refine Or.inr (Or.inr (Or.inl ⟨load, ?_⟩))
      cases family <;> omega
  · by_cases store : i.frame.ranks .store = 0
    · refine Or.inr (Or.inl ⟨store, ?_⟩)
      cases family <;> omega
    · exact Or.inr (Or.inr (Or.inr ⟨load, store, family, pos⟩))

variable (off : s.placement.integer = none) (aux : Auxiliary)

/-! ### The blocks common to every case with capacity -/

/-- **The exchange rejects a false slot input.** Take an instance with crossing capacity and a
passing outer transcript. The slot exchange and the later batches then reject false slot input
claims.

This is the continuation that `Obligations.outerBlock_of_continuation` needs. The state is the
input language of the slot router at the sheets. The route is read from the decoded tables. With
crossings present, the exchange includes the crossing gathers and their closing draws.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes` -/
theorem exchangeContinuation : ∀ (i : Instance s) (d : (Bundle s).Data), HasCrossingCapacity i →
    OuterLaneRecovery.NativeContinuation off i
      (CrossingRegistration.RunSlots.routeAt i d.2) aux d :=
  fun i d cap tr passed => checked_input off aux i d tr cap passed

/-- **The reduction and opening block with crossing capacity.** Sheets whose chunk columns are
not one-hot are rejected.

The statement is `Obligations.ReductionBlock` at every instance with crossing capacity.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
theorem reductionBlock_of_capacity : ∀ (i : Instance s) (d : (Bundle s).Data),
    HasCrossingCapacity i → ReductionBlock off aux i d :=
  fun i d cap _ => LocalChecked.mono off aux i d And.left (checked_batches off aux i d cap)

/-- **The bytecode block with crossing capacity.** Sheets with a wrong entry PC or a final row
that does not halt are rejected.

The statement is `Obligations.BytecodeBlock` at every instance with crossing capacity.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem bytecodeBlock_of_capacity : ∀ (i : Instance s) (d : (Bundle s).Data),
    HasCrossingCapacity i → BytecodeBlock off aux i d :=
  fun i d cap _ _ => LocalChecked.mono off aux i d And.right (checked_batches off aux i d cap)

/-- **The integer block with crossing capacity.** If M is enabled, sheets in which some cycle
fetches an Advice row are rejected.

The statement is `NativeObligations.NativeIntegerBlock` at every instance with crossing capacity.
That block has no capacity premise. Its conclusion is the branch of the integer clause that
`off` selects.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream` -/
theorem nativeIntegerBlock_of_capacity : ∀ (i : Instance s) (d : (Bundle s).Data),
    HasCrossingCapacity i → NativeIntegerBlock off aux i d :=
  fun i d cap _ _ _ _ _ _ => checked_advice off aux i d cap

/-! ### The slot and cycle block in each case -/

/-- **The slot and cycle block with idle tables.** Every reserved table is idle. Sheets that break
the key links, the value identities or the coverage identity are rejected.

The statement is `Obligations.SlotCycleBlock`. With idle tables, the key links hold with no
record. Coverage then asks that no cycle makes a crossing access. A reserved store table asks
for a zero committed increment on each physical rank.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem slotCycleBlock_of_idle : ∀ (i : Instance s) (d : (Bundle s).Data),
    IdleCrossings i → SlotCycleBlock off aux i d := by
  intro i d idle lanes chunks _
  exact idle_slots off aux i d idle lanes chunks

/-- **The slot and cycle block with loads only.** Sheets whose load records break the key
link, the value identity or the coverage identity are rejected.

The statement is `Obligations.SlotCycleBlock`. The store family reserves no rank. Its table is
empty, and its key link and value identity hold with no record.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem slotCycleBlock_of_liveLoads : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveLoadsOnly i → SlotCycleBlock off aux i d := by
  intro i d live lanes chunks _
  have load := lt_of_lt_of_le live.2 (i.frame.census_live_le_ranks .load)
  exact load_slots off aux i d (Nat.ne_of_gt load) live.1 lanes chunks

/-- **The slot and cycle block with stores only.** Sheets whose store records break the key
link, the value identity or the coverage identity are rejected.

The statement is `Obligations.SlotCycleBlock`. The load family reserves no rank. Its table is
empty, and its key link and value identity hold with no record.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem slotCycleBlock_of_liveStores : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveStoresOnly i → SlotCycleBlock off aux i d := by
  intro i d live lanes chunks _
  have store := lt_of_lt_of_le live.2 (i.frame.census_live_le_ranks .store)
  exact store_slots off aux i d (Nat.ne_of_gt store) lanes chunks

/-- **The slot and cycle block with both tables.** Both families reserve ranks. Sheets whose
crossing records break a key link, a value identity or the coverage identity are rejected.

The statement is `Obligations.SlotCycleBlock`. One of the two tables may be idle.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
theorem slotCycleBlock_of_liveBoth : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveBothTables i → SlotCycleBlock off aux i d := by
  intro i d live lanes chunks _
  exact store_slots off aux i d live.2.1 lanes chunks

/-! ### The memory block in each case -/

open private MemoryProof.block from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory

/-- **The memory block with idle tables.** Sheets with wrong outputs or a changed protected word
are rejected, when every reserved table is idle.

The statement is `Obligations.MemoryBlock`. No table has a row in use. The base-word bound then
constrains nothing, and the read hooks have empty record sums.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memoryBlock_of_idle : ∀ (i : Instance s) (d : (Bundle s).Data),
    IdleCrossings i → MemoryBlock off aux i d :=
  fun i d idle => MemoryProof.block off aux i d idle.1

/-- **The memory block with loads only.** Sheets with wrong outputs, a changed protected
word or a load base word out of range are rejected.

The statement is `Obligations.MemoryBlock`. The memory read has no port writer. A passing read
fixes only the corrected read claim. `truth_of_keys` gives the uncorrected claims from the
one-hot chunks, the lane rows and the key links. The block assumes all three.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem memoryBlock_of_liveLoads : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveLoadsOnly i → MemoryBlock off aux i d :=
  fun i d loads => MemoryProof.block off aux i d
    ⟨.load, Nat.ne_of_gt (loads.2.trans_le (i.frame.census_live_le_ranks .load))⟩

/-- **The memory block with stores only.** Sheets with wrong outputs, a changed protected
word or a store base word out of range are rejected.

The statement is `Obligations.MemoryBlock`. The memory read has a port writer. A passing read
then gives the uncorrected read claims.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem memoryBlock_of_liveStores : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveStoresOnly i → MemoryBlock off aux i d :=
  fun i d stores => MemoryProof.block off aux i d
    ⟨.store, Nat.ne_of_gt (stores.2.trans_le (i.frame.census_live_le_ranks .store))⟩

/-- **The memory block with both tables.** Both families reserve ranks. Sheets with wrong
outputs, a changed protected word or a crossing base word out of range are rejected.

The statement is `Obligations.MemoryBlock`. The store reservation makes the memory read a port
writer, even when the store table is idle.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem memoryBlock_of_liveBoth : ∀ (i : Instance s) (d : (Bundle s).Data),
    LiveBothTables i → MemoryBlock off aux i d :=
  fun i d both => MemoryProof.block off aux i d ⟨.store, both.2.1⟩

/-! ### The six blocks for every shape with no M reservation -/

/-- **The outer block.** Sheets with a nonzero lane residual are rejected.

With crossing capacity, `exchangeContinuation` supplies the continuation of
`Obligations.outerBlock_of_continuation`. With none, the zero-capacity block applies.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem outerBlock : ∀ i d, OuterBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · exact outerBlock_of_continuation off aux i d (exchangeContinuation off aux i d capacity)
  · exact NativeObligations.outerBlock off aux (noCrossingCapacity_of_not capacity) i d

/-- **The reduction and opening block.** Sheets whose chunk columns are not one-hot are
rejected. The proof splits on crossing capacity.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream` -/
theorem reductionBlock : ∀ i d, ReductionBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · exact reductionBlock_of_capacity off aux i d capacity
  · exact NativeObligations.reductionBlock off aux (noCrossingCapacity_of_not capacity) i d

/-- **The bytecode block.** Sheets with a wrong entry PC or a final row that does not halt are
rejected. The proof splits on crossing capacity.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem bytecodeBlock : ∀ i d, BytecodeBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · exact bytecodeBlock_of_capacity off aux i d capacity
  · exact NativeObligations.bytecodeBlock off aux (noCrossingCapacity_of_not capacity) i d

/-- **The slot and cycle block.** Sheets whose crossing records break the key link, the value
identity or the coverage identity are rejected. The proof splits on the four cases of
`crossing_cases`, or zero capacity.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes` -/
theorem slotCycleBlock : ∀ i d, SlotCycleBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · rcases crossing_cases capacity with idle | loads | stores | both
    · exact slotCycleBlock_of_idle off aux i d idle
    · exact slotCycleBlock_of_liveLoads off aux i d loads
    · exact slotCycleBlock_of_liveStores off aux i d stores
    · exact slotCycleBlock_of_liveBoth off aux i d both
  · exact NativeObligations.slotCycleBlock off aux (noCrossingCapacity_of_not capacity) i d

/-- **The memory block.** Sheets with wrong outputs, a changed protected word or a base word out
of range are rejected. The proof splits on the four cases of `crossing_cases`, or zero capacity.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memoryBlock : ∀ i d, MemoryBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · rcases crossing_cases capacity with idle | loads | stores | both
    · exact memoryBlock_of_idle off aux i d idle
    · exact memoryBlock_of_liveLoads off aux i d loads
    · exact memoryBlock_of_liveStores off aux i d stores
    · exact memoryBlock_of_liveBoth off aux i d both
  · exact NativeObligations.memoryBlock off aux (noCrossingCapacity_of_not capacity) i d

/-- **The integer block.** If M is enabled, sheets in which some cycle fetches an Advice row are
rejected. With crossing capacity, `nativeIntegerBlock_of_capacity` gives the unreserved branch.
`NativeObligations.integerClauseHolds_of_unreserved` turns it into the integer clause.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream` -/
theorem integerBlock : ∀ i d, IntegerBlock off aux i d := by
  intro i d
  by_cases capacity : HasCrossingCapacity i
  · exact fun r c b sl l m => LocalChecked.mono off aux i d
      (integerClauseHolds_of_unreserved off i d.2)
      (nativeIntegerBlock_of_capacity off aux i d capacity r c b sl l m)
  · exact NativeObligations.integerBlock off aux (noCrossingCapacity_of_not capacity) i d

/-! ### Knowledge soundness -/

/-- **The local identities with no M reservation.** For every shape with no M reservation,
`ExtractionRate.LocalIdentities` holds. The six blocks hold at every instance and sheet datum.
`Obligations.localIdentities_of_blocks` combines them.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem localIdentities : ExtractionRate.LocalIdentities off aux :=
  localIdentities_of_blocks off aux (outerBlock off aux) (reductionBlock off aux)
    (bytecodeBlock off aux) (slotCycleBlock off aux) (memoryBlock off aux) (integerBlock off aux)

/-- **Knowledge soundness with no M reservation.** Take a shape with no M reservation. Its
verifier is round-by-round knowledge sound for halting Sail runs, at `sheetRate`.

Read the Lean as follows. The verifier is `UnreservedVerifier.run` with public route `route`.
The relation asks that the instance has a halting Sail run of the extracted length. The error at
each challenge is `sheetRate s`. The statement has no premise on the crossing tables and no
certificate premise. `localIdentities` supplies the certificate. The auxiliary data do not change
the price. Any value therefore serves.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem knowledge_sound (route : Route) :
    (Choreo.oracleVerifier (UnreservedVerifier.run off route)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True) (sheetRate s) :=
  ExtractionRate.knowledge_sound off route ⟨⟨0, 0⟩, 0, []⟩
    (localIdentities off ⟨⟨0, 0⟩, 0, []⟩)

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
