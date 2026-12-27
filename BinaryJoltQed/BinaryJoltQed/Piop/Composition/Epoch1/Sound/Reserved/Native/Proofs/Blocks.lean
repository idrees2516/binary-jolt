import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Proofs.Obligations
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Report
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Block
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Assembly
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly

/-!
# Assembling the native certificate of the reserved reader

The five blocks of `ReservedNative` give `ReservedExtraction.NativeBlock`. The proof follows
`Obligations.localIdentities_of_blocks`. If the integer clause fails, the initial test holds
and any tree serves. Otherwise take the first group that fails, in the order reduction,
outer, bytecode, slots and cycles, memory. Its block applies, because the clause and every
earlier group hold, and its tree rejects the sheets.

The reduction and bytecode blocks follow from `ReservedExtraction.BatchPoly.batch_facts_checked`.
The outer block follows from `OuterBlock.outer_checked`, the slot and cycle block from
`SlotAssembly.slot_cycle_checked` and the memory block from `MemoryReport.memory_checked`.

## Main results

* `integerClauseHolds_of_reserved`: on the reserved branch, the integer clause is the integer
  group of `Obligations`.
* `nativeBlock_of_blocks`: the five blocks give `ReservedExtraction.NativeBlock`.
* `outerBlock`, `reductionBlock`, `bytecodeBlock`, `slotCycleBlock` and `memoryBlock`: the five
  blocks at the zero record pointer and the zero crossing route.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative

open Spec.Epoch1 (Instance Shape)
open Commitment (Bundle)
open Router.Slots (Checked)
open UnreservedVerifier (Route)
open ReservedExtraction (ReservedClause reservation NativeBlock)
open Obligations (LaneResidualZero ChunksHold BytecodeHolds SlotCycleHolds LanesHold
  MemoryHolds IntegerClauseHolds lanesHold_of_residual identitiesRelation_of_groups)

variable {s : Shape} (on : s.placement.integer ≠ none)

/-- **The integer clause is the integer group.** On the reserved branch, `ReservedClause` at
the placement's reservation gives `Obligations.IntegerClauseHolds`.

The integer group matches on the reservation of the placement. The premise `on` selects its
`some` branch, whose text is that of `ReservedClause`. -/
theorem integerClauseHolds_of_reserved {i : Instance s} {sheets : s.Sheets}
    (clause : ReservedClause i sheets (reservation on)) : IntegerClauseHolds i sheets := by
  have reserved : i.frame.placement.integer = some (reservation on) :=
    (Option.some_get _).symm
  unfold IntegerClauseHolds
  dsimp only
  split
  · next m same =>
    obtain rfl : m = reservation on := Option.some.inj (same.symm.trans reserved)
    exact clause
  · next same => exact absurd (same.symm.trans reserved) (by simp)

variable {on} {cursor : Integer.LaneCursor} {π : ℕ → ℕ} {ρ : Route}

/-- **The five blocks give the native certificate.** Let every block hold at every instance and
sheet datum. Then `ReservedExtraction.NativeBlock` holds for the same pointer and route.

The initial test is an implication from the integer clause. If the clause fails, the test
holds, and a tree that keeps a true state serves. Otherwise the proof splits on the first group
that fails, as in `Obligations.localIdentities_of_blocks`. The reduction block comes first,
because it has no premise and the outer block assumes its conclusion. The lane rows come from
`Obligations.lanesHold_of_residual` before the memory block. If no group fails, the memory
block's tree serves, with a true state. The clause itself gives the integer group.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem nativeBlock_of_blocks
    (outer : ∀ i d, OuterBlock on cursor π ρ i d)
    (reduction : ∀ i d, ReductionBlock on cursor π ρ i d)
    (bytecode : ∀ i d, BytecodeBlock on cursor π ρ i d)
    (slots : ∀ i d, SlotCycleBlock on cursor π ρ i d)
    (memory : ∀ i d, MemoryBlock on cursor π ρ i d) :
    NativeBlock on cursor π ρ := by
  intro i d
  change ReservedChecked on cursor π ρ i d
    (ReservedClause i d.2 (reservation on) → SheetExtraction.identitiesRelation i d.2)
  by_cases clause : ReservedClause i d.2 (reservation on)
  swap
  · exact Obligations.held.weaken (fun _ h => (clause h).elim) fun _ _ h => h
  have reject {A : Prop} (false : ¬A) (cert : ReservedChecked on cursor π ρ i d A) :
      ReservedChecked on cursor π ρ i d
        (ReservedClause i d.2 (reservation on) → SheetExtraction.identitiesRelation i d.2) :=
    cert.weaken (fun h => (false h).elim) fun _ _ h => h
  by_cases c : ChunksHold i d.2
  swap
  · exact reject c (reduction i d)
  by_cases r : LaneResidualZero i d
  swap
  · exact reject r (outer i d c)
  by_cases b : BytecodeHolds i d.2
  swap
  · exact reject b (bytecode i d)
  by_cases sl : SlotCycleHolds i d.2
  swap
  · exact reject sl (slots i d clause r c b)
  have l : LanesHold i d.2 := lanesHold_of_residual i d r c b sl
  exact (memory i d clause r c b sl l).weaken
    (fun m _ => identitiesRelation_of_groups i d.2 c b sl l m
      (integerClauseHolds_of_reserved on clause))
    fun _ _ h => h

variable (on)

/-! ### The five blocks at the public defaults -/

-- CHECK: crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream
-- hosts the sparse members with the native zero claim in one batch after the sparse draw.
/-- **The joint outer batch tests the lane residuals.** Take a shape with an M reservation. Use the
zero record pointer and the zero crossing route. Given one-hot chunks, the reserved reader rejects
sheets with a nonzero lane residual, unless a bad challenge occurs.

Read the statement as `OuterBlock` at every instance and sheet datum. Each conditional error is at
most its row of `reservedRate on`. The premise of one-hot chunks comes from `reductionBlock`. The
suffix after the outer report needs it to read the trace correctly.

The proof is `OuterBlock.outer_checked`, and its core is `OuterHost.joint_checked`. The batch first
draws an equality point. A nonzero lane residual makes the multilinear extension of the residuals
nonzero at that point, except with the error of that draw. Since the native input claim is zero, its
claim error is then nonzero. The input claims of the members are the claims of the sparse batch. So
the vector of input claim errors is nonzero, and it is fixed before the host draws its weights.
Uniform weights cancel a fixed nonzero vector with probability at most $1/|F|$.
`Hosted.host_round_by_round_sound` charges each scheduled sumcheck round its degree over $|F|$.

After the rounds, the final check passes only if some reported output is false. The bound on
cancellation does not cover the outputs, because they can depend on the weights. The suffix after
the report checks them instead, by `PostReport.afterReport_checked`. Its slot input fixes the three
native values, by `OuterReports.native_values`. Coverage, the advice tensors and the last opening
fix the member outputs, by `OuterReports.member_outputs`.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem outerBlock : ∀ i d, OuterBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d :=
  fun i d chunks => OuterBlock.outer_checked on _ _ _ i d chunks

-- CHECK: crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream
-- opens the trace sheet, the record columns and any auxiliary column at the last point.
/-- **The reserved reduction and opening batches test the one-hot chunks.** Take a shape with an
M reservation. At the public defaults, the reserved reader rejects sheets whose chunk columns
are not one-hot.

Read the statement as `ReductionBlock` at every instance and sheet datum. It has no premise.
If the chunks are not one-hot, a fixed polynomial of the trace sheet is nonzero. The proof is
the first half of `ReservedExtraction.BatchPoly.batch_facts_checked`, which carries that
polynomial along the reserved wire.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
theorem reductionBlock :
    ∀ i d, ReductionBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d := fun i d =>
  (ReservedExtraction.BatchPoly.batch_facts_checked on _ _ _ i d).weaken And.left
    fun _ _ h => h

-- CHECK: crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points
-- checks the entry PC; `check_public_halt` checks the terminal successor.
/-- **The reserved bytecode batch tests the entry PC and the final row.** Take a shape with an M
reservation at the public defaults. The reader rejects a wrong entry PC. If a final row exists,
it must match the panic flag.

Read the statement as `BytecodeBlock` at every instance and sheet datum. It has no premise.
A wrong entry PC is a fixed nonzero polynomial of the trace sheet. The halt check reads only
public data. If the program has a final row, that row must be a valid halt for the panic flag.
The proof is the second half of `ReservedExtraction.BatchPoly.batch_facts_checked`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem bytecodeBlock :
    ∀ i d, BytecodeBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d := fun i d =>
  (ReservedExtraction.BatchPoly.batch_facts_checked on _ _ _ i d).weaken And.right
    fun _ _ h => h

-- CHECK: crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles
-- joins the M sources and reads with the crossing families in one cycle batch.
/-- **The reserved slot and cycle batches test the crossing records.** Take a shape with an M
reservation. At the public defaults, the reserved reader rejects sheets whose crossing records
break a key link, a value identity or the coverage identity. A bad challenge is the only
exception. The integer clause and the earlier groups are premises.

Read the statement as `SlotCycleBlock` at every instance and sheet datum. The proof uses only
the zero lane residuals and the one-hot chunks among the premises.

The proof is `SlotAssembly.slot_cycle_checked`, which splits on crossing capacity. With crossing
capacity, the reader tests the key links, by `SlotKeys.keys_checked`. It also tests the value
reads, by `SlotValues.values_checked`. Together these give the group, by `sheets_of_values`.
Without crossing capacity, the decoded load and store tables have no rows in use. The lane
residuals and one-hot chunks then clear every crossing bit, by `clear_of_lanes`. So the group
holds without any test.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem slotCycleBlock :
    ∀ i d, SlotCycleBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d :=
  fun i d _ lanes chunks _ => SlotAssembly.slot_cycle_checked i d on _ _ _ lanes chunks

-- CHECK: crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify
-- runs the memory read and value batches after record preparation.
/-- **The reserved memory batches test the outputs, protected words and base words.** Take a
shape with an M reservation. At the public defaults, the reserved reader rejects sheets with
wrong outputs, a changed protected word or a base word out of range. A bad challenge is the
only exception. The integer clause, the earlier groups and the lane rows are premises.

Read the statement as `MemoryBlock` at every instance and sheet datum. The proof uses the
one-hot chunks, the lane rows and the slot and cycle group among the premises.

The proof is `MemoryReport.memory_checked`. After the sparse report, the reader tests one memory
polynomial of the datum. This polynomial is zero exactly when the base residuals vanish
initially. If a base point fails, the polynomial is one and the memory batches reject. On a
datum with the original cells, the trace and the decoded tables are those of the sheets. The
sheet obligations then separate the reads from the store increments. The base residuals then
give `MemoryHolds`, by `MemoryReport.report_memory`. Finally `selected_carries` passes this test
through the selected prefix.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memoryBlock : ∀ i d, MemoryBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d :=
  fun i d _ _ chunks _ slots lanes =>
    MemoryReport.memory_checked on _ _ _ i d chunks lanes slots

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative
