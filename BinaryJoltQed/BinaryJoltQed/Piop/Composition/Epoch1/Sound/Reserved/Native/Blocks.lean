import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Obligations
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations

/-!
# The native obligations of the reserved reader, one per batch group

`ReservedExtraction.NativeBlock` asks for one soundness tree on the reserved wire. Given the
integer clause, the tree must reject sheets that break `SheetExtraction.identitiesRelation`.
This module splits that certificate into one tree per group of conjuncts, as
`Obligations` does on the wire without an M reservation.

The groups are those of `Obligations`. Each tree here runs on the reserved reader instead.
That reader is `PublicVerifier.reservedRemaining`, and its price is `reservedRate`.

The reserved reader does not run the batches of `RunSlots.run`. Its outer batch also hosts the
sparse members of the integer prologue. Coverage registration precedes its slot exchange. Its
cycle batch joins the M sources and reads. Its memory, bytecode and opening batches carry the
M records. The messages and draws therefore differ from those of the unreserved wire, and no
tree of `Obligations` moves to this wire. Each block below is a separate statement.

The blocks follow the tiers of `Sound/Reserved/Obligations.lean`. The membership, sparse and
arithmetic blocks of `ReservedExtraction` assume the one-hot chunks. The reduction block
therefore assumes nothing. The bytecode block assumes nothing either. The outer block assumes
only the one-hot chunks. The slot and cycle block assumes the integer clause and the first three
groups below. The memory block also assumes the slot result and the lane rows. The native
certificate has the clause as the antecedent of its initial test. That premise therefore costs
nothing.

The list gives the groups in the order that `nativeBlock_of_blocks` tests them. The reduction
and bytecode blocks do not depend on each other or on the outer block.

* The reduction and opening batches: the chunk columns are one-hot.
* The outer batch: every lane residual of the routed witness is zero.
* The bytecode batch: the entry PC and the halting final row.
* The slot and cycle batches: the key links, the crossing values and the coverage identity.
* The memory read and value batches: the outputs, the protected words and the base words.

The lane rows follow from the first four groups by `Obligations.lanesHold_of_residual`. The
integer clause of the relation is the premise itself on this branch.

## Main definitions

* `ReservedChecked`: a soundness tree on the reserved wire after the sheets, at `reservedRate`.
* `OuterBlock`, `ReductionBlock`, `BytecodeBlock`, `SlotCycleBlock`, `MemoryBlock`: the
  obligation of each batch group on the reserved wire.

`Proofs/Blocks.lean` assembles `ReservedExtraction.NativeBlock` from the five blocks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative

open Spec.Epoch1 (Instance Shape)
open Commitment (Bundle)
open Router.Slots (Checked)
open UnreservedVerifier (Route)
open ReservedExtraction (ReservedClause reservation reservedRate)
open Obligations (LaneResidualZero ChunksHold BytecodeHolds SlotCycleHolds LanesHold
  MemoryHolds)

variable {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : Route)
/-- **A soundness tree on the reserved wire after the sheets.** If `state` is false, the
reserved reader rarely accepts. Each challenge adds at most its price.

Read the definition as `ReservedExtraction.Block` at one instance `i` and one datum `d`. The
script is the reserved reader `PublicVerifier.reservedRemaining` with record pointer `π` and
crossing route `ρ`. The output test is `True`. Only the checks decide acceptance. The price
is `reservedRate on`, the row of `reservedNodes s` at each challenge. The premise `on` selects
the reserved branch, where this reader is defined.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
def ReservedChecked (i : Instance s) (d : (Bundle s).Data) (state : Prop) : Prop :=
  Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d state (fun _ _ => True)
    (reservedRate on)

/-- **The reserved outer block.** Given one-hot chunks, sheets with a nonzero lane residual are
rejected.

The joint outer batch hosts the native zero claim of the routed witness together with the
sparse members. A false member output could cancel a false native value. The later batches
reject both, but they read the trace correctly only when the chunks are one-hot.
`ReductionBlock` supplies that premise.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
def OuterBlock (i : Instance s) (d : (Bundle s).Data) : Prop :=
  ChunksHold i d.2 → ReservedChecked on cursor π ρ i d (LaneResidualZero i d)

/-- **The reserved reduction and opening block.** Sheets whose chunk columns are not one-hot are
rejected.

The block has no premise. If the chunks are not one-hot, some fixed polynomial of the trace
sheet is nonzero. Its degree is at most two in each variable. Every batch of this wire carries
it to the final openings. These openings also open the record columns of the M reservation.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def ReductionBlock (i : Instance s) (d : (Bundle s).Data) : Prop :=
  ReservedChecked on cursor π ρ i d (ChunksHold i d.2)

/-- **The reserved bytecode block.** Sheets with a wrong entry PC or a final row that does not
halt are rejected.

The block has no premise. The entry check compares the PC of the first cycle in the trace
sheet with the public entry PC. A wrong entry PC is a fixed nonzero polynomial of that sheet.
The halt check reads only public data. If the program has a final row, that row must be a
valid halt for the panic flag.
The bytecode batch of this wire also adds the Advice member port of the M records.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
def BytecodeBlock (i : Instance s) (d : (Bundle s).Data) : Prop :=
  ReservedChecked on cursor π ρ i d (BytecodeHolds i d.2)

/-- **The reserved slot and cycle block.** Sheets whose crossing records break the key link, the
value identity or the coverage identity are rejected.

The premises are the integer clause and the conclusions of the outer, reduction and bytecode
blocks. The slot gathers of this wire start with the M gathers. Its cycle batch also joins the
M sources and reads.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def SlotCycleBlock (i : Instance s) (d : (Bundle s).Data) : Prop :=
  ReservedClause i d.2 (reservation on) → LaneResidualZero i d → ChunksHold i d.2 →
    BytecodeHolds i d.2 → ReservedChecked on cursor π ρ i d (SlotCycleHolds i d.2)

/-- **The reserved memory block.** Sheets with wrong outputs, a changed protected word or a base
word out of range are rejected.

The premises are the integer clause, the conclusions of the earlier blocks and the lane rows.
The memory read proofs of the composition take `LaneRowsHold` and the one-hot chunks as
hypotheses.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def MemoryBlock (i : Instance s) (d : (Bundle s).Data) : Prop :=
  ReservedClause i d.2 (reservation on) → LaneResidualZero i d → ChunksHold i d.2 →
    BytecodeHolds i d.2 → SlotCycleHolds i d.2 → LanesHold i d.2 →
      ReservedChecked on cursor π ρ i d (MemoryHolds i d.2)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative
