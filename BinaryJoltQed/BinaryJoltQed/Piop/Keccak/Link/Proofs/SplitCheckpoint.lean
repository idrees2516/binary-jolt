import BinaryJoltQed.Piop.Keccak.Link.Proofs.BoundaryAffine

/-!
# The checkpoint side of the boundary split

The split check compares a boundary opening with the input target and the checkpoint side. The
checkpoint side is a sum of per-partition checkpoint values. Rust does not trust these values.
It hands each one, with the dead record's padding, to the commitment opening of the partition's
committed checkpoint columns. The opening stage of the verifier certifies those openings.

This module names what those openings give the split: the checkpoint side equals the value of
the second segment's starts, $B$. With it, the split check fixes each input target to the first
segment's value $A$, with no premise left on the opening's form.

## Main definitions

* `CheckpointSideOpened`: the checkpoint side of one split is $B$.
* `CheckedCheckpoints`: this holds for both boundary openings.

## Main statements

* `CheckedSplit.middle_input_eq_opened`, `CheckedSplit.inputs_input_eq_opened`: each input
  target is the first segment's value.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (States boundaryTable)

/-- **The checkpoint openings certify the checkpoint side of a split.** The checkpoint side of
`targets` at `point` equals the value of segment 1's starts at `point`.

How to read it: Rust turns each partition's checkpoint value into one claim on the partition's
committed checkpoint columns. The claim reads the record, lane and bit coordinates of the
opening. Its value is the checkpoint value plus the dead record's padding times the mass of the
records past the capacity. The opening stage certifies these claims. With the GKR's segment-1
starts laid out as the committed checkpoints, the claims give this equation.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:460-462`, `Routing::finish` -/
def CheckpointSideOpened (keccak : KeccakShape) (start : States)
    (point : Fin (keccak.instanceLog + 12) → F128) (targets : BoundaryTargets keccak) : Prop :=
  splitCheckpoint keccak (openingPointOf keccak point) targets = segmentValue keccak start point 1

/-- **Both checkpoint sides are certified**: the middle split at the middle opening and the input
split at the input opening. `start` holds the GKR's segment starts.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:460-462`, `Routing::finish` -/
structure CheckedCheckpoints (keccak : KeccakShape)
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (start : States) : Prop where
  /-- The middle split's checkpoint side is segment 1's value at the middle opening. -/
  middle : CheckpointSideOpened keccak start (boundaryPoint split.middle) split.targets.middle
  /-- The input split's checkpoint side is segment 1's value at the input opening. -/
  inputs : CheckpointSideOpened keccak start (boundaryPoint claims.inputs) split.targets.inputs

/-- **The middle input target is the first segment's value.** The middle opening holds on the
boundary table of `start`, as the GKR shows. The checkpoint sides are certified. The selector is
not 1, which a GKR challenge misses except with probability $1/q$. -/
theorem CheckedSplit.middle_input_eq_opened {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (start : States) (holds : split.middle.Holds (boundaryTable (gkrShape keccak) start))
    (opened : CheckedCheckpoints keccak split start)
    (selector : openingSelector keccak (boundaryPoint split.middle) ≠ 1) :
    split.targets.middle.input = segmentValue keccak start (boundaryPoint split.middle) 0 :=
  split.middle_input_eq_segment start holds opened.middle selector

/-- **The input target is the first segment's value**, under the premises of
`CheckedSplit.middle_input_eq_opened` for the input opening. -/
theorem CheckedSplit.inputs_input_eq_opened {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (start : States) (holds : claims.inputs.Holds (boundaryTable (gkrShape keccak) start))
    (opened : CheckedCheckpoints keccak split start)
    (selector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1) :
    split.targets.inputs.input = segmentValue keccak start (boundaryPoint claims.inputs) 0 :=
  split.inputs_input_eq_segment start holds opened.inputs selector

end BinaryJoltQed.Piop.Keccak.Link
