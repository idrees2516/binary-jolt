import BinaryJoltQed.Piop.Keccak.Link.OutputPoints

/-!
# The Keccak boundary split check

After the GKR, Rust splits each boundary opening into two parts. The first segment's value is a
virtual input target, which the RAM gathers then check against the records' port words. The
second segment's value is a sum of per-partition checkpoints, which the committed checkpoint
tables then authenticate. The opening's segment selector $s$ joins the two parts:
$$v = (1 + s) \cdot \mathit{input} + s \cdot \mathit{checkpoint}.$$
The checkpoint sum gives each partition its corner factor, and pads the records outside a
smaller partition with the dead record's checkpoint.

The factors come from the instance coordinates of the opening itself, not from the `KeccakLow`
draw. This module defines Rust's split values and the check on them.

## Main definitions

* `BoundaryTargets`, `SplitTargets`: Rust's split values.
* `openingSelector`: the segment selector of a boundary opening.
* `checkpointPadding`, `splitCheckpoint`: the checkpoint side of the split.
* `SplitHolds`: the split check of one opening.
* `CheckedSplit`: split values that pass Rust's check on both openings.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)

/-- **One split of a boundary opening**: the virtual input target and one checkpoint value per
occupied partition.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:47`, `BoundaryTargets` -/
structure BoundaryTargets (keccak : KeccakShape) where
  /-- The first segment's value: the virtual input target. -/
  input : F128
  /-- The checkpoint value of each partition. -/
  checkpoints : Fin keccak.partitions.length → F128

/-- **Rust's split values**: the middle and input splits, and the short partition's input flags.
Rust sends the flags exactly when the short partition is occupied. Here they are always present.
Without a short partition they are padding that no check reads. The wire length belongs to the
parser, not to this type. The prover sends the split values after the GKR. The verifier absorbs
them before it draws the RAM coefficients.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:59`, `SplitTargets` -/
structure SplitTargets (keccak : KeccakShape) where
  /-- The split of the middle opening. -/
  middle : BoundaryTargets keccak
  /-- The split of the input opening. -/
  inputs : BoundaryTargets keccak
  /-- The short partition's input flags. -/
  shortFlags : Fin 2 → F128

/-- **The segment selector of a boundary opening**: the coordinate after the 5 lane
coordinates. It is 0 on the first segment and 1 on the second.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:421-423`, `Routing::finish` -/
def openingSelector (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128) :
    F128 :=
  point ⟨keccak.instanceLog + 5, by omega⟩

/-- **The dead record's checkpoint at the lane and bit point**: the sum over the 32 lane slots
of the lane equality factor times the word's value at the bit point. It pads the records
outside a partition smaller than the joint instance.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:427-431`, `Routing::finish` -/
def checkpointPadding (lane : Fin 5 → F128) (bit : Fin 6 → F128) : F128 :=
  ∑ ℓ : Fin 32, eqIndex lane ℓ.val * wordValue bit Ports.deadCheckpoint[ℓ]

/-- **The checkpoint side of a split.** Each partition adds its corner factor times its
zero-extension factor times its checkpoint value. The records outside the partition add the
dead record's checkpoint instead. All factors are read at the opening's own instance point.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:460-462`, `Routing::finish` -/
def splitCheckpoint (keccak : KeccakShape) (o : OpeningPoint keccak)
    (targets : BoundaryTargets keccak) : F128 :=
  ∑ c, topFactor o.top c.val *
    (extensionFactor o.low (cornerLog keccak c) * targets.checkpoints c +
      (1 + extensionFactor o.low (cornerLog keccak c)) * checkpointPadding o.lane o.bit)

/-- **Rust's split check of one boundary opening.** The opening's value equals one minus the
selector times the input target, plus the selector times the checkpoint side. In
characteristic two, $1 + s = 1 - s$. Here `point` is the opening's point and `value` its value.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:468-472`, `Routing::finish` -/
def SplitHolds (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128)
    (value : F128) (targets : BoundaryTargets keccak) : Prop :=
  value = (1 + openingSelector keccak point) * targets.input +
    openingSelector keccak point * splitCheckpoint keccak (openingPointOf keccak point) targets

/-- The GKR's slot exponent is 6: depth 12 gives two segments of 32 slots. -/
theorem gkrShape_slotLog (keccak : KeccakShape) : (gkrShape keccak).slotLog = 6 := by
  have h : Nat.clog 2 (2 ^ 1) = 1 := Nat.clog_pow 2 1 (by norm_num)
  norm_num at h
  show 5 + Nat.clog 2 (24 / 12) = 6
  norm_num [h]

/-- The GKR's boundary openings have the coordinates of `openingPointOf`. -/
theorem gkrShape_boundaryVars (keccak : KeccakShape) :
    (gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6 = keccak.instanceLog + 12 := by
  rw [gkrShape_slotLog]
  rfl

/-- The point of a GKR boundary opening, with the coordinates of `openingPointOf`. -/
def boundaryPoint {keccak : KeccakShape}
    (o : Piop.Keccak.Opening F128 ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6)) :
    Fin (keccak.instanceLog + 12) → F128 :=
  fun i => o.point (Fin.cast (gkrShape_boundaryVars keccak).symm i)

/-- **Split values that pass Rust's check.** The claims have a middle opening, as depth 12
always gives two segments. Both boundary openings pass the split check with their targets.
Rust also checks the counts of checkpoints and flags. The types here fix the checkpoint count.
They always hold two short flags, which are unread padding when no short partition is occupied.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370`, `Routing::finish` -/
structure CheckedSplit (keccak : KeccakShape) (claims : Piop.Keccak.Claims (gkrShape keccak) F128)
    where
  /-- The split values. -/
  targets : SplitTargets keccak
  /-- The middle opening. -/
  middle : Piop.Keccak.Opening F128 ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6)
  /-- The claims' middle opening is `middle`. -/
  middle_eq : claims.middle = some middle
  /-- The middle opening passes the split check. -/
  middle_split : SplitHolds keccak (boundaryPoint middle) middle.value targets.middle
  /-- The input opening passes the split check. -/
  inputs_split : SplitHolds keccak (boundaryPoint claims.inputs) claims.inputs.value
    targets.inputs

end BinaryJoltQed.Piop.Keccak.Link
