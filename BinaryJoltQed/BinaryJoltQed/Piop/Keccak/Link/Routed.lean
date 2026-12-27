import BinaryJoltQed.Piop.Keccak.Link.RamRouting
import BinaryJoltQed.Piop.Keccak.Link.Proofs.CommittedStarts

/-!
# The claims that the Keccak routing pass hands to the cycle reduction

Besides the RAM endpoints, `Routing::finish` returns the claims it routes to the committed
columns (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496`). For the middle and
then the input opening it walks the corners. At the input opening a short corner first routes its
two input flags (`Routing::flag_claims`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, pushed at `:454`). Every corner then
routes its checkpoint value (`Routing::checkpoint_claim`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, pushed at `:464`). Last, each corner
routes its two output flags at the output opening's record point (`:490`). The chain prepends the
record endpoint claims (`KeccakChain::finish`,
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::finish`), and
`extend_keccak` passes the whole list to the cycle reduction
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs:181-191`).

This module writes the routed claims at the level of what they claim, and shows that true
checkpoint claims certify both checkpoint sides of the boundary split.

## Main definitions

* `RoutedClaim`: one routed claim, a checkpoint value or a flag of one corner.
* `routedOf`, `routedClaims`: the routed claims in Rust's order.
* `RoutedCheckpointsHold`: every routed checkpoint claim holds on the committed records.

## Main statements

* `checkedCheckpoints_of_routed`: true routed checkpoint claims give `CheckedCheckpoints` on the
  starts built from the committed records.
* `CheckedSplit.input_eq_of_routed`: with the boundary openings true on those starts and the
  selectors not 1, both input targets are segment 0's values.
* `CheckedSplit.boundaryHolds_of_routed`: conversely, with both input targets segment 0's values,
  the boundary openings hold on those starts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (States Opening boundaryTable)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

/-- **One claim that the routing pass hands to the committed columns.** A checkpoint claim says
that corner `c`'s committed checkpoint columns, read at the opening's record, lane and bit
coordinates, give `value` plus the padding of the records past the capacity
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim`). A flag
claim says that corner `c`'s committed flag `k`, read at `record`, is `value`
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, `Routing::flag_claims`). -/
inductive RoutedClaim (keccak : KeccakShape) where
  /-- Corner `c`'s checkpoint value at an opening. -/
  | checkpoint (c : Fin keccak.partitions.length) (o : OpeningPoint keccak) (value : F128)
  /-- Corner `c`'s flag `k` at a record point. -/
  | flag (c : Fin keccak.partitions.length) (record : Fin (cornerLog keccak c) → F128)
      (k : Fin 2) (value : F128)

variable {keccak : KeccakShape} {entries : RecordEntries}

/-- **The two flag claims of corner `c`** at `record`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:258`, `Routing::flag_claims` -/
def flagPair (c : Fin keccak.partitions.length) (record : Fin (cornerLog keccak c) → F128)
    (flags : Fin 2 → F128) : List (RoutedClaim keccak) :=
  [.flag c record 0 (flags 0), .flag c record 1 (flags 1)]

/-- **The routed claims in Rust's order**: every corner's checkpoint claim at the middle
opening; then, corner by corner at the input opening, the two input flags of a short corner and
the corner's checkpoint claim; then every corner's two output flags at the output opening.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:438-491`, `Routing::finish` -/
def routedOf (targets : SplitTargets keccak) (outputs : NativeOutputs keccak)
    (r : RamOpenings keccak) : List (RoutedClaim keccak) :=
  (List.finRange keccak.partitions.length).map
      (fun c => .checkpoint c r.middle (targets.middle.checkpoints c)) ++
    (List.finRange keccak.partitions.length).flatMap (fun c =>
      (if cornerPartition keccak c = .short then
        flagPair c (cornerRecordPoint r.inputs c) r.shortFlags else []) ++
      [.checkpoint c r.inputs (targets.inputs.checkpoints c)]) ++
    (List.finRange keccak.partitions.length).flatMap fun c =>
      flagPair c (fun i => r.output.record c i.val) (outputs.flags c)

variable (keccak) in
/-- **The routed claims of the pass**, `none` exactly when Rust fails for want of a middle
opening, as `routingEndpoints` is. -/
def routedClaims (claims : Piop.Keccak.Claims (gkrShape keccak) F128)
    (targets : SplitTargets keccak) (outputs : NativeOutputs keccak) :
    Option (List (RoutedClaim keccak)) :=
  (routingOpenings keccak claims targets).map (routedOf targets outputs)

/-- **Every routed checkpoint claim holds** on the committed records `g`.

Why it is a premise: the opening stage certifies the routed claims against the committed columns.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:362-365`, `Routing::checkpoint_claim` -/
def RoutedCheckpointsHold (g : CornerRecords keccak entries) (routed : List (RoutedClaim keccak)) :
    Prop :=
  ∀ c o value, RoutedClaim.checkpoint c o value ∈ routed →
    g.checkpointRead o c = value + g.suffixMass o c * checkpointPadding o.lane o.bit

/-- **True routed checkpoint claims certify both checkpoint sides** on the starts built from the
committed records, with no layout premise. -/
theorem checkedCheckpoints_of_routed {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) (outputs : NativeOutputs keccak)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (holds : RoutedCheckpointsHold g
      (routedOf split.targets outputs (checkedOpenings keccak claims split))) :
    CheckedCheckpoints keccak split (g.checkpointStates base) := by
  refine checkedCheckpoints_of_committed split g base nonempty (fun c => holds _ _ _ ?_)
    (fun c => holds _ _ _ ?_)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨c, List.mem_finRange c, List.mem_append_right _ (List.mem_singleton_self _)⟩))

/-- **Both input targets are segment 0's values** on the starts built from the committed records:
the middle and input openings hold on their boundary table, the routed checkpoint claims hold,
and neither selector is 1. The GKR gives the first premise, the opening stage the second, and a
GKR challenge misses selector 1 except with probability $1/q$. -/
theorem CheckedSplit.input_eq_of_routed {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) (outputs : NativeOutputs keccak)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (middle : split.middle.Holds (boundaryTable (gkrShape keccak) (g.checkpointStates base)))
    (inputs : claims.inputs.Holds (boundaryTable (gkrShape keccak) (g.checkpointStates base)))
    (holds : RoutedCheckpointsHold g
      (routedOf split.targets outputs (checkedOpenings keccak claims split)))
    (middleSelector : openingSelector keccak (boundaryPoint split.middle) ≠ 1)
    (inputSelector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1) :
    split.targets.middle.input =
        segmentValue keccak base (boundaryPoint split.middle) 0 ∧
      split.targets.inputs.input = segmentValue keccak base (boundaryPoint claims.inputs) 0 := by
  have opened := checkedCheckpoints_of_routed split outputs g base nonempty holds
  have seg0 (p) :
      segmentValue keccak (g.checkpointStates base) p 0 = segmentValue keccak base p 0 := by
    unfold segmentValue segmentValueAt
    simp only [CornerRecords.checkpointStates_of_ne_one g base _ zero_ne_one]
  exact ⟨(split.middle_input_eq_opened _ middle opened middleSelector).trans (seg0 _),
    (split.inputs_input_eq_opened _ inputs opened inputSelector).trans (seg0 _)⟩

/-- **A boundary opening at the affine value holds.** If the opening's value is $(1 + s) A + s B$
for the two segments' values $A$, $B$ at its point, it holds on the boundary table of `start`.
This is the converse of `boundaryOpening_affine`. -/
theorem boundaryOpening_holds_of_affine (start : States)
    (o : Opening F128 ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6))
    (affine : o.value = (1 + openingSelector keccak (boundaryPoint o)) *
        segmentValue keccak start (boundaryPoint o) 0 +
      openingSelector keccak (boundaryPoint o) * segmentValue keccak start (boundaryPoint o) 1) :
    o.Holds (boundaryTable (gkrShape keccak) start) := by
  have hsl := gkrShape_slotLog keccak
  have hn : (gkrShape keccak).nLog = keccak.instanceLog := rfl
  unfold Opening.Holds
  rw [affine]
  conv_rhs => rw [← boundary_point_split keccak o.point]
  rw [boundaryTable_eval_affine]
  have hbit : (fun k : Fin 6 => o.point (Fin.natAdd _ k)) =
      (openingPointOf keccak (boundaryPoint o)).bit :=
    funext fun k => congrArg o.point (Fin.ext (by simp [hsl]; omega))
  rw [hbit]
  rfl

/-- **The boundary openings hold on the starts built from the committed records**, given that
the routed checkpoint claims hold and each input target is segment 0's value of `base` at its
opening. The split checks then make each opening's value its affine value.

Why each premise: `holds` is what the opening stage certifies. `middleInput` and `inputsInput`
are what the RAM equations must give: each input target is the value of the committed input
words, laid out as segment 0 of `base`. No module proves them. -/
theorem CheckedSplit.boundaryHolds_of_routed {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) (outputs : NativeOutputs keccak)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (holds : RoutedCheckpointsHold g
      (routedOf split.targets outputs (checkedOpenings keccak claims split)))
    (middleInput : split.targets.middle.input =
      segmentValue keccak base (boundaryPoint split.middle) 0)
    (inputsInput : split.targets.inputs.input =
      segmentValue keccak base (boundaryPoint claims.inputs) 0) :
    claims.BoundaryHolds (g.checkpointStates base) := by
  have opened := checkedCheckpoints_of_routed split outputs g base nonempty holds
  have seg0 (p) :
      segmentValue keccak (g.checkpointStates base) p 0 = segmentValue keccak base p 0 := by
    unfold segmentValue segmentValueAt
    simp only [CornerRecords.checkpointStates_of_ne_one g base _ zero_ne_one]
  refine ⟨fun middle mem => ?_, ?_⟩
  · obtain rfl : middle = split.middle := Option.some_inj.1 (mem.symm.trans split.middle_eq)
    refine boundaryOpening_holds_of_affine _ _ ?_
    rw [seg0, ← middleInput, ← opened.middle]
    exact split.middle_split
  · refine boundaryOpening_holds_of_affine _ _ ?_
    rw [seg0, ← inputsInput, ← opened.inputs]
    exact split.inputs_split

end BinaryJoltQed.Piop.Keccak.Link
