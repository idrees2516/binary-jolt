import BinaryJoltQed.Piop.Keccak.Link.Proofs.Split
import BinaryJoltQed.Piop.Keccak.Proofs.Opening.Summands

/-!
# A GKR boundary opening is affine in its segment selector

The GKR's boundary table holds the start of each of the two segments, lane by lane and bit by
bit. Its slot coordinates are 5 lane coordinates and one segment coordinate $s$. An opening of
the table at a point therefore splits into the two segment values $A$ and $B$ at the other
coordinates:
$$v = (1 + s) A + s B.$$
This is the first premise of `splitHolds_input_eq`. This module proves it from `boundary_eval`
and the slot interpolation `slotEval`.

## Main definitions

* `instancePart`: the instance coordinates of a boundary point.
* `segmentValueAt`, `segmentValue`: the value of one segment's starts at a point.

## Main statements

* `boundaryTable_eval_affine`: the boundary table's evaluation is affine in the selector.
* `boundaryOpening_affine`: a boundary opening that holds has value $(1 + s) A + s B$.
* `CheckedSplit.middle_input_eq_segment`, `CheckedSplit.inputs_input_eq_segment`: the split
  lemmas with the first premise discharged.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (States Opening boundaryTable eqAt bitValue position boundary_eval)

open private slotIndex from BinaryJoltQed.Piop.Keccak.Proofs.Opening.Summands

/-- The instance coordinates of a boundary point: its first `instanceLog` coordinates. -/
def instancePart (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128) :
    Fin keccak.instanceLog → F128 :=
  fun i => point ⟨i.val, by omega⟩

/-- **The value of segment `m`'s starts at a point.** It sums over the 64 bits, the 25 lanes
and the instances. Each start bit is weighted by the equality factors of the bit, lane and
instance coordinates. Read this as the multilinear extension of segment `m`'s start states. -/
def segmentValueAt {n : ℕ} (start : States) (inst : Fin n → F128) (lane : Fin 5 → F128)
    (bit : Fin 6 → F128) (m : ℕ) : F128 :=
  ∑ z : Fin 64, eqAt bit z.val * ∑ l : Fin 25, eqAt lane l.val *
    ∑ i : Fin (2 ^ n), eqAt inst i.val * bitValue (start i m (position l z))

/-- **The value of segment `m`'s starts at a boundary point**: `segmentValueAt` at the point's
instance, lane and bit coordinates. Segment 0 gives $A$ and segment 1 gives $B$. -/
def segmentValue (keccak : KeccakShape) (start : States)
    (point : Fin (keccak.instanceLog + 12) → F128) (m : ℕ) : F128 :=
  segmentValueAt start (instancePart keccak point) (openingPointOf keccak point).lane
    (openingPointOf keccak point).bit m

/-- The GKR's segment exponent is 1: depth 12 gives two segments. -/
theorem gkrShape_segLog (keccak : KeccakShape) : (gkrShape keccak).segLog = 1 := by
  have := gkrShape_slotLog keccak
  simp only [Piop.Keccak.Shape.slotLog] at this
  omega

/-- The GKR has two segments. -/
theorem gkrShape_segments (keccak : KeccakShape) : (gkrShape keccak).segments = 2 := by
  show 24 / 12 = 2
  norm_num

/-- The equality factor of a one-coordinate point at 0 is $1 - y$, and at 1 it is $y$. -/
theorem eqAt_single {k : ℕ} (hk : k = 1) (y : Fin k → F128) :
    eqAt y 0 = 1 - y ⟨0, by omega⟩ ∧ eqAt y 1 = y ⟨0, by omega⟩ := by
  subst hk
  simp [eqAt]

/-- A slot point's equality factor at slot `l + 32 m` splits into its lane factor at `l` and its
segment factor at `m`. -/
theorem eqAt_slot {k : ℕ} (lane : Fin 5 → F128) (seg : Fin k → F128) (l : Fin 25) (m : ℕ) :
    eqAt (Fin.append lane seg) (l.val + 32 * m) = eqAt lane l.val * eqAt seg m := by
  rw [show (32 : ℕ) * m = 2 ^ 5 * m by norm_num]
  exact Piop.Keccak.eqAt_append _ _ (by omega : l.val < 2 ^ 5) m

/-- **The boundary table's evaluation is affine in the segment selector.** At the point
`(p, (lane, seg), r)` of instance, slot and bit coordinates, the evaluation is
$(1 + s) A + s B$. Here $s$ is the one segment coordinate, and $A$, $B$ are the two segments'
values at `(p, lane, r)`. In characteristic two, $1 + s = 1 - s$. -/
theorem boundaryTable_eval_affine (keccak : KeccakShape) (start : States)
    (p : Fin (gkrShape keccak).nLog → F128) (lane : Fin 5 → F128)
    (seg : Fin (gkrShape keccak).segLog → F128) (r : Fin 6 → F128) :
    (∑ b : Fin (2 ^ ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6)),
      eqAt (Fin.append (Fin.append p (Fin.append lane seg)) r) b.val *
        bitValue (boundaryTable (gkrShape keccak) start b)) =
      (1 + seg ⟨0, by rw [gkrShape_segLog]; omega⟩) * segmentValueAt start p lane r 0 +
        seg ⟨0, by rw [gkrShape_segLog]; omega⟩ * segmentValueAt start p lane r 1 := by
  obtain ⟨h0, h1⟩ := eqAt_single (gkrShape_segLog keccak) seg
  rw [boundary_eval]
  unfold Piop.Keccak.boundarySlice Piop.Keccak.slotEval segmentValueAt
  simp only [slotIndex]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun m => ∑ l : Fin 25,
      eqAt (Fin.append lane seg) (l.val + 32 * m) *
        ∑ i : Fin (2 ^ (gkrShape keccak).nLog), eqAt p i.val *
          bitValue (start i m (position l z))), gkrShape_segments]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eqAt_slot, h0, h1,
    CharTwo.sub_eq_add, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A point of the boundary table's variables, split into its instance, lane, segment and bit
coordinates. -/
theorem boundary_point_split (keccak : KeccakShape)
    (q : Fin ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6) → F128) :
    Fin.append (Fin.append (fun i => q (Fin.castAdd 6 (Fin.castAdd _ i)))
      (Fin.append (fun j => q (Fin.castAdd 6 (Fin.natAdd (gkrShape keccak).nLog
          (Fin.castAdd (gkrShape keccak).segLog j))))
        (fun j => q (Fin.castAdd 6 (Fin.natAdd (gkrShape keccak).nLog (Fin.natAdd 5 j))))))
      (fun k => q (Fin.natAdd _ k)) = q := by
  funext x
  refine Fin.addCases (fun y => ?_) (fun k => ?_) x
  · rw [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) y
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · rw [Fin.append_left]
      · rw [Fin.append_right]
  · rw [Fin.append_right]

/-- **A boundary opening that holds is affine in its selector.** Suppose the opening holds on
the GKR's boundary table of the starts `start`. Then its value is $(1 + s) A + s B$. Here $s$ is
the opening's segment selector, and $A$, $B$ are the two segments' values at its point. This is
the first premise of `splitHolds_input_eq`. -/
theorem boundaryOpening_affine (keccak : KeccakShape) (start : States)
    (o : Opening F128 ((gkrShape keccak).nLog + (gkrShape keccak).slotLog + 6))
    (holds : o.Holds (boundaryTable (gkrShape keccak) start)) :
    o.value = (1 + openingSelector keccak (boundaryPoint o)) *
        segmentValue keccak start (boundaryPoint o) 0 +
      openingSelector keccak (boundaryPoint o) * segmentValue keccak start (boundaryPoint o) 1 := by
  have hsl := gkrShape_slotLog keccak
  have hn : (gkrShape keccak).nLog = keccak.instanceLog := rfl
  rw [holds]
  conv_lhs => rw [← boundary_point_split keccak o.point]
  rw [boundaryTable_eval_affine]
  have hbit : (fun k : Fin 6 => o.point (Fin.natAdd _ k)) =
      (openingPointOf keccak (boundaryPoint o)).bit :=
    funext fun k => congrArg o.point (Fin.ext (by simp [hsl]; omega))
  rw [hbit]
  rfl

/-- **The middle split fixes the middle input target to segment 0's value.** Suppose the middle
opening holds on the boundary table of `start`. Suppose the checkpoint side equals segment 1's
value, and the selector is not 1. Then the middle input target is segment 0's value. -/
theorem CheckedSplit.middle_input_eq_segment {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (start : States) (holds : split.middle.Holds (boundaryTable (gkrShape keccak) start))
    (checkpoint : splitCheckpoint keccak (openingPointOf keccak (boundaryPoint split.middle))
      split.targets.middle = segmentValue keccak start (boundaryPoint split.middle) 1)
    (selector : openingSelector keccak (boundaryPoint split.middle) ≠ 1) :
    split.targets.middle.input = segmentValue keccak start (boundaryPoint split.middle) 0 :=
  split.middle_input_eq _ _ (boundaryOpening_affine keccak start _ holds) checkpoint selector

/-- **The input split fixes the input target to segment 0's value**, under the premises of
`CheckedSplit.middle_input_eq_segment` for the input opening. -/
theorem CheckedSplit.inputs_input_eq_segment {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (start : States) (holds : claims.inputs.Holds (boundaryTable (gkrShape keccak) start))
    (checkpoint : splitCheckpoint keccak (openingPointOf keccak (boundaryPoint claims.inputs))
      split.targets.inputs = segmentValue keccak start (boundaryPoint claims.inputs) 1)
    (selector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1) :
    split.targets.inputs.input = segmentValue keccak start (boundaryPoint claims.inputs) 0 :=
  split.inputs_input_eq _ _ (boundaryOpening_affine keccak start _ holds) checkpoint selector

end BinaryJoltQed.Piop.Keccak.Link
