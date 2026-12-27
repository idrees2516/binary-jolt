import BinaryJoltQed.Piop.Keccak.Link.Split

/-!
# What the boundary split check gives the RAM gathers

A boundary opening's value is affine in its segment selector $s$. Write $A$ and $B$ for the
values with the selector at 0 and at 1: the first segment's value and the second's. Then the
opening holds exactly when its value is $(1 + s) A + s B$.

Suppose the checkpoint tables authenticate the checkpoint side, so it equals $B$. Then Rust's
split check gives $(1 + s)(\mathit{input} - A) = 0$. So if $s \ne 1$, the input target is $A$.
The converse direction needs no condition: target $A$ and checkpoint side $B$ pass the check.

Each opening has its own selector. The middle and the input openings read different
coordinates. So the conclusion for one opening assumes $s \ne 1$ for that opening's selector.

The RAM gathers' input endpoint then reads the target plus its constants. These constants
include the short partition's padding constants, as `inputConstants` defines them. So the
endpoint equation is: $A$ plus the constants equals the records' input port words.

This module does not bound the two events $s = 1$. Each selector is a GKR challenge coordinate.
The prover sends the split values after the GKR draws it. A caller must bound each event.

## Main statements

* `one_add_ne_zero`: in characteristic two, $1 + s \ne 0$ unless $s = 1$.
* `splitHolds_input_eq`: the split check fixes the input target.
* `CheckedSplit.middle_input_eq`, `CheckedSplit.inputs_input_eq`: the same for both openings.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)

/-- In characteristic two, $1 + s$ vanishes only at $s = 1$. -/
theorem one_add_ne_zero {s : F128} (hs : s ≠ 1) : 1 + s ≠ 0 := fun h =>
  hs (by linear_combination h - CharTwo.add_self_eq_zero (1 : F128))

/-- **The split check fixes the input target.** Suppose the opening's value is
$(1 + s) A + s B$, with $A$ and $B$ its segment values. Suppose the checkpoint side equals $B$.
If the split check passes and $s \ne 1$, the input target is $A$.

The first premise is what the GKR opening says, as its value is affine in the selector. The
second is what the checkpoint tables authenticate. The third is the check itself. -/
theorem splitHolds_input_eq (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128)
    (value : F128) (targets : BoundaryTargets keccak) (first second : F128)
    (opening : value = (1 + openingSelector keccak point) * first +
      openingSelector keccak point * second)
    (checkpoint : splitCheckpoint keccak (openingPointOf keccak point) targets = second)
    (holds : SplitHolds keccak point value targets)
    (selector : openingSelector keccak point ≠ 1) :
    targets.input = first := by
  unfold SplitHolds at holds
  rw [checkpoint] at holds
  have h : (1 + openingSelector keccak point) * (targets.input - first) = 0 := by
    linear_combination opening - holds
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (one_add_ne_zero selector))

/-- **The middle split fixes the middle input target**, under the premises of
`splitHolds_input_eq` for the middle opening. -/
theorem CheckedSplit.middle_input_eq {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (first second : F128)
    (opening : split.middle.value = (1 + openingSelector keccak (boundaryPoint split.middle)) *
      first + openingSelector keccak (boundaryPoint split.middle) * second)
    (checkpoint : splitCheckpoint keccak (openingPointOf keccak (boundaryPoint split.middle))
      split.targets.middle = second)
    (selector : openingSelector keccak (boundaryPoint split.middle) ≠ 1) :
    split.targets.middle.input = first :=
  splitHolds_input_eq keccak _ _ _ first second opening checkpoint split.middle_split selector

/-- **The input split fixes the input target**, under the premises of `splitHolds_input_eq` for
the input opening. -/
theorem CheckedSplit.inputs_input_eq {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (first second : F128)
    (opening : claims.inputs.value =
      (1 + openingSelector keccak (boundaryPoint claims.inputs)) * first +
        openingSelector keccak (boundaryPoint claims.inputs) * second)
    (checkpoint : splitCheckpoint keccak (openingPointOf keccak (boundaryPoint claims.inputs))
      split.targets.inputs = second)
    (selector : openingSelector keccak (boundaryPoint claims.inputs) ≠ 1) :
    split.targets.inputs.input = first :=
  splitHolds_input_eq keccak _ _ _ first second opening checkpoint split.inputs_split selector

end BinaryJoltQed.Piop.Keccak.Link
