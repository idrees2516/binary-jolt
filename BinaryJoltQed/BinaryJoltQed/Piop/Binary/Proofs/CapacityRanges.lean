import BinaryJoltQed.Spec.Full.Defs.Placement

/-!
# The capacity ranges as consecutive ranges

A capacity splits into spans of power-of-two sizes, widest first (`Full.capacitySpans`). The
ranges of these spans lie end to end from rank zero (`Full.capacityRanges`). This module states
that as a recursion, `consecutiveRanges`, which proofs about the spans can induct on. It also
bounds each range inside the interval that all the ranges cover.

## Main definitions

* `consecutiveRanges`: ranges of the given exponents, end to end from a start.

## Main statements

* `capacityRanges_eq_consecutiveRanges`: the capacity ranges are consecutive from zero.
* `consecutiveRanges_bounds`: each range lies between the start and the total end.
-/

namespace BinaryJoltQed.Piop.Binary

/-- **Consecutive ranges.** Ranges of sizes `2 ^ e` for the exponents `es` in order, end to end
from `start`. Each range is the pair of its start and its exponent.
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
def consecutiveRanges (start : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | e :: es => (start, e) :: consecutiveRanges (start + 2 ^ e) es

/-- **The capacity ranges are consecutive from zero.** The fold that defines
`Full.capacityRanges` lists the spans of `Full.capacitySpans` end to end from rank zero. -/
theorem capacityRanges_eq_consecutiveRanges (count : ℕ) :
    Full.capacityRanges count = consecutiveRanges 0 (Full.capacitySpans count) := by
  have fold (es : List ℕ) (start : ℕ) (acc : List (ℕ × ℕ)) :
      (es.foldl (fun state e => (state.1 + 2 ^ e, state.2 ++ [(state.1, e)]))
        (start, acc)).2 = acc ++ consecutiveRanges start es := by
    induction es generalizing start acc with
    | nil => simp [consecutiveRanges]
    | cons e es ih => simp [consecutiveRanges, ih]
  exact fold _ 0 []

/-- **Each consecutive range lies in the covered interval.** A range of
`consecutiveRanges start es` starts at or after `start`. It ends at or before `start` plus the
total size of all the ranges. -/
theorem consecutiveRanges_bounds (es : List ℕ) (start : ℕ) :
    ∀ r ∈ consecutiveRanges start es,
      start ≤ r.1 ∧ r.1 + 2 ^ r.2 ≤ start + (es.map (2 ^ ·)).sum := by
  induction es generalizing start with
  | nil => simp [consecutiveRanges]
  | cons e es ih =>
    rw [consecutiveRanges, List.map_cons, List.sum_cons, ← Nat.add_assoc, List.forall_mem_cons]
    exact ⟨⟨le_rfl, Nat.le_add_right _ _⟩, fun r hr =>
      ⟨le_trans (Nat.le_add_right _ _) (ih (start + 2 ^ e) r hr).1, (ih (start + 2 ^ e) r hr).2⟩⟩

end BinaryJoltQed.Piop.Binary
