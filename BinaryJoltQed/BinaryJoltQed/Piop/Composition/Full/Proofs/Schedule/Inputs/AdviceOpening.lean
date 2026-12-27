import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.AdviceOpening

/-!
# The advice schedule is present

The advice opening's draws come from the public trace schedule of set 3 at the advice table's
row exponent. This file proves that the lookup succeeds for every shape with advice. The word
exponent lies in 5 through 22 (`Full.AdviceShape.logWordsBounded`), so the row exponent lies in
3 through 20, inside the table's range of 1 through 32.

## Main results

* `Shape.adviceSchedule_isSome`: a shape with advice has an advice schedule.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Verifier.Whir (publicTrace)
open _root_.BinaryJoltQed.Full (minAdviceLogWords maxAdviceLogWords)

/-- **A shape with advice has an advice schedule.** So the ledger's advice opening has the draws
of that schedule.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::schedule` -/
theorem Shape.adviceSchedule_isSome (s : Shape) (h : s.advice.isSome = true) :
    s.adviceSchedule.isSome = true := by
  obtain ⟨advice, ha⟩ := Option.isSome_iff_exists.mp h
  have low : minAdviceLogWords ≤ advice.logWords := le_max_left _ _
  have high : advice.logWords ≤ maxAdviceLogWords := advice.logWordsBounded
  simp only [minAdviceLogWords, maxAdviceLogWords] at low high
  simp only [Shape.adviceSchedule, ha, Option.bind_some]
  rw [publicTrace, dite_eq_left ⟨by decide, by decide,
    show 1 ≤ advice.logWords - logRowWords by simp only [logRowWords]; omega,
    show advice.logWords - logRowWords ≤ 32 by simp only [logRowWords]; omega⟩]
  rfl

end BinaryJoltQed.Spec.Full.Epoch1
