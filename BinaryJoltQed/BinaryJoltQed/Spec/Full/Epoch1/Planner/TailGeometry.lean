import BinaryJoltQed.Spec.Full.Epoch1.Planner.TailCounts

/-!
# The geometry failure of a priced row chain

Rust prices a row chain in `Suffix::of_rows`. That function first builds the chain's levels. It
fails with `PlanError::ScheduleGeometry` when the chain is empty or when a level before the last
has no continuation. The model's `tailCosts` reads `chainOf`, which has no failure case.

This module models the failure case in `suffixLevels`. It proves that `suffixLevels` succeeds
with `chainOf` whenever `terminalColumnLog` succeeds. The planner's select loop aborts before it
prices a chain whose `terminalColumnLog` fails, in `candidateScore`. So `tailCosts` is read only
where Rust's geometry succeeds and agrees with it.

## Main definitions

* `suffixLevels`: the levels that `Suffix::of_rows` builds, or `none` on its geometry error.
* `checkedTailCosts`: the counts of a row chain with that failure case.

## Main results

* `suffixLevels_eq_chainOf`: a successful build gives `chainOf`.
* `suffixLevels_of_terminalColumnLog`: the build succeeds where `terminalColumnLog` does.
* `checkedTailCosts_of_candidateScore`: a candidate that the loop does not abort has the
  unchecked counts.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **The levels that `Suffix::of_rows` builds.** The first level has `2^n` bits. A level before
the last needs a continuation: its row exponent is at least 8 and below its bit exponent. The
next level then has `n - r + 7` bits. The function is `none` for the empty chain and for a
missing continuation. Rust reports both as `PlanError::ScheduleGeometry`.

Rust also fails when the chain has more levels than `Rows::CAPACITY`. A `Rows` value never holds
more, so the model has no such case.

Read `suffixLevels n rows`. `rows` lists the row exponents, first level first.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::of_rows`,
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level::continuation` -/
def suffixLevels : ℕ → List ℕ → Option (List _root_.BinaryJoltQed.Full.JointLevel)
  | _, [] => none
  | n, [r] => some [⟨n, r, true⟩]
  | n, r :: s :: rest =>
    if 8 ≤ r ∧ r < n then (suffixLevels (n - r + 7) (s :: rest)).map (⟨n, r, false⟩ :: ·)
    else none

/-- **A successful build gives the chain of `chainOf`.** -/
theorem suffixLevels_eq_chainOf :
    ∀ {n : ℕ} {rows : List ℕ} {levels : List _root_.BinaryJoltQed.Full.JointLevel},
      suffixLevels n rows = some levels → levels = chainOf n rows
  | _, [], _, h => by simp [suffixLevels] at h
  | n, [r], levels, h => by
    simp only [suffixLevels, Option.some.injEq] at h
    simp [← h, chainOf]
  | n, r :: s :: rest, levels, h => by
    unfold suffixLevels at h
    split_ifs at h with hr
    obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [suffixLevels_eq_chainOf htail]
    simp [chainOf]

/-- **The build succeeds where `terminalColumnLog` succeeds.** Both need a nonempty chain and a
continuation at every level before the last. `terminalColumnLog` also needs the last row to fit
the bits. -/
theorem suffixLevels_of_terminalColumnLog :
    ∀ {n : ℕ} {rows : List ℕ}, (terminalColumnLog n rows).isSome = true →
      suffixLevels n rows = some (chainOf n rows)
  | _, [], h => by simp [terminalColumnLog] at h
  | n, [r], _ => by simp [suffixLevels, chainOf]
  | n, r :: s :: rest, h => by
    unfold terminalColumnLog at h
    split_ifs at h with hr
    · simp only [suffixLevels, hr, and_self, ↓reduceIte, suffixLevels_of_terminalColumnLog h]
      simp [chainOf]
    · simp at h

/-- **The counts of a row chain with Rust's geometry failure.** They are `tailCosts` where the
build succeeds, and `none` on the geometry error.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::of_rows`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::price` -/
def checkedTailCosts (n : ℕ) (rows : List ℕ) : Option TailCosts :=
  (suffixLevels n rows).map fun _ => tailCosts n rows

/-- **The select loop reads the counts only where the build succeeds.** Suppose the loop does
not abort at a candidate. Then `terminalColumnLog` succeeds there, so the checked counts are the
unchecked ones.

Read `checkedTailCosts_of_candidateScore h`. `h` says the candidate does not abort the plan. -/
theorem checkedTailCosts_of_candidateScore {parts : PlannerParts} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {rows : List ℕ}
    (h : candidateScore parts xbigint req rMax rows ≠ none) :
    checkedTailCosts req.logN rows = some (tailCosts req.logN rows) := by
  have hsome : (terminalColumnLog req.logN rows).isSome = true := by
    by_contra hnone
    apply h
    simp [candidateScore, Option.not_isSome_iff_eq_none.mp hnone]
  simp [checkedTailCosts, suffixLevels_of_terminalColumnLog hsome]

end BinaryJoltQed.Spec.Full.Epoch1
