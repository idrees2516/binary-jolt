import BinaryJoltQed.Spec.Full.Defs.Placement.SamplerWork
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PrimeChoice

/-!
# The shape of the prime source that the planner chooses

`PrimeSource::choose` builds the prime source of a row cap `r_max` from the defect bound `D`.
When the published Proth prime `q0(r_max)` has more than `D` bits, the source is that prime.
Otherwise it is the best of the five published intervals, and the planner records with it the
projection grind that `D` and the interval's prime-count floor require. The verifier does not
read a grind from the proof: admission runs the planner on the capacity header and replays the
plan's recorded grind. So the recorded grind is the one that the defect bound gives.

## Main results

* `sampledChoice_shape`: a sampled choice is one of the published intervals of its row, with the
  projection grind of that interval at the defect bound.
* `chooseSource_admitted`: the chosen source passes admission's shape check at the row cap, and
  a sampled source records the projection grind of its row and column at the defect bound.
* `chooseSource_rMax`: the chosen source records the row cap.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open _root_.BinaryJoltQed.Full (fixedPrime fixedPrime_isSome)
open Piop.Integer (intervalEighths modulusHighAt modulusLowAt projectionGrindBitsAt)

/-- The sampled source of interval `choice` at row `rank` under the defect bound `D`, as
`PrimeSource::choose` builds it.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
def intervalSource (D : ℕ) (rank : Fin 12) (choice : Fin 5) :
    _root_.BinaryJoltQed.Full.PrimeSource :=
  .sampled (rank.val + 1) (intervalEighths choice) (modulusLowAt rank choice) (modulusHighAt rank)
    (projectionGrindBitsAt D rank choice)

/-- The row and the column of an interval source are its row and its interval. -/
theorem intervalSource_row_column (D : ℕ) (rank : Fin 12) (choice : Fin 5) :
    (intervalSource D rank choice).row = rank ∧
      (intervalSource D rank choice).column = choice := by
  refine ⟨Fin.ext ?_, ?_⟩
  · simp only [intervalSource, _root_.BinaryJoltQed.Full.PrimeSource.row,
      _root_.BinaryJoltQed.Full.PrimeSource.rMax, Nat.add_sub_cancel]
    omega
  · simp only [intervalSource, _root_.BinaryJoltQed.Full.PrimeSource.column]
    revert choice
    decide

private theorem foldlM_some_invariant {α β : Type} (P : β → Prop)
    (f : β → α → Option β) :
    ∀ (l : List α), (∀ b a b', P b → f b a = some b' → P b') →
      ∀ b r, P b → l.foldlM f b = some r → P r
  | [], _, b, r, hb, h => by
    cases h
    exact hb
  | x :: l, step, b, r, hb, h => by
    simp only [List.foldlM_cons] at h
    cases hfx : f b x with
    | none => simp [hfx] at h
    | some b' =>
      rw [hfx] at h
      exact foldlM_some_invariant P f l step b' r (step b x b' hb hfx) h

/-- **A sampled choice is a published interval of its row.** Each kept candidate of the loop over
the five intervals is the interval source at the defect bound, so the kept one is.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
theorem sampledChoice_shape {D : ℕ} {rank : Fin 12} {joint outer inner : ℕ}
    {source : _root_.BinaryJoltQed.Full.PrimeSource} {work : ℚ≥0}
    (h : sampledChoice D rank joint outer inner = some (source, work)) :
    ∃ choice, source = intervalSource D rank choice := by
  let P : Option (ℚ≥0 × _root_.BinaryJoltQed.Full.PrimeSource) → Prop :=
    fun best => ∀ kept, best = some kept → ∃ choice, kept.2 = intervalSource D rank choice
  unfold sampledChoice at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨best, hfold, hbest⟩ := h
  have inv := foldlM_some_invariant P _ (List.finRange 5) ?_ none best (by simp [P]) hfold
  · obtain ⟨kept, rfl, hkept⟩ := Option.map_eq_some_iff.mp hbest
    obtain ⟨choice, hc⟩ := inv kept rfl
    refine ⟨choice, ?_⟩
    rw [← hc]
    exact (congrArg Prod.fst hkept).symm
  · intro b choice b' hb hstep kept hk
    simp only [guard] at hstep
    split at hstep
    · simp only [Option.pure_def, Option.bind_some, Option.some.injEq] at hstep
      subst hstep
      rcases b with _ | ⟨least, kept0⟩
      · dsimp only at hk
        cases hk
        exact ⟨choice, rfl⟩
      · dsimp only at hk
        split_ifs at hk <;> cases hk <;> first | exact ⟨choice, rfl⟩ | exact hb _ rfl
    · simp at hstep

/-- **The chosen source passes admission's shape check at the row cap**: the fixed prime of the
row when `D` is below its bit length, and otherwise a published interval of the row.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
theorem chooseSource_admitted {D rMax joint outer inner : ℕ}
    {source : _root_.BinaryJoltQed.Full.PrimeSource} {work : ℚ≥0}
    (h : chooseSource D rMax joint outer inner = some (source, work)) :
    source.admitted D rMax = true ∧
      ∀ r eighths low high grind, source = .sampled r eighths low high grind →
        grind = projectionGrindBitsAt D source.row source.column := by
  unfold chooseSource at h
  rcases hq : fixedPrime rMax with _ | ⟨q0, witness⟩
  · rw [hq] at h
    cases h
  · rw [hq] at h
    obtain ⟨one_le, -⟩ := fixedPrime_isSome (r := rMax) (by rw [hq]; rfl)
    simp only at h
    by_cases small : D < Nat.log2 q0
    · simp only [small, ↓reduceIte] at h
      cases h
      refine ⟨?_, fun _ _ _ _ _ hs => by cases hs⟩
      simp [_root_.BinaryJoltQed.Full.PrimeSource.admitted, hq, small]
    · simp only [small, ↓reduceIte] at h
      by_cases hr : rMax - 1 < 12
      · simp only [hr, ↓reduceDIte] at h
        obtain ⟨choice, rfl⟩ := sampledChoice_shape h
        obtain ⟨hRow, hColumn⟩ := intervalSource_row_column D ⟨rMax - 1, hr⟩ choice
        refine ⟨?_, fun _ _ _ _ grind hs => ?_⟩
        · have hEighths : ∀ c, [2, 3, 4, 5, 6].contains (intervalEighths c) = true := by decide
          have hTop : rMax - 1 + 1 = rMax := by omega
          simp only [_root_.BinaryJoltQed.Full.PrimeSource.admitted, intervalSource, hq,
            hTop, hEighths, modulusLowAt, modulusHighAt, beq_self_eq_true,
            Bool.and_true, Bool.true_and, decide_eq_true_eq]
          omega
        · rw [hRow, hColumn]
          simp only [intervalSource, _root_.BinaryJoltQed.Full.PrimeSource.sampled.injEq] at hs
          exact hs.2.2.2.2.symm
      · simp only [hr, ↓reduceDIte] at h
        cases h

/-- **The chosen source records the row cap.** -/
theorem chooseSource_rMax {D rMax joint outer inner : ℕ}
    {source : _root_.BinaryJoltQed.Full.PrimeSource} {work : ℚ≥0}
    (h : chooseSource D rMax joint outer inner = some (source, work)) :
    source.rMax = rMax := by
  have hAdmitted := (chooseSource_admitted h).1
  revert hAdmitted
  unfold _root_.BinaryJoltQed.Full.PrimeSource.admitted
  rcases fixedPrime rMax with _ | ⟨q0, witness⟩ <;>
    rcases source with ⟨r, q, w⟩ | ⟨r, eighths, low, high, grind⟩ <;>
    simp (config := { contextual := true }) [_root_.BinaryJoltQed.Full.PrimeSource.rMax]

end BinaryJoltQed.Spec.Full.Epoch1
