import BinaryJoltQed.Piop.Chains.Defs.Tick

/-!
# The batched summand of a shared tick

The batched summand sums to the combined claim, evaluates at the final point to the value the
terminal check expects, and respects the tick's degree schedule. With constant degrees, the
schedule is Rust's.

## Main statements

* `tickPolynomial_cubeSum`, `tickPolynomial_eval`, `tickPolynomial_degreeOf_le`.
* `tickSchedule_eq_of_constant`: with constant degrees, the schedule is Rust's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### The batched summand -/

/-- The head embedding evaluates at the head of the point. -/
private theorem eval_headEmbed {n total : ℕ} (fits : n ≤ total) (point : Fin total → F128)
    (P : MvPolynomial (Fin n) F128) :
    MvPolynomial.eval point (headEmbed fits P) = MvPolynomial.eval (headPoint n fits point) P := by
  rw [headEmbed, eval_rename]
  rfl

/-- The tail selector evaluates to the tail scale. -/
private theorem eval_tailSelector {total : ℕ} (n : ℕ) (point : Fin total → F128) :
    MvPolynomial.eval point (tailSelector total n) = tailScale n point := by
  simp only [tailSelector, tailScale, map_prod, map_sub, map_one, eval_X]

/-- The cube sum is additive. -/
private theorem cubeSum_add {n : ℕ} (P Q : MvPolynomial (Fin n) F128) :
    cubeSum (P + Q) = cubeSum P + cubeSum Q := by
  simp only [cubeSum, map_add, Finset.sum_add_distrib]

/-- The cube sum commutes with a constant factor. -/
private theorem cubeSum_C_mul {n : ℕ} (a : F128) (P : MvPolynomial (Fin n) F128) :
    cubeSum (C a * P) = a * cubeSum P := by
  simp only [cubeSum, map_mul, eval_C, Finset.mul_sum]

/-- On the cube, only the vertices that are zero after the first `n` coordinates contribute to a
padded summand, and there it is the summand itself. -/
private theorem headSum {n total : ℕ} (fits : n ≤ total) (P : MvPolynomial (Fin n) F128) :
    cubeSum (tailSelector total n * headEmbed fits P) = cubeSum P := by
  let pad (w : Fin n → Fin 2) (i : Fin total) : Fin 2 :=
    if h : (i : ℕ) < n then w ⟨i, h⟩ else 0
  have recover (w : Fin n → Fin 2) (j : Fin n) : pad w (Fin.castLE fits j) = w j := by
    simp [pad]
  have inj : Function.Injective pad := by
    intro w w' h
    funext j
    rw [← recover w j, h, recover]
  unfold cubeSum
  symm
  refine Fintype.sum_of_injective pad inj _ _ ?_ ?_
  · intro x outside
    have existsOne : ∃ i : Fin total, n ≤ (i : ℕ) ∧ x i = 1 := by
      by_contra! noOne
      apply outside
      refine ⟨fun j => x (Fin.castLE fits j), ?_⟩
      funext i
      unfold pad
      split
      · rfl
      · rename_i hi
        have hx := noOne i (Nat.le_of_not_lt hi)
        omega
    obtain ⟨i, hi, hx⟩ := existsOne
    have zero : tailScale n ((![0, 1] : Fin 2 → F128) ∘ x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (by simp [hx])
    rw [map_mul, eval_tailSelector, zero, zero_mul]
  · intro w
    have one : tailScale n ((![0, 1] : Fin 2 → F128) ∘ pad w) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp [pad, Nat.not_lt.mpr (Finset.mem_filter.mp hi).2]
    have head : headPoint n fits ((![0, 1] : Fin 2 → F128) ∘ pad w) = ![0, 1] ∘ w := by
      funext j
      exact congrArg (![0, 1] : Fin 2 → F128) (recover w j)
    rw [map_mul, eval_tailSelector, eval_headEmbed, one, one_mul, head]

/-- Each tail coordinate contributes at most one to its own degree and zero elsewhere. -/
private theorem tailSelectorDegree {total : ℕ} (n : ℕ) (i : Fin total) :
    (tailSelector total n).degreeOf i ≤ if n ≤ (i : ℕ) then 1 else 0 := by
  unfold tailSelector
  refine (degreeOf_prod_le ..).trans ?_
  refine (Finset.sum_le_sum fun j _ => degreeOf_sub_le i (1 : MvPolynomial (Fin total) F128)
    (MvPolynomial.X j)).trans ?_
  simp [degreeOf_X]

/-- A padded summand has its own degrees on the first `n` variables and degree at most one after
them. -/
private theorem headPaddedDegree {n total : ℕ} (fits : n ≤ total) (a : F128)
    (P : MvPolynomial (Fin n) F128) (degrees : Fin n → ℕ)
    (hDegree : ∀ j, P.degreeOf j ≤ degrees j) (i : Fin total) :
    (C a * tailSelector total n * headEmbed fits P).degreeOf i ≤ headDegree degrees i := by
  rw [mul_assoc]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (tailSelectorDegree n i) _).trans ?_
  unfold headDegree headEmbed
  by_cases inside : (i : ℕ) < n
  · let j : Fin n := ⟨i, inside⟩
    have image : i = Fin.castLE fits j := Fin.ext rfl
    rw [ite_eq_right (Nat.not_le.mpr inside), zero_add, dite_eq_left inside]
    exact (congrArg (fun k => (rename (Fin.castLE fits) P).degreeOf k) image).le.trans
      ((degreeOf_rename_of_injective (Fin.castLE_injective fits) j).le.trans (hDegree j))
  · have outside : (rename (Fin.castLE fits) P).degreeOf i = 0 := by
      by_contra hNonzero
      obtain ⟨j, _, h⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hNonzero)
      have hj := congrArg Fin.val h
      have := j.isLt
      simp only [Fin.val_castLE] at hj
      omega
    rw [ite_eq_left (Nat.le_of_not_lt inside), dite_eq_right inside, outside]

/-- **The batched summand sums to the combined claim**: its sum over the tick's cube is
$\alpha_0 S_0 + \alpha_1 S_1$, where $S_i$ is the sum of layer $i$'s summand over its own cube.
Zero extension pads the shorter layer with multiplier one. -/
theorem tickPolynomial_cubeSum (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) (data : O.Data) :
    cubeSum (tickPolynomial u v cu cv coefficients data) =
      coefficients 0 * cubeSum (u.summand cu data) +
        coefficients 1 * cubeSum (v.summand cv data) := by
  rw [tickPolynomial, cubeSum_add, mul_assoc, cubeSum_C_mul, headSum, mul_assoc, cubeSum_C_mul,
    headSum]

/-- **The batched summand at the final point**: each layer contributes its coefficient, its tail
scale and its summand at its own point, the head of the tick's point. -/
theorem tickPolynomial_eval (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) (data : O.Data) (point : Fin (tickRounds u v) → F128) :
    MvPolynomial.eval point (tickPolynomial u v cu cv coefficients data) =
      coefficients 0 * tailScale u.rounds point *
          MvPolynomial.eval (firstPoint u v point) (u.summand cu data) +
        coefficients 1 * tailScale v.rounds point *
          MvPolynomial.eval (secondPoint u v point) (v.summand cv data) := by
  simp only [tickPolynomial, map_add, map_mul, eval_C, eval_tailSelector, eval_headEmbed,
    firstPoint, secondPoint]

/-- **The batched summand respects the schedule**: if each layer's summand respects its
degrees, then the batched summand has degree at most `tickSchedule u v j` in variable `j`. -/
theorem tickPolynomial_degreeOf_le (u : Layer O X) (v : Layer O Y)
    (hu : ∀ c data j, (u.summand c data).degreeOf j ≤ u.degrees j)
    (hv : ∀ c data j, (v.summand c data).degreeOf j ≤ v.degrees j)
    (cu : u.Claim) (cv : v.Claim) (coefficients : Fin 2 → F128) (data : O.Data)
    (j : Fin (tickRounds u v)) :
    (tickPolynomial u v cu cv coefficients data).degreeOf j ≤ tickSchedule u v j := by
  unfold tickPolynomial tickSchedule
  exact (degreeOf_add_le ..).trans (max_le_max (headPaddedDegree _ _ _ _ (hu cu data) j)
    (headPaddedDegree _ _ _ _ (hv cv data) j))

/-- **The schedule matches Rust's.** Suppose every round of the first layer has degree
`dFirst`, every round of the second has degree `dSecond`, and `1 ≤ dSecond ≤ dFirst`. Then round
`j` of the tick has degree `dFirst` while the first layer has rounds, and `dSecond` after. Rust uses
`dFirst = 5` for BitZ (`ARITY + 1`) and `dSecond = 3` for Keccak.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
theorem tickSchedule_eq_of_constant (u : Layer O X) (v : Layer O Y) (dFirst dSecond : ℕ)
    (hu : ∀ j, u.degrees j = dFirst) (hv : ∀ j, v.degrees j = dSecond)
    (one_le : 1 ≤ dSecond) (le : dSecond ≤ dFirst) (j : Fin (tickRounds u v)) :
    tickSchedule u v j = if (j : ℕ) < u.rounds then dFirst else dSecond := by
  have hj : (j : ℕ) < max u.rounds v.rounds := j.isLt
  unfold tickSchedule headDegree
  by_cases hFirst : (j : ℕ) < u.rounds
  · rw [dite_eq_left hFirst, hu, ite_eq_left hFirst]
    split
    · rw [hv]
      exact max_eq_left le
    · exact max_eq_left (one_le.trans le)
  · have hSecond : (j : ℕ) < v.rounds := (lt_max_iff.mp hj).resolve_left hFirst
    rw [dite_eq_right hFirst, ite_eq_right hFirst, dite_eq_left hSecond, hv]
    exact max_eq_right one_le

end BinaryJoltQed.Piop.Chains
