import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Spartan.Lane
import BinaryJoltQed.Piop.Stages.Spartan.OuterCert

/-!
# The certificate of `spartan.outer` over a lane witness

`laneOuterStage_cert` certifies `laneOuterStage` with the error `(4t + 25) / |F|` of
`laneOuterStage_errBound`, for every lane witness. The draw of `τ` is certified because a
residual table that does not vanish has a nonzero multilinear extension, which vanishes at a
uniform point with probability at most `(6 + t) / |F|`. The batch is certified from its member
facts: the member's polynomial `eq(τ, ·) (A B′ + C″)` has degree at most three in each variable,
sums over the cube to the residual read at `τ`, and at the batch point `r` is the term
`eq(τ, r) (az bz + cz)` at the true values.

## Main statements

* `laneOuterDraw_cert`, `laneOuterBatch_memberFacts`: the draw and the batch.
* `laneOuterStage_cert`: the stage.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {t : ℕ}

/-- The weight table read at `(ρ, r)` is `eq(τ_{0..5}, ρ) eq(τ_{6..}, r)`. -/
private theorem twoPartValue_laneEqTable (τ : Fin (6 + t) → F128) (ρ : Fin 6 → F128)
    (r : Fin t → F128) :
    twoPartValue ρ r (laneEqTable τ) =
      eq (fun i => τ (Fin.castAdd t i)) ρ * eq (fun i => τ (Fin.natAdd 6 i)) r := by
  rw [← mleAt_eq ρ, ← mleAt_eq r]
  simp only [twoPartValue, laneEqTable, EvalContext.mleAt, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The member's polynomial sums over the cube to the residual read at `τ`.** -/
private theorem cubeSum_laneSummand (τ : Fin (6 + t) → F128) (Z : Fin 448 → Fin (2 ^ t) → F128) :
    Hosted.cubeSum (laneSummand τ Z) =
      twoPartValue (fun i => τ (Fin.castAdd t i)) (fun i => τ (Fin.natAdd 6 i))
        (Tables.laneResidual Encoding.theta Z) := by
  rw [laneSummand, cubeSum_add, cubeSum_twoPartProd, cubeSum_twoPartProd,
    ← Finset.sum_add_distrib]
  simp only [twoPartValue, Tables.laneResidual, laneEqTable, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The member's polynomial at the batch point `r`** is the term at the true values. -/
private theorem eval_laneSummand (τ r : Fin (6 + t) → F128) (Z : Fin 448 → Fin (2 ^ t) → F128) :
    MvPolynomial.eval r (laneSummand τ Z) =
      let v := laneTrueValues Z (fun i => r (Fin.castAdd t i)) fun i => r (Fin.natAdd 6 i)
      eq τ r * (v.az * v.bz + v.cz) := by
  rw [laneSummand, map_add, eval_twoPartProd, eval_twoPartProd, eq_castAdd_mul_natAdd τ r]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    twoPartValue_laneEqTable, laneTrueValues]
  ring

/-- Each variable of the member's polynomial has degree at most three. -/
private theorem degreeOf_laneSummand_le (τ : Fin (6 + t) → F128)
    (Z : Fin 448 → Fin (2 ^ t) → F128) (k : Fin (6 + t)) : (laneSummand τ Z).degreeOf k ≤ 3 :=
  (MvPolynomial.degreeOf_add_le k _ _).trans
    (max_le (degreeOf_twoPartProd_le _ k) ((degreeOf_twoPartProd_le _ k).trans (Nat.le_succ 2)))

/-- **A lane residual that does not vanish reads zero at a uniform `τ`** with probability at most
`(6 + t) / |F|` (`prob_mleAt_eq_zero_le`): the bound of the draw of `τ`, for a draw beside other
claims. -/
theorem prob_laneSumcheckClaim_le (Z : Fin 448 → Fin (2 ^ t) → F128)
    (bad : ¬ LaneResidualVanishes Z) :
    Pr{let τ ← $ᵗ (Fin (6 + t) → F128)}[LaneSumcheckClaim τ Z] ≤
      ((6 + t : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have bad' : ¬ ∀ (i : Fin (2 ^ 6)) (j : Fin (2 ^ t)),
      Tables.laneResidual Encoding.theta Z i j = 0 := bad
  have bound := prob_mleAt_eq_zero_le _ (twoPart_ne_zero bad')
  simp only [← twoPartValue_eq_mleAt] at bound
  exact bound

variable (t)
variable {O : OracleBundle} (laneOf : O.Data → Fin 448 → Fin (2 ^ t) → F128)

/-- **The draw of `τ` is certified** with error `(6 + t) / |F|`: a vanishing residual reads `0`
at every `τ`, and one that does not vanish reads `0` at a uniform `τ` with probability at most
`(6 + t) / |F|` (`prob_mleAt_eq_zero_le`). -/
theorem laneOuterDraw_cert : (laneOuterDraw t laneOf).Cert := by
  refine drawStage_cert (fun x d τ h => ?_) fun x d bad => ?_
  · change twoPartValue _ _ _ = 0
    simp only [twoPartValue,
      show Tables.laneResidual Encoding.theta (laneOf d) = fun _ _ => 0 from funext₂ h,
      mul_zero, Finset.sum_const_zero]
  · have bad' : ¬ ∀ (i : Fin (2 ^ 6)) (j : Fin (2 ^ t)),
        Tables.laneResidual Encoding.theta (laneOf d) i j = 0 := bad
    have bound := prob_mleAt_eq_zero_le _ (twoPart_ne_zero bad')
    simp only [← twoPartValue_eq_mleAt] at bound
    exact bound

/-- **The member facts of the outer batch**: degree at most three in each variable, the claim
`0` is the cube sum exactly when the residual reads `0` at `τ`, and the honest values give the
member's value at the batch point as its term. -/
theorem laneOuterBatch_memberFacts : (laneOuterBatch t laneOf).MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl
    (fun x d => ⟨fun h _ => h.symm.trans (cubeSum_laneSummand x.value (laneOf d)).symm,
      fun h => (cubeSum_laneSummand x.value (laneOf d)).symm.trans (h ()).symm⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun x d _ k => degreeOf_laneSummand_le x.value (laneOf d) k)
    (fun x d r _ => (eval_laneSummand x.value r (laneOf d)).symm)

/-- **`spartan.outer` over a lane witness is certified**, with the error `(4t + 25) / |F|` of
`laneOuterStage_errBound`: from a vanishing lane residual every honest run accepts with the true
values of `A`, `B′`, `C″` at `(ρ₁, r₁)`, and from a residual that does not vanish an accepting
run ends with true output claims only through a bad draw of `τ` or a bad batch challenge. -/
theorem laneOuterStage_cert : (laneOuterStage t laneOf).Cert :=
  Stage.Cert.seq (input := id) (laneOuterDraw_cert t laneOf)
    ((laneOuterBatch t laneOf).stage_cert (laneOuterBatch_memberFacts t laneOf))
    fun _ _ => Iff.rfl

end BinaryJoltQed.Piop.Stages
