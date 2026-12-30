import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Spartan.Outer

/-!
# The certificate of `spartan.outer`

`spartanOuterStage_cert` certifies `spartan.outer` with the error `(4t + 25) / |F|` of
`spartanOuterStage_errBound`. The draw of `τ` is certified because a residual table that does not
vanish has a nonzero multilinear extension, which vanishes at a uniform point with probability at
most `(6 + t) / |F|`. The batch is certified from its member facts: the member's polynomial
`eq(τ, ·) (A B′ + C″)` has degree at most three in each variable, sums over the cube to the
residual read at `τ`, and at the batch point `r` is the term `eq(τ, r) (az bz + cz)` at the true
values.

## Main statements

* `outerDraw_cert`, `outerBatch_memberFacts`: the draw and the batch.
* `spartanOuterStage_cert`: the stage.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {admitted : Admitted}

/-- `eq` over a point of `m + n` coordinates is the product of `eq` over its low `m` and its high
`n` coordinates: the verifier's term `eq(τ, r)` over the row and cycle variables splits into a row
part and a cycle part. -/
theorem eq_castAdd_mul_natAdd {m n : ℕ} (τ r : Fin (m + n) → F128) :
    eq τ r = eq (fun i => τ (Fin.castAdd n i)) (fun i => r (Fin.castAdd n i)) *
      eq (fun i => τ (Fin.natAdd m i)) (fun i => r (Fin.natAdd m i)) :=
  Fin.prod_univ_add _

/-- The weight table read at `(ρ, r)` is `eq(τ_{0..5}, ρ) eq(τ_{6..}, r)`. -/
private theorem twoPartValue_outerEqTable (τ : Fin (6 + admitted.logT) → F128)
    (ρ : Fin 6 → F128) (r : Fin admitted.logT → F128) :
    twoPartValue ρ r (outerEqTable τ) =
      eq (fun i => τ (Fin.castAdd admitted.logT i)) ρ * eq (fun i => τ (Fin.natAdd 6 i)) r := by
  rw [← mleAt_eq ρ, ← mleAt_eq r]
  simp only [twoPartValue, outerEqTable, EvalContext.mleAt, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The member's polynomial sums over the cube to the residual read at `τ`**:
`∑_y eq(τ, y) (A(y) B′(y) + C″(y)) = ∑_{i,j} eq(τ, (i, j)) (A B′ + C″)[i, j]`. -/
private theorem cubeSum_outerSummand (τ : Fin (6 + admitted.logT) → F128)
    (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
    (route : Tables.RouteTensor) :
    Hosted.cubeSum (outerSummand τ bits rows route) =
      twoPartValue (fun i => τ (Fin.castAdd admitted.logT i)) (fun i => τ (Fin.natAdd 6 i))
        (outerResidual bits rows route) := by
  rw [outerSummand, cubeSum_add, cubeSum_twoPartProd, cubeSum_twoPartProd,
    ← Finset.sum_add_distrib]
  simp only [twoPartValue, outerResidual, outerEqTable, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The member's polynomial at the batch point `r`** is `eq(τ, r) (A B′ + C″)(ρ₁, r₁)`, the term
at the true values. -/
private theorem eval_outerSummand (τ r : Fin (6 + admitted.logT) → F128)
    (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
    (route : Tables.RouteTensor) :
    MvPolynomial.eval r (outerSummand τ bits rows route) =
      let v := outerTrueValues bits (fun i => r (Fin.castAdd admitted.logT i))
        (fun i => r (Fin.natAdd 6 i)) rows route
      eq τ r * (v.az * v.bz + v.cz) := by
  rw [outerSummand, map_add, eval_twoPartProd, eval_twoPartProd, eq_castAdd_mul_natAdd τ r]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    twoPartValue_outerEqTable, outerTrueValues]
  ring

/-- Each variable of the member's polynomial has degree at most three. -/
private theorem degreeOf_outerSummand_le (τ : Fin (6 + admitted.logT) → F128)
    (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
    (route : Tables.RouteTensor) (k : Fin (6 + admitted.logT)) :
    (outerSummand τ bits rows route).degreeOf k ≤ 3 :=
  (MvPolynomial.degreeOf_add_le k _ _).trans
    (max_le (degreeOf_twoPartProd_le _ k) ((degreeOf_twoPartProd_le _ k).trans (Nat.le_succ 2)))

/-- A table on `2^6` rows and `2^t` cycles read at the two parts of `τ` is the multilinear
extension of its flattening `twoPart R` at `τ`. -/
theorem twoPartValue_eq_mleAt {t : ℕ} (τ : Fin (6 + t) → F128)
    (R : Fin (2 ^ 6) → Fin (2 ^ t) → F128) :
    twoPartValue (fun i => τ (Fin.castAdd t i)) (fun i => τ (Fin.natAdd 6 i)) R =
      EvalContext.mleAt τ fun k => twoPart R (finFunctionFinEquiv.symm k) :=
  (eval_MLE_twoPart R τ).symm.trans (eval_MLE τ _)

/-- The residual read at `τ` is the multilinear extension of the residual on the cube at `τ`. -/
theorem outerTwoPartValue_eq_mleAt (τ : Fin (6 + admitted.logT) → F128)
    (R : Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128) :
    twoPartValue (fun i => τ (Fin.castAdd admitted.logT i)) (fun i => τ (Fin.natAdd 6 i)) R =
      EvalContext.mleAt τ fun k => twoPart R (finFunctionFinEquiv.symm k) :=
  twoPartValue_eq_mleAt τ R

/-- A two-part table that does not vanish has a flattening `twoPart R` that does not vanish, so
the zero test of its multilinear extension applies. -/
theorem twoPart_ne_zero {m n : ℕ} {R : Fin (2 ^ m) → Fin (2 ^ n) → F128}
    (h : ¬ ∀ i j, R i j = 0) : ¬ ∀ k, twoPart R (finFunctionFinEquiv.symm k) = 0 :=
  fun zero => h fun i j => by
    simpa only [Equiv.symm_apply_apply, twoPart, Fin.append_left, Fin.append_right,
      Equiv.apply_symm_apply] using zero (finFunctionFinEquiv
        (Fin.append (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)))

/-- **A residual that does not vanish reads zero at a uniform `τ`** with probability at most
`(6 + t) / |F|` (`prob_mleAt_eq_zero_le`), for any public rows and route tensor. -/
theorem prob_outerSumcheckClaim_le (bits : BitTable admitted)
    {rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode} {route : Tables.RouteTensor}
    (bad : ¬ OuterResidualVanishes bits rows route) :
    Pr{let τ ← $ᵗ (Fin (6 + admitted.logT) → F128)}[OuterSumcheckClaim τ bits rows route] ≤
      ((6 + admitted.logT : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have bound := prob_mleAt_eq_zero_le _ (twoPart_ne_zero bad)
  simp only [← outerTwoPartValue_eq_mleAt] at bound
  exact bound

variable (admitted)
variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
  (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
  (route : Tables.RouteTensor :=
    Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat)

/-- **The draw of `τ` is certified** with error `(6 + t) / |F|`: a vanishing residual reads `0`
at every `τ`, and a residual that does not vanish reads `0` at a uniform `τ` with probability at
most `(6 + t) / |F|` (`prob_mleAt_eq_zero_le`). -/
theorem outerDraw_cert : (outerDraw admitted bitsOf rows route).Cert := by
  refine drawStage_cert (fun x d τ h => ?_) fun x d bad => ?_
  · change twoPartValue _ _ _ = 0
    simp only [twoPartValue, show outerResidual (bitsOf d) rows route = fun _ _ => 0 from funext₂ h,
      mul_zero, Finset.sum_const_zero]
  · exact prob_outerSumcheckClaim_le _ bad

/-- **The member facts of the outer batch**: the member's polynomial has degree at most three in
each variable, the claim `0` is its sum over the cube exactly when the residual reads `0` at `τ`,
and the honest values give its value at the batch point as its term. -/
theorem outerBatch_memberFacts : (outerBatch admitted bitsOf rows route).MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl
    (fun x d => ⟨fun h _ => h.symm.trans (cubeSum_outerSummand x.value (bitsOf d) rows route).symm,
      fun h => (cubeSum_outerSummand x.value (bitsOf d) rows route).symm.trans (h ()).symm⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun x d _ k => degreeOf_outerSummand_le x.value (bitsOf d) rows route k)
    (fun x d r _ => (eval_outerSummand x.value r (bitsOf d) rows route).symm)

/-- **`spartan.outer` is certified**, with the error `(4t + 25) / |F|` of
`spartanOuterStage_errBound`: from a vanishing lane residual every honest run accepts with the true
values of `A`, `B′`, `C″` at `(ρ₁, r₁)`, and from a residual that does not vanish an accepting run
ends with true output claims only through a bad draw of `τ` or a bad challenge of the batch. The
input and output claims are those of `spartanOuterStage_pre` and `spartanOuterStage_post`. -/
theorem spartanOuterStage_cert : (spartanOuterStage admitted bitsOf rows route).Cert :=
  Stage.Cert.seq (input := id) (outerDraw_cert admitted bitsOf rows route)
    ((outerBatch admitted bitsOf rows route).stage_cert
      (outerBatch_memberFacts admitted bitsOf rows route))
    fun _ _ => Iff.rfl

end BinaryJoltQed.Piop.Stages
