import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Router.SlotsRoute

/-!
# The certificate of `router.slots`

`routerSlotsStage_cert` certifies `router.slots` with the error `36 / |F|` of
`routerSlotsStage_errBound`. It uses three facts of the route algebra, proved in
`Router/SlotsRoute.lean`: the slot-routing identity (`slotRoutingIdentity`, the paper's
`eq:piop-2a`), and the multilinearity of
the route weight (`slotWeightMultilinear`) and of the fold (`slotFoldMultilinear`) in the slot
point.

The draw of `c = (c_A, c_B)` is certified because, by the slot-routing identity, the drawn claim
holds exactly when `c_A (az − A) + c_B (bz − B′) + (cz − C″) = 0`, an affine function of `c` that
is not zero when the values are false. The batch is certified from its member facts: the
member's polynomial `∑_ρ W̃_ρ F̃old_ρ` has degree at most two in each variable, sums over the cube
to `∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`, and at the batch point `x` is `∑_ρ W_ρ(x) Fold_ρ(x)`, the term at
the true folds, by the two multilinearity facts.

## Main statements

* `slotsDraw_cert`, `slotsBatch_memberFacts`: the draw and the batch.
* `routerSlotsStage_cert`: the stage.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable (admitted : Admitted)

/-- The fold claims built from one value per router read back that value at each router: the
five fold claims of `router.slots` are named by their router.
`crates/binary-jolt-verifier/src/claims/router_short.rs::RouterShortOutputClaims` (lines 11-22) -/
theorem RouterSlotsFolds.get_ofFn (v : LaneRouter → F128) (ρ : LaneRouter) :
    (RouterSlotsFolds.ofFn v).get ρ = v ρ := by
  cases ρ <;> rfl

/-- **The member's polynomial sums over the cube** to `∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. -/
private theorem cubeSum_slotSummand (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128)
    (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) :
    Hosted.cubeSum (slotSummand admitted ρ₁ c w r₁) =
      ∑ k, ∑ ρ, slotWeightTable admitted ρ₁ c ρ k * slotFoldTable admitted w r₁ ρ k := by
  have member (ρ : LaneRouter) := cubeSum_onePartProd
    [slotWeightTable admitted ρ₁ c ρ, slotFoldTable admitted w r₁ ρ]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at member
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun ρ _ => member ρ]
  simp only [slotSummand, Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- **The member's polynomial at the slot point `x`** is `∑_ρ W̃_ρ(x) F̃old_ρ(x)`. -/
private theorem eval_slotSummand (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128)
    (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (x : Fin 17 → F128) :
    MvPolynomial.eval x (slotSummand admitted ρ₁ c w r₁) =
      ∑ ρ, mleAt x (slotWeightTable admitted ρ₁ c ρ) * mleAt x (slotFoldTable admitted w r₁ ρ) := by
  simp only [slotSummand, map_sum, eval_onePartProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

/-- Each variable of the member's polynomial has degree at most two. -/
private theorem degreeOf_slotSummand_le (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128)
    (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (k : Fin 17) :
    (slotSummand admitted ρ₁ c w r₁).degreeOf k ≤ 2 :=
  (MvPolynomial.degreeOf_sum_le k _ _).trans
    (Finset.sup_le fun _ _ => degreeOf_onePartProd_le _ k)

/-- **The term at the true folds is the member's value at `x`**, by the multilinearity of the
route weight and of the fold: `∑_ρ W_ρ(x) Fold_ρ(x) = (∑_ρ W̃_ρ F̃old_ρ)(x)`. -/
private theorem slotTerm_honest (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128)
    (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (x : Fin 17 → F128) :
    ∑ ρ, slotWeight admitted ρ₁ c x ρ * (slotTrueFolds admitted w r₁ x).get ρ =
      MvPolynomial.eval x (slotSummand admitted ρ₁ c w r₁) := by
  rw [eval_slotSummand]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [slotWeightMultilinear admitted ρ₁ c x ρ, slotFoldMultilinear admitted w r₁ x ρ, slotTrueFolds,
    RouterSlotsFolds.get_ofFn]

/-- **The member's input claim at false values**: by the slot-routing identity
(`slotRoutingIdentity`), the drawn claim fails by `c_A (az − A) + c_B (bz − B′) + (cz − C″)`. -/
private theorem slotSumcheckClaim_iff (y : SpartanOuterOutput admitted) (w : BitTable admitted)
    (c : Fin 2 → F128) :
    SlotSumcheckClaim admitted y c w ↔
      let t := outerTrueValues w y.ρ₁ y.r₁
      c 0 * (y.values.az - t.az) + c 1 * (y.values.bz - t.bz) + (y.values.cz - t.cz) = 0 := by
  rw [SlotSumcheckClaim, ← slotRoutingIdentity admitted w y.ρ₁ y.r₁ c]
  simp only [slotClaim]
  constructor <;> intro h <;> linear_combination h

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The draw of `c` is certified** with error `1 / |F|`, by the slot-routing identity: true
values make the drawn claim hold at every `c`, and from false values the drawn claim is a nonzero
affine function of `c` that vanishes, with probability at most `1 / |F|` (`prob_affine_zero`). -/
theorem slotsDraw_cert : (slotsDraw admitted bitsOf).Cert := by
  refine drawStage_cert (fun y d c pre => ?_) fun y d bad => ?_
  · change slotClaim y.ρ₁ c y.values = _
    rw [pre]
    exact slotRoutingIdentity admitted _ _ _ c
  · let t := outerTrueValues (bitsOf d) y.ρ₁ y.r₁
    let f : (Fin 2 → F128) → F128 := fun c =>
      c 0 * (y.values.az - t.az) + c 1 * (y.values.bz - t.bz) + (y.values.cz - t.cz)
    have aff (x z : Fin 2 → F128) (s : F128) : f (x + s • z) = f x + s * (f z - f 0) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have nonzero : ¬ ∀ c, f c = 0 := fun zero => bad <| by
      have h0 := zero 0
      have ha := zero ![1, 0]
      have hb := zero ![0, 1]
      simp only [f, Pi.zero_apply, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at h0 ha hb
      exact SpartanOuterValues.ext (sub_eq_zero.mp (by simpa only [h0, add_zero] using ha))
        (sub_eq_zero.mp (by simpa only [h0, add_zero] using hb)) (sub_eq_zero.mp h0)
    exact (prEvent_mono _ _ _ fun c h =>
      (slotSumcheckClaim_iff admitted y (bitsOf d) c).mp h).trans
        (prob_affine_zero f aff nonzero)

/-- **The member facts of the slot batch**, by the multilinearity of the route weight and of the
fold: the member's polynomial has degree at most two in each variable, the claim is its sum
over the cube exactly when the Sum-check claim holds, and the true folds give its value at the
slot point as its term. -/
theorem slotsBatch_memberFacts : (slotsBatch admitted bitsOf).MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl
    (fun _ _ => ⟨fun h _ => h.trans (cubeSum_slotSummand admitted _ _ _ _).symm,
      fun h => (h ()).trans (cubeSum_slotSummand admitted _ _ _ _)⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ k => degreeOf_slotSummand_le admitted _ _ _ _ k)
    (fun _ _ x _ => slotTerm_honest admitted _ _ _ _ x)

/-- **`router.slots` is certified**, with the error `36 / |F|` of `routerSlotsStage_errBound`,
with no hypothesis: the slot-routing identity and the multilinearity of the route weight and of
the fold are proved in `Router/SlotsRoute.lean`. From true values of `A`, `B′`, `C″` at `(ρ₁, r₁)`
every honest run accepts with the true folds at `x`, and from false values a run ends with true
fold claims only through a bad draw of `c` or a bad challenge of the batch. The input and output
claims are those of `routerSlotsStage_pre` and `routerSlotsStage_post`. -/
theorem routerSlotsStage_cert : (routerSlotsStage admitted bitsOf).Cert :=
  Stage.Cert.seq (input := id) (slotsDraw_cert admitted bitsOf)
    ((slotsBatch admitted bitsOf).stage_cert (slotsBatch_memberFacts admitted bitsOf))
    fun _ _ => Iff.rfl

end BinaryJoltQed.Piop.Stages
