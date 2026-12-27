import BinaryJoltQed.Piop.Stages.M.Bridge.Slots
import BinaryJoltQed.Piop.Stages.PrefixBatchCert

/-!
# The certificate of `router.slots` in prefix mode

`prefixRouterSlotsStage_cert` certifies the prefix `router.slots` of `M/Bridge/Slots.lean` with
the error `36 / |F|` of `prefixRouterSlotsStage_errBound`, from the facts of the route algebra of
its native data (`SlotsNative.Facts`): the slot-routing identity and the multilinearity of the
fold. The route weight of any route tensor is multilinear in the slot point
(`SlotsNative.weight_mle`), so that fact is proved here.

* The lane draw: by the slot-routing identity the drawn claim holds exactly when
  `c_A (az − A) + c_B (bz − B′) + (cz − C″) = 0`, a nonzero affine function of `c` when the
  values are false; when the values are true and the other input claims false, the drawn claims
  are false at every `c`.
* The prefix batch: its member facts (`slotsPrefixBatch_memberFacts`) come from the cube sum and
  the value at `x` of the native polynomial, and from the gathers' record.

The side family (`prefixRouterSlotsSideStage`) adds polynomials in all 17 rounds that the input
claims say are zero; it is certified at the same error (`prefixRouterSlotsSideStage_cert`).

At the RV64I routes the native facts are RV64I's proved route algebra
(`rv64iSlotsNative_facts`), so there the stage is certified with no premise on the native data.
For RV64IM the facts are the premise `M.Rv64imSlotsRoutes`.

## Main statements

* `slotsPrefixDraw_cert`, `slotsPrefixBatch_memberFacts`: the draw and the batch.
* `prefixRouterSlotsStage_cert`, `prefixRouterSlotsSideStage_cert`: the stage, without and with a
  side family.
* `rv64iSlotsNative_facts`: the RV64I native data satisfies the facts.
* `M.rv64imPrefixRouterSlotsStage_cert`: the RV64IM stage.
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

variable {O : OracleBundle} {logT : ℕ} {Γ : Type}

/-- The folds of `ofFn v` are the values of `v`. -/
private theorem folds_get_ofFn (v : LaneRouter → F128) (ρ : LaneRouter) :
    (RouterSlotsFolds.ofFn v).get ρ = v ρ := by
  cases ρ <;> rfl

/-- The word-bit point of an output at the slot point `(r_h, r_t)` is `r_h`. -/
theorem SlotsPrefixOutput.bitPoint_mk {E : Type} (i : SlotsPrefixInput logT Γ)
    (rh : Fin 6 → F128) (rt : Fin 11 → F128) (f : RouterSlotsFolds) (α : F128) (e : E)
    (ρ : F128) : (SlotsPrefixOutput.mk i (Fin.append rh rt) f α e ρ).bitPoint = rh :=
  funext fun j => Fin.append_left rh rt j

namespace SlotsNative

variable (N : SlotsNative O logT)

/-- **The route weight is multilinear in the slot point**, for every route tensor: it is a
combination of the equality weights `eq(pad(s, h), x)`. -/
theorem weight_mle (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) : mleAt x (fun k => N.weight ρ₁ c (bits k) ρ) = N.weight ρ₁ c x ρ := by
  simp only [SlotsNative.weight, routeSlotWeight, mleAt_sum, mleAt_const_mul, mleAt_eq]

/-- **The native polynomial sums over the cube** to `∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. -/
theorem cubeSum_summand (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (d : O.Data)
    (r₁ : Fin logT → F128) :
    Hosted.cubeSum (N.summand ρ₁ c d r₁) =
      ∑ k, ∑ ρ, N.weight ρ₁ c (bits k) ρ * N.fold d r₁ (bits k) ρ := by
  have member (ρ : LaneRouter) := cubeSum_onePartProd
    [fun k => N.weight ρ₁ c (bits k) ρ, fun k => N.fold d r₁ (bits k) ρ]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at member
  rw [Finset.sum_comm, ← Finset.sum_congr rfl fun ρ _ => member ρ]
  simp only [summand, Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- Each variable of the native polynomial has degree at most two. -/
theorem degreeOf_summand_le (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (d : O.Data)
    (r₁ : Fin logT → F128) (k : Fin 17) : (N.summand ρ₁ c d r₁).degreeOf k ≤ 2 :=
  (MvPolynomial.degreeOf_sum_le k _ _).trans
    (Finset.sup_le fun _ _ => degreeOf_onePartProd_le _ k)

/-- **The term at the true folds is the native polynomial at `x`**, by the multilinearity of the
route weight and of the fold. -/
theorem term_honest (h : N.Facts) (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (d : O.Data)
    (r₁ : Fin logT → F128) (x : Fin 17 → F128) :
    ∑ ρ, N.weight ρ₁ c x ρ * (RouterSlotsFolds.ofFn (N.fold d r₁ x)).get ρ =
      MvPolynomial.eval x (N.summand ρ₁ c d r₁) := by
  simp only [summand, map_sum, eval_onePartProd, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [N.weight_mle, h.fold_mle, folds_get_ofFn]

/-- **The drawn claim at false values**: by the slot-routing identity the native Sum-check claim
fails by `c_A (az − A) + c_B (bz − B′) + (cz − C″)`. -/
theorem sumcheckClaim_iff (h : N.Facts) (ρ₁ : Fin 6 → F128) (r₁ : Fin logT → F128)
    (v : SpartanOuterValues) (c : Fin 2 → F128) (d : O.Data) :
    N.SumcheckClaim ρ₁ r₁ v c d ↔
      let t := N.trueValues d ρ₁ r₁
      c 0 * (v.az - t.az) + c 1 * (v.bz - t.bz) + (v.cz - t.cz) = 0 := by
  have r := h.routing d ρ₁ r₁ c
  unfold SumcheckClaim at r ⊢
  rw [← r]
  simp only [slotClaim]
  constructor <;> intro h <;> linear_combination h

end SlotsNative

/-! ## The draw and the batch -/

/-- **The lane draw is certified** with error `1 / |F|`. True values and true claims `Rest` give
the drawn claim at every `c` by the slot-routing identity. From false values the drawn claim is a
nonzero affine function of `c` that vanishes with probability at most `1 / |F|`; from true values
and false `Rest` the drawn claims are false at every `c`. -/
theorem slotsPrefixDraw_cert (N : SlotsNative O logT) (h : N.Facts)
    (Rest : SlotsPrefixInput logT Γ → O.Data → Prop) : (slotsPrefixDraw N Rest).Cert := by
  refine drawStage_cert (fun y d c pre => ⟨?_, pre.2⟩) fun y d bad => ?_
  · change N.SumcheckClaim y.ρ₁ y.r₁ y.values c d
    rw [pre.1]
    exact h.routing d y.ρ₁ y.r₁ c
  by_cases hv : y.values = N.trueValues d y.ρ₁ y.r₁
  · let f : (Fin 2 → F128) → F128 := fun c => c 0
    have aff (x z : Fin 2 → F128) (s : F128) : f (x + s • z) = f x + s * (f z - f 0) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
    have nonzero : ¬ ∀ c, f c = 0 := fun zero => one_ne_zero (zero ![1, 0])
    exact (prEvent_mono _ _ _ fun c hc => ((fun hr => bad ⟨hv, hr⟩) hc.2).elim).trans
      (prob_affine_zero f aff nonzero)
  · let t := N.trueValues d y.ρ₁ y.r₁
    let f : (Fin 2 → F128) → F128 := fun c =>
      c 0 * (y.values.az - t.az) + c 1 * (y.values.bz - t.bz) + (y.values.cz - t.cz)
    have aff (x z : Fin 2 → F128) (s : F128) : f (x + s • z) = f x + s * (f z - f 0) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have nonzero : ¬ ∀ c, f c = 0 := fun zero => hv <| by
      have h0 := zero 0
      have ha := zero ![1, 0]
      have hb := zero ![0, 1]
      simp only [f, Pi.zero_apply, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at h0 ha hb
      exact SpartanOuterValues.ext (sub_eq_zero.mp (by simpa only [h0, add_zero] using ha))
        (sub_eq_zero.mp (by simpa only [h0, add_zero] using hb)) (sub_eq_zero.mp h0)
    exact (prEvent_mono _ _ _ fun c hc =>
      (N.sumcheckClaim_iff h y.ρ₁ y.r₁ y.values c d).mp hc.1).trans
        (prob_affine_zero f aff nonzero)

/-- **The member facts of the prefix batch of `router.slots`**: the native polynomial has degree
at most two in each variable and the gathers' at most two in each head variable; the claims are
the cube sums exactly when the input claims hold; the true folds give the native polynomial at
`x` as the term; and the gathers' record gives the residual `α G(r_h)`. -/
theorem slotsPrefixBatch_memberFacts (N : SlotsNative O logT) (h : N.Facts)
    (G : SlotsGathers O Γ) : (slotsPrefixBatch N G).MemberFacts where
  natDeg_le _ _ j := N.degreeOf_summand_le _ _ _ _ j
  gathDeg_le _ _ j := G.degree_le _ _ j
  claims_of_pre _ _ pre := ⟨Eq.trans pre.1 (N.cubeSum_summand _ _ _ _).symm, pre.2⟩
  pre_of_claims _ _ hn hg := ⟨Eq.trans hn (N.cubeSum_summand _ _ _ _), hg⟩
  honest_exit _ _ _ _ _ _ := rfl
  honest_term z d x _ := N.term_honest h _ _ _ _ x
  honest_post z d rh rt β α pre := ⟨rfl,
    (congrArg (fun p => G.Post z.claims.gathers p α (G.honestExtra z.claims.gathers rh α d)
      (α * MvPolynomial.eval rh (G.poly z.claims.gathers d)) d)
      (SlotsPrefixOutput.bitPoint_mk z.claims rh rt _ α _ _)).mpr
      (G.post_honest _ _ rh α pre.2)⟩
  term_of_post z d rh rt β α ex sent ρ post := by
    have hf : sent = RouterSlotsFolds.ofFn (N.fold d z.claims.r₁ (Fin.append rh rt)) := post.1
    subst hf
    exact N.term_honest h _ _ _ _ _
  residual_of_post z d rh rt β α ex sent ρ post :=
    (G.residual_of_post _ _ _ _ _ _ post.2).trans
      (congrArg (fun p => α * MvPolynomial.eval p (G.poly z.claims.gathers d))
        (SlotsPrefixOutput.bitPoint_mk z.claims rh rt sent α ex.2 ρ))

/-! ## The stage -/

/-- **`router.slots` in prefix mode is certified**, with the error `36 / |F|` of
`prefixRouterSlotsStage_errBound`, when its native data satisfies the facts of the route algebra.
From true outer values and a true summed gather claim every honest run accepts with the true
folds at `x` and true gathers' output claims; from false input claims a run ends with true output
claims only through a bad draw of `c`, of `(β, α)`, or a bad round challenge. -/
theorem prefixRouterSlotsStage_cert (N : SlotsNative O logT) (h : N.Facts)
    (G : SlotsGathers O Γ) : (prefixRouterSlotsStage N G).Cert :=
  Stage.Cert.seq (input := id) (slotsPrefixDraw_cert N h _)
    ((slotsPrefixBatch N G).stage_cert (slotsPrefixBatch_memberFacts N h G)) fun _ _ => Iff.rfl

/-- **The side family of a prefix `router.slots`** at the polynomials `side y d i` in all 17
rounds, of degree at most two in each: the input claims say each is zero, and the output claims
say each vanishes at the slot point. -/
def slotsPrefixSide (N : SlotsNative O logT) (G : SlotsGathers O Γ) {ι : Type}
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) : (slotsPrefixBatch N G).Side ι where
  poly z d i := side z.claims d i
  degree_le z d i j := degree_le z.claims d i j
  post y d := ∀ i, MvPolynomial.eval y.x (side y.input d i) = 0
  post_iff _ _ _ _ _ _ _ _ _ := Iff.rfl

/-- **`router.slots` in prefix mode with a side family**: the lane draw passes the side claims
on, and the prefix batch carries the side family (`PrefixBatch.stageWithSide`). -/
def prefixRouterSlotsSideStage (N : SlotsNative O logT) (G : SlotsGathers O Γ) {ι : Type}
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    Stage O (SlotsPrefixInput logT Γ) (SlotsPrefixOutput logT Γ G.Extra) :=
  (slotsPrefixDraw N fun y d => G.Holds y.gathers d ∧ ∀ i, side y d i = 0).seq
    ((slotsPrefixBatch N G).stageWithSide (slotsPrefixSide N G side degree_le)) id

/-- **`router.slots` in prefix mode with a side family is certified**, at the same errors as the
stage without it. -/
theorem prefixRouterSlotsSideStage_cert (N : SlotsNative O logT) (h : N.Facts)
    (G : SlotsGathers O Γ) {ι : Type}
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    (prefixRouterSlotsSideStage N G side degree_le).Cert := by
  have card : Fintype.card F128 = 2 ^ 128 := Piop.field_card_eq_two_pow_128
  refine Stage.Cert.seq (input := id) (slotsPrefixDraw_cert N h _)
    ((slotsPrefixBatch N G).stageWithSide_cert (slotsPrefixBatch_memberFacts N h G)
      (fun _ => ?_) _) fun _ _ => and_assoc.symm
  change 2 < Fintype.card F128
  rw [card]
  norm_num

/-! ## RV64I -/

/-- **The native data of RV64I**: the RV64I lane routes, folds and lane values. -/
def rv64iSlotsNative (admitted : Admitted) (bitsOf : O.Data → BitTable admitted) :
    SlotsNative O admitted.logT :=
  ⟨Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat,
    fun d => slotFold admitted (bitsOf d), fun d => outerTrueValues (bitsOf d)⟩

/-- **The RV64I native data satisfies the facts**: they are RV64I's slot-routing identity and the
multilinearity of its fold, proved in `Router/SlotsRoute.lean`. -/
theorem rv64iSlotsNative_facts (admitted : Admitted) (bitsOf : O.Data → BitTable admitted) :
    (rv64iSlotsNative admitted bitsOf).Facts where
  routing d ρ₁ r₁ c := by
    change slotClaim ρ₁ c (outerTrueValues (bitsOf d) ρ₁ r₁) = ∑ k, ∑ ρ,
      routeSlotWeight (Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat)
        ρ₁ c (bits k) ρ * slotFold admitted (bitsOf d) r₁ (bits k) ρ
    rw [routeSlotWeight_laneRoute]
    exact slotRoutingIdentity admitted (bitsOf d) ρ₁ r₁ c
  fold_mle d r₁ x ρ := slotFoldMultilinear admitted (bitsOf d) r₁ x ρ

/-! ## RV64IM -/

namespace M

open Integer.Bridge (CoverageOutput)

/-- **The route algebra of RV64IM** at the layout context `ctx`, the fold and the true lane
values of the committed RV64IM table: the slot-routing identity at the RV64IM lane routes and
the multilinearity of the fold. Unproved here: it is the RV64IM form of RV64I's
`slotRoutingIdentity` and `slotFoldMultilinear`, and needs the RV64IM routed witness of the
committed table. `crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::RouterShortLane`
(lines 18-29) -/
def Rv64imSlotsRoutes (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues) : Prop :=
  (rv64imSlotsNative ctx fold trueValues).Facts

variable {logRecords sourceCount endpointCount : ℕ}

/-- **The RV64IM `router.slots` in prefix mode is certified**, with the error `36 / |F|`, under
the route algebra of RV64IM (`Rv64imSlotsRoutes`). Its exit is `c_native` alone, and a true
output claim is the pending cycle claim `ρ = ∑_j α G_j(r_bit)` (`rv64imSlotsGathers_post_iff`).
-/
theorem rv64imPrefixRouterSlotsStage_cert (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues)
    (routes : Rv64imSlotsRoutes ctx fold trueValues)
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2) :
    (prefixRouterSlotsStage (rv64imSlotsNative ctx fold trueValues)
      (rv64imSlotsGathers gather gather_le)).Cert :=
  prefixRouterSlotsStage_cert _ routes _

end M

end BinaryJoltQed.Piop.Stages
