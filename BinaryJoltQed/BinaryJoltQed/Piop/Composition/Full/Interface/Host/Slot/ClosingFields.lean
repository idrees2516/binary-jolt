import BinaryJoltQed.Piop.Binary.Proofs.Component
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Registration

/-!
# The closing gather's own facts, for a crossing gather and for a product gather

`Schedule.SlotHandoff.ClosingGather` asks two facts of the closing gather besides how it stores
its draws: its coefficients leave the native part of the slot batch's start as it was
(`native_const`), and from a false start its uniform coefficients make the gathered part true
rarely (`coefficients`). With a closing gather, the slot batch's native part is the native slot
claims at the outer output (`SlotHandoff.NativeClaimsHold`) and its gathered part is
`CycleJoinStage.JoinGathered`: the prior term plus the binary gather residual at
$(\sigma, \lambda)$ vanishes.

* A closing gather never changes the outer output, so the native part, a fact about the outer
  output, does not move (`native_const_of_outer`).
* A closing crossing gather's coefficients enter the gathered part through its share of the
  gathers' sum, read at the state after registration (`SlotHandoff.KeyedClosing`); once that
  share is exposed, its bound is one loss (`crossing_share_coefficients`).
* A closing product gather draws the record point $\sigma$ and the five coefficients $\lambda$
  as its coefficients (`grinding/phase.rs::PhaseGroups::binary_gather`). From a false endpoint or
  membership claim the gathered part holds with chance at most $(m + 1)/q$ over the two together
  (`product_coefficients`): $m/q$ for the record point (`BinaryView.prob_membershipBad_le`) and
  $1/q$ for the coefficients (`BinaryView.prob_gatherBad_le`). That is the ledger's loss of the
  product gather's first part (`product_phaseLoss`).

The last section composes the registration stages: when the last registration stage ends with
the closing gather, the three stages are the registrations before it, then the closing gather
(`regForm_of_crossing`, `regForm_of_product`).

## Main results

* `prEvent_prod_le_add`: a union bound over a uniform pair.
* `native_const_of_outer`, `product_coefficients`: the closing gather's two facts.
* `crossing_share_coefficients`: a crossing gather's bound once the prior term exposes its share.
* `product_phaseLoss`: the loss of a product gather's first part is the record bits plus one.
* `regForm_of_crossing`, `regForm_of_product`: the registration stages end with the closing
  gather.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Verifier.Transcript (F128)
open Piop.Binary (BinaryView)
open scoped ENNReal

/-- **A union bound over a uniform pair.** If the first coordinate is bad with chance at most
`δ`, and at every good first coordinate the event holds with chance at most `ε` over the second,
then the event holds with chance at most `δ + ε`. -/
theorem prEvent_prod_le_add {α β : Type} [SampleableType α] [SampleableType β]
    (bad : α → Prop) (event : α × β → Prop) {δ ε : ℝ≥0∞}
    (first : Pr{let x ← $ᵗ α}[bad x] ≤ δ)
    (second : ∀ x, ¬ bad x → Pr{let y ← $ᵗ β}[event (x, y)] ≤ ε) :
    Pr{let z ← $ᵗ (α × β)}[event z] ≤ δ + ε := by
  refine (prEvent_mono _ _ (fun z => bad z.1 ∨ (¬ bad z.1 ∧ event z)) fun z held =>
    (em (bad z.1)).elim Or.inl fun good => Or.inr ⟨good, held⟩).trans
    ((prEvent_or_le _ _ _).trans (add_le_add
      ((SampleableType.prEvent_uniformSample_fst bad).le.trans first)
      (SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun x => ?_)))
  by_cases b : bad x
  · rw [prEvent_eq_zero_of_forall_not _ _ fun _ held => held.1 b]
    exact zero_le
  · exact (prEvent_mono _ _ _ fun _ held => held.2).trans (second x b)

namespace Schedule.SlotHandoff

/-- **A gather that keeps the outer output leaves a fact about it as it was.** The native part of
the slot batch's start is such a fact (the native slot claims, `NativeClaimsHold`), so a closing
gather, which draws no outer output, cannot change it. -/
theorem native_const_of_outer {Y S L : Type} {n : ℕ} (outerOk : Y → Prop)
    (drawOf : (Fin n → F128) → Y × S × L) (keeps : ∀ c c', (drawOf c).1 = (drawOf c').1)
    (c c' : Fin n → F128) :
    onDraw (fun y _ _ => outerOk y) (drawOf c) → onDraw (fun y _ _ => outerOk y) (drawOf c') :=
  fun held => by
    change outerOk (drawOf c').1
    rw [← keeps c c']
    exact held

/-- **A crossing gather's coefficients are charged once its share is exposed.** A crossing gather
batches its three claims (the trace value and the RAM low and high offsets) with its coefficients
$(\lambda, \ell, h)$, so its share in the gathers' sum is $\sum_k c_k e_k$, where $e_k$ is the
error of the $k$-th claim and the rest of the sum, `rest`, is fixed before the draw. If some claim
is false, uniform coefficients make `rest` plus the share vanish with chance at most one loss.
The gathered part reads this share at the state after registration
(`SlotHandoff.KeyedClosing`).
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:189` (`gather_lambdas::<3>`),
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather` -/
theorem crossing_share_coefficients {n : ℕ} (rest : F128) (errors : Fin n → F128)
    (false_claims : errors ≠ 0) :
    Pr{let c ← $ᵗ (Fin n → F128)}[rest + dotProduct c errors = 0] ≤ Ledger.nodeError 1 := by
  have nonzero : (Fin.cons rest errors : Fin (n + 1) → F128) ≠ 0 := fun zero =>
    false_claims (funext fun k => by simpa using congrFun zero k.succ)
  refine (prEvent_mono _ _ _ fun c held => ?_).trans
    ((CoreDefinitions.prob_dotProduct_affineSpaceGenerator_eq_zero_le n _ nonzero).trans_eq ?_)
  · rw [dotProduct, Fin.sum_univ_succ]
    simpa only [dotProduct, CoreDefinitions.AffineSpaceGenerator, Fin.cons_zero, Fin.cons_succ,
      one_mul] using held
  · change _ = ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)
    rw [Nat.cast_one]

section Product

variable {O : OracleBundle} (view : BinaryView O)

/-- **The record point of a product gather's first vector**: its first `m` coordinates. -/
def productSigma (c : Fin (view.logRecords + 5) → F128) : Fin view.logRecords → F128 :=
  fun j => c (Fin.castAdd 5 j)

/-- **The five coefficients of a product gather's first vector**: its last five coordinates. -/
def productLambdas (c : Fin (view.logRecords + 5) → F128) : Fin 5 → F128 :=
  fun j => c (Fin.natAdd view.logRecords j)

/-- **A closing product gather's bound.** The gather draws the record point $\sigma$ and the five
coefficients $\lambda$ in one vector. Suppose the digits encode the view's pointers and the
packed claim holds, but the endpoint claim or the membership relation fails. Then the prior term
plus the binary gather residual vanishes with chance at most $(m + 1)/q$ over the vector: $m/q$
that the five claims hold at the record point, and $1/q$ that the coefficients cancel a false
claim. The prior term is fixed before $\lambda$ and may depend on $\sigma$.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem product_coefficients (digits : Piop.Binary.DigitPointer O view.logT) (data : O.Data)
    (rho : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (prior : (Fin view.logRecords → F128) → F128)
    (encodes : digits.Encodes data view.logRecords (view.pointer data))
    (packed : view.PackedClaim rho values data)
    (false_claims : ¬ (view.EndpointClaim rho values data ∧ view.MembershipHolds data)) :
    Pr{let c ← $ᵗ (Fin (view.logRecords + 5) → F128)}[prior (productSigma view c) +
        view.gatherResidual rho (productSigma view c) values (productLambdas view c) data = 0] ≤
      Ledger.nodeError (view.logRecords + 1) := by
  refine (SampleableType.prEvent_uniformSample_equiv (Fin.appendEquiv (α := F128) _ 5).symm
    fun w => prior w.1 + view.gatherResidual rho w.1 values w.2 data = 0).le.trans ?_
  have first : Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims rho sigma values data] ≤ (view.logRecords : ℝ≥0∞) / Fintype.card F128 :=
    (prEvent_mono _ _ (fun sigma => view.GatherClaims rho sigma values data ∧
      view.PackedClaim rho values data) fun _ held => ⟨held, packed⟩).trans
      (view.prob_membershipBad_le digits data rho values encodes false_claims)
  refine (prEvent_prod_le_add (fun sigma => view.GatherClaims rho sigma values data)
    (fun w : (Fin view.logRecords → F128) × (Fin 5 → F128) =>
      prior w.1 + view.gatherResidual rho w.1 values w.2 data = 0) first
    fun sigma false_sigma =>
      view.prob_gatherBad_le data rho sigma values (prior sigma) false_sigma).trans ?_
  rw [ENNReal.div_add_div_same, Ledger.nodeError, Ledger.fieldSize]
  norm_cast

end Product

/-- **The ledger's loss of a product gather's first part is the record bits plus one**: the
record point and the coefficients widened by the lane pair enter one relation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem product_phaseLoss (bits : ℕ) :
    Ledger.phaseLoss (Ledger.group (.point bits) 0 ++ Ledger.group (.linear (5 + 2)) 0) =
      bits + 1 := by
  rcases bits with _ | bits
  · decide
  · simp [Ledger.phaseLoss, Ledger.group, Ledger.GroupKind.len, Ledger.GroupKind.loss,
      Ledger.relationBit]

/-! ### The registration stages end with the closing gather -/

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **With a closing crossing gather, the registration stages end with it.** If the crossing
values stage is `values` followed by the closing gather, the M registration, the product
registration and the crossing values stage are the registrations before the closing gather,
then the closing gather.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the last
crossing gather at line 245) -/
theorem regForm_of_crossing (mReg productReg crossingValues values closing : Step I B σ)
    (last : crossingValues = values.andThen closing) :
    mReg.andThen (productReg.andThen crossingValues) =
      (mReg.andThen (productReg.andThen values)).andThen closing := by
  subst last
  rfl

/-- **With a closing product gather, the registration stages end with it.** If no crossing
family is occupied, the crossing values stage is empty, and if the product registration stage
is `registrations` followed by the closing gather, the three stages are the registrations before
the closing gather, then the closing gather.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem regForm_of_product (mReg productReg crossingValues registrations closing : Step I B σ)
    (last : productReg = registrations.andThen closing) (empty : crossingValues = Step.pass) :
    mReg.andThen (productReg.andThen crossingValues) =
      (mReg.andThen registrations).andThen closing := by
  subst last empty
  rfl

end Schedule.SlotHandoff

end BinaryJoltQed.Piop.Composition.Full
