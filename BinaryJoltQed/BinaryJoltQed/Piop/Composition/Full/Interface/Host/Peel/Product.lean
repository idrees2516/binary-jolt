import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Draw

/-!
# The peel step of a binary product that does not close the slot inputs

A binary product registers in one grinding phase that draws its record point $\sigma$ and its
five coefficients $\lambda$ in one vector
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`).
When a later provider registers after it (Zbc before a crossing family, or Zbc after Xgf128 when
Xgf128 is the product being certified), the product does not close the slot inputs, and its
gather residual is one more share of the sum that the slot batch tests.

The product's residual is $\sum_c \lambda_c e_c(\sigma)$, where $e_c(\sigma)$ is the error of its
$c$-th claim at the record point (`gatherResidual_eq_dotProduct`, from
`BinaryView.gatherResidual_eq`). Neither the encoding of the pointers nor the packed claim enter
this step: the only fact it needs of the product is the record point's bound, that from false
claims the five claims hold at a uniform $\sigma$ with chance at most $m$ losses
(`productPeel_bound`). That bound is `BinaryView.prob_membershipBad_le`, which does need the
encoding and the packed claim (`productMembership`).

## Main definitions

* `productClaimErrors`: the errors of the product's five claims at a record point.

## Main results

* `gatherResidual_eq_dotProduct`: the product's residual is linear in its coefficients.
* `productPeel_bound`: the vector peels the product off the residual at $m + 1$ losses.
* `productMembership`: the record point's bound from the encoding and the packed claim.
* `productMembership_encoded`: the same, with the encoding inside the claims.
* `Schedule.productPeel_checkedAt`: the product's gather step, certified at its `BinaryGather`
  row.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Verifier.Transcript (F128)
open Ledger (GroupKind group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (lift)
open Piop.Binary (BinaryView DigitPointer)
open Schedule.SlotHandoff (productSigma productLambdas)
open scoped ENNReal

section Bound

variable {O : OracleBundle} (view : BinaryView O)

/-- **The errors of a binary product's five claims at the record point $\sigma$**: for each claim,
the trace side minus the claimed value. They vanish exactly when the five claims hold at $\sigma$
(`productClaimErrors_eq_zero_iff`). -/
def productClaimErrors (rho sigma : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (data : O.Data) : Fin 5 → F128 :=
  fun claim => view.claimTrace rho sigma (view.pointer data) data claim -
    view.claimValue sigma (BinaryView.gatheredValues values) claim

/-- The errors vanish exactly when the five claims hold at the record point. -/
theorem productClaimErrors_eq_zero_iff (rho sigma : Fin view.logRecords → F128)
    (values : Fin 4 → F128) (data : O.Data) :
    productClaimErrors view rho sigma values data = 0 ↔ view.GatherClaims rho sigma values data :=
  ⟨fun zero claim => sub_eq_zero.mp (congrFun zero claim),
    fun held => funext fun claim => sub_eq_zero.mpr (held claim)⟩

/-- **A binary product's residual is linear in its coefficients**: it is
$\sum_c \lambda_c e_c(\sigma)$.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::register_claim` -/
theorem gatherResidual_eq_dotProduct (rho sigma : Fin view.logRecords → F128)
    (values : Fin 4 → F128) (lambdas : Fin 5 → F128) (data : O.Data) :
    view.gatherResidual rho sigma values lambdas data =
      dotProduct lambdas (productClaimErrors view rho sigma values data) :=
  view.gatherResidual_eq rho sigma (BinaryView.gatheredValues values) lambdas (view.pointer data)
    data

/-- **A binary product's vector peels it off the residual.** Let `rest` be the residual of the
providers registered before the product, fixed before its vector is drawn, and `claims` the
product's claims. Suppose that from false claims the five claims hold at a uniform record point
with chance at most $m$ losses (`membership`). Then from "`rest` is zero and the claims are
true" false, the residual through the product, `rest` plus the product's gather residual at the
drawn $(\sigma, \lambda)$, vanishes with chance at most $m + 1$ losses: $m$ for the record point,
one for the coefficients (`prEvent_affine_eq_zero_le`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem productPeel_bound (data : O.Data) (rest : F128) (rho : Fin view.logRecords → F128)
    (values : Fin 4 → F128) {claims : Prop}
    (membership : ¬ claims → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims rho sigma values data] ≤ Ledger.nodeError view.logRecords)
    (false_start : ¬ (rest = 0 ∧ claims)) :
    Pr{let c ← $ᵗ (Fin (view.logRecords + 5) → F128)}[rest +
        view.gatherResidual rho (productSigma view c) values (productLambdas view c) data = 0] ≤
      Ledger.nodeError (view.logRecords + 1) := by
  refine (SampleableType.prEvent_uniformSample_equiv (Fin.appendEquiv (α := F128) _ 5).symm
    fun w => rest + view.gatherResidual rho w.1 values w.2 data = 0).le.trans ?_
  refine (prEvent_prod_le_add (δ := Ledger.nodeError view.logRecords) (ε := Ledger.nodeError 1)
    (fun sigma => ¬ claims ∧ view.GatherClaims rho sigma values data)
    (fun w : (Fin view.logRecords → F128) × (Fin 5 → F128) =>
      rest + view.gatherResidual rho w.1 values w.2 data = 0) ?_ fun sigma good => ?_).trans ?_
  · by_cases true_claims : claims
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ held => held.1 true_claims).trans_le zero_le
    · exact (prEvent_mono _ _ _ fun _ held => held.2).trans (membership true_claims)
  · simp only [gatherResidual_eq_dotProduct]
    refine prEvent_affine_eq_zero_le rest _ ?_
    by_cases true_claims : claims
    · exact Or.inl fun zero => false_start ⟨zero, true_claims⟩
    · exact Or.inr fun zero =>
        good ⟨true_claims, (productClaimErrors_eq_zero_iff view rho sigma values data).mp zero⟩
  · rw [Ledger.nodeError, Ledger.nodeError, Ledger.nodeError, ENNReal.div_add_div_same,
      Nat.cast_add, Nat.cast_one]

/-- **The record point's bound from the encoding and the packed claim.** If the digits encode
the view's pointers and the packed claim holds while the endpoint claim or the membership
relation fails, the five claims hold at a uniform record point with chance at most $m$ losses
(`BinaryView.prob_membershipBad_le`). This is the premise `membership` of `productPeel_bound`
for the claims "the packed claim gives the endpoint claim and the membership relation". -/
theorem productMembership (digits : DigitPointer O view.logT) (data : O.Data)
    (rho : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (encodes : digits.Encodes data view.logRecords (view.pointer data))
    (false_claims : ¬ (view.PackedClaim rho values data →
      view.EndpointClaim rho values data ∧ view.MembershipHolds data)) :
    Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[view.GatherClaims rho sigma values data] ≤
      Ledger.nodeError view.logRecords := by
  obtain ⟨packed, false_pair⟩ := not_imp.mp false_claims
  refine (prEvent_mono _ _ (fun sigma => view.GatherClaims rho sigma values data ∧
    view.PackedClaim rho values data) fun _ held => ⟨held, packed⟩).trans
    ((view.prob_membershipBad_le digits data rho values encodes false_pair).trans_eq ?_)
  rw [Ledger.nodeError, Ledger.fieldSize]

/-- **The record point's bound, with the encoding inside the claims.** With the claims "if the
digits encode the view's pointers, the packed claim gives the endpoint claim and the membership
relation", a false claim bounds the five claims at a uniform record point by $m$ losses
(`productMembership`). So a closing product whose claims are these needs no premise
`membership`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem productMembership_encoded (digits : DigitPointer O view.logT) (data : O.Data)
    (rho : Fin view.logRecords → F128) (values : Fin 4 → F128)
    (false_claims : ¬ (digits.Encodes data view.logRecords (view.pointer data) →
      view.PackedClaim rho values data →
        view.EndpointClaim rho values data ∧ view.MembershipHolds data)) :
    Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[view.GatherClaims rho sigma values data] ≤
      Ledger.nodeError view.logRecords :=
  productMembership view digits data rho values (not_imp.mp false_claims).1
    (not_imp.mp false_claims).2

/-- **The loss of a product's gather phase that does not close is the record bits plus one**:
the record point and the five coefficients enter one relation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem productPeel_phaseLoss (bits : ℕ) :
    Ledger.phaseLoss (group (.point bits) 0 ++ group (.linear 5) 0) = bits + 1 := by
  rcases bits with _ | bits
  · decide
  · simp [Ledger.phaseLoss, group, GroupKind.len, GroupKind.loss, Ledger.relationBit]

end Bound

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type} (view : BinaryView B)

/-- **The gather step of a binary product that does not close peels the product off the
residual.** The step draws the record point and the five coefficients in one vector and stores
it. Before the draw, `before v` is the residual of the providers registered earlier and
`rhoOf v`, `valuesOf v` the product's endpoint and reported values; after it, the residual
through the product is `before` plus the product's gather residual at the drawn
$(\sigma, \lambda)$ (`through_store`). From "the residual before is zero and the product's claims
are true" the step is certified to "the residual through the product is zero" at the product's
`BinaryGather` row, $m + 1$ losses. The one fact of the product it needs is the record point's
bound (`membership`, given by `productMembership`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem productPeel_checkedAt (product : Ledger.Epoch1.Product)
    (store : σ → (Fin (view.logRecords + 5) → F128) → σ) (i : I) (data : B.Data)
    (before through : σ → F128) (rhoOf : σ → Fin view.logRecords → F128)
    (valuesOf : σ → Fin 4 → F128) (claims : σ → Prop)
    (through_store : ∀ v c, through (store v c) = before v + view.gatherResidual (rhoOf v)
      (productSigma view c) (valuesOf v) (productLambdas view c) data)
    (membership : ∀ v, ¬ claims v → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims (rhoOf v) sigma (valuesOf v) data] ≤ Ledger.nodeError view.logRecords) :
    (peelStep (view.logRecords + 5) store : Step I B σ).CheckedAt
      (lift (Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
        (Ledger.Epoch1.gatherParts (group (.point view.logRecords) 0) 5 false)))
      i data (fun v => before v = 0 ∧ claims v) fun w => through w = 0 := by
  have width : coordinates (group (.point view.logRecords) 0) + 5 = view.logRecords + 5 := by
    rw [coordinates_group]
    rfl
  refine peelStep_checkedAt store _ i data through
    (exactlyPricedBy_peelGather _ rfl _ (by decide) width) fun v false_start => ?_
  rw [peelRows_price _ rfl _ (by decide) width, productPeel_phaseLoss]
  simp only [through_store]
  exact productPeel_bound view data (before v) (rhoOf v) (valuesOf v) (membership v) false_start

end Schedule

end BinaryJoltQed.Piop.Composition.Full
