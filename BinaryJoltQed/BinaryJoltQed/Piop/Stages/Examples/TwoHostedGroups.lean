import BinaryJoltQed.Piop.Stages.Examples.LongHostedGroup

/-!
# Example: a deferred hosted member, a side family of a group, and two groups in turn

The batch `sumsToEvals` of `EvalThenEval.lean` has `n` rounds of degree one. This file extends it
three ways.

* By a group of one member that defers its terminal: a multilinear polynomial `g'` in `n + 1`
  variables, whose input claim is `∑_y g'(y) = v`. Its output claim is Rust's endpoint of a
  deferred member (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 779-793):
  the member's point, its weight over all rounds and the residual, with the claim that the
  residual is the weight times `g'` at the point. A later stage checks that claim.
* By the group `longGroup` of `LongHostedGroup.lean`, with a side family of the group: multilinear
  polynomials `h_i` in the group's `n + 2` variables, which vanish at the group's point.
* By both groups in turn, with a side family of each block. The deferring group is the first, so
  the outer extension's native block defers. The merged batch has `n + 2` rounds of degree one
  and error `(n + 3) / |F|`, the error of one merged schedule.

## Main definitions

* `DeferredEndpoint`: the output claim of the deferring group.
* `deferredGroup`: the deferring group.
* `deferredGroupSide`, `longGroupSide`: multilinear side families of the two groups.

## Main statements

* `deferredHosted_endpoint`: the deferring member's output claim reads its point and weight over
  all rounds of the extended batch, and the residual.
* `deferredHosted_cert`: the batch extended by the deferring group is certified.
* `longHosted_stageWithGroupSide_cert`, `longHosted_stageWithGroupSide_errBound`: the batch
  extended by `longGroup` with the group's side family is certified, at error `(n + 3) / |F|`.
* `twoHosted_errBound`, `twoHosted_cert`, `twoHosted_stageWithSides_cert`: the batch extended by
  both groups in turn has error `(n + 3) / |F|` and is certified, also with a side family of each
  block.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive
open Verifier.Transcript (F128)
open scoped ENNReal

variable (k : ℕ) in
/-- **The output claim of a deferred member**: its point `r`, its weight `β s(r)` over all rounds
of the batch, and the residual that the verifier passes, Rust's `Endpoint`
(`crates/binary-jolt-verifier/src/stages/engine.rs::Endpoint`). -/
structure DeferredEndpoint where
  /-- The member's point. -/
  point : Fin k → F128
  /-- The member's weight, its coefficient times its idle factor over all rounds. -/
  weight : F128
  /-- The residual: the final value minus the expected sum of the other members. -/
  residual : Option F128

variable {n : ℕ} {O : OracleBundle} (g' : O.Data → MvPolynomial (Fin (n + 1)) F128)

/-- **A hosted group of `n + 1` rounds whose one member defers.** The member is `g'`, on all the
group's rounds, with input claim `∑_y g'(y) = v`. The prover sends nothing. The output claim
says that the residual is the member's weight times `g'` at its point: the weight is the
coefficient that the extended batch passes, times the idle factor of the member's window. -/
def deferredGroup : HostedGroup O F128 (DeferredEndpoint (n + 1)) where
  Member := Unit
  rounds := n + 1
  window _ := MemberWindow.full
  degree _ := 1
  degree_pos _ := le_rfl
  deferred := some ()
  SentOut := Unit
  claim x _ := x
  term _ _ _ _ := 0
  makeOutput _ r β _ residual :=
    ⟨r, β () * (MemberWindow.full : MemberWindow (n + 1)).idleScale r, residual⟩
  summand _ d _ := g' d
  honestSent _ _ _ := ()
  Pre x d := x = Hosted.cubeSum (g' d)
  Post y d := y.residual = some (y.weight * MvPolynomial.eval y.point (g' d))

variable {g'}

/-- **The deferring group's member satisfies its member facts** when `g'` is multilinear: the
honest residual is its weighted value, and a true output claim says so. -/
theorem deferredGroup_memberFacts (deg : ∀ d k, (g' d).degreeOf k ≤ 1) :
    (deferredGroup g').MemberFacts where
  degree_le _ d _ k := deg d k
  claim_of_pre _ _ pre _ := pre
  pre_of_claim _ _ h := h ()
  honest_term _ _ _ _ _ ndef := (ndef rfl).elim
  honest_post _ _ _ _ _ := rfl
  term_of_post _ _ _ _ _ _ _ _ ndef := (ndef rfl).elim
  residual_of_post _ _ _ _ _ _ post _ _ := post

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → O.Data → MvPolynomial (Fin n) F128}

variable (f g') in
/-- **The endpoint of the deferred member** in the batch extended by the deferring group: the
output claim carries the member's point and its coefficient times its idle factor over all
`max n (n + 1)` rounds (`hostExtend_point_inr`, `hostExtend_idleScale_inr`), and the residual. -/
theorem deferredHosted_endpoint (x : SumClaims ι × F128)
    (r : Fin (hostExtend (sumsToEvals f) (deferredGroup g')).rounds → F128)
    (β : (hostExtend (sumsToEvals f) (deferredGroup g')).Member → F128)
    (sent : (hostExtend (sumsToEvals f) (deferredGroup g')).SentOut) (residual : Option F128) :
    ((hostExtend (sumsToEvals f) (deferredGroup g')).makeOutput x
        ((hostExtend (sumsToEvals f) (deferredGroup g')).points x r) β sent residual).2 =
      ⟨((hostExtend (sumsToEvals f) (deferredGroup g')).window (.inr ())).point r,
        β (.inr ()) *
          ((hostExtend (sumsToEvals f) (deferredGroup g')).window (.inr ())).idleScale r,
        residual⟩ := by
  erw [hostExtend_idleScale_inr, ← mul_assoc]
  rfl

/-- **The batch extended by the deferring group is certified** when every `f_m` and `g'` is
multilinear. -/
theorem deferredHosted_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (gdeg : ∀ d k, (g' d).degreeOf k ≤ 1) :
    (hostExtend (sumsToEvals f) (deferredGroup g')).stage.Cert :=
  hostExtend_stage_cert (sumsToEvals_memberFacts deg) (deferredGroup_memberFacts gdeg) (.inl rfl)

variable {κ : Type}

variable (g') in
/-- **A multilinear side family of the deferring group**: polynomials `h_i` in its `n + 1`
variables, whose side output claim is that every `h_i` vanishes at the member's point. -/
def deferredGroupSide (h : κ → O.Data → MvPolynomial (Fin (n + 1)) F128)
    (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) : (deferredGroup g').toBatch.Side κ where
  poly _ d i := h i d
  degree_le _ d i k := sideDeg i d k
  post y d := ∀ i, MvPolynomial.eval y.point (h i d) = 0
  post_iff _ _ _ _ _ _ := Iff.rfl

variable (g : O.Data → MvPolynomial (Fin (n + 2)) F128) (c : O.Data → F128)

/-- **A multilinear side family of `longGroup`**: polynomials `h_i` in the group's `n + 2`
variables, whose side output claim is that every `h_i` vanishes at the group's point. -/
def longGroupSide (h : κ → O.Data → MvPolynomial (Fin (n + 2)) F128)
    (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) : (longGroup g c).toBatch.Side κ where
  poly _ d i := h i d
  degree_le _ d i k := sideDeg i d k
  post y d := ∀ i, MvPolynomial.eval y.point (h i d) = 0
  post_iff _ _ _ _ _ _ := Iff.rfl

variable {g c} {h : κ → O.Data → MvPolynomial (Fin (n + 2)) F128}

/-- **The batch extended by `longGroup`, with the group's side family, is certified** when every
`f_m`, `g` and `h_i` is multilinear: the `h_i` read the last `n + 2` rounds, all of them. -/
theorem longHosted_stageWithGroupSide_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (gdeg : ∀ d k, (g d).degreeOf k ≤ 1) (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) :
    ((hostExtend (sumsToEvals f) (longGroup g c)).stageWithSide
      (hostExtendGroupSide (longGroupSide g c h sideDeg))).Cert :=
  hostExtend_stageWithGroupSide_cert (sumsToEvals_memberFacts deg) (longGroup_memberFacts gdeg)
    (.inl rfl) _

variable (f) in
/-- **The group's side family adds no error**: the error is the extended batch's,
`(n + 3) / |F|`. -/
theorem longHosted_stageWithGroupSide_errBound (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) :
    ((hostExtend (sumsToEvals f) (longGroup g c)).stageWithSide
      (hostExtendGroupSide (longGroupSide g c h sideDeg))).errBound =
      (n + 3 : ℝ≥0∞) / Fintype.card F128 :=
  longHosted_errBound g c f

variable (f g' g c) in
/-- **The error of the batch extended by both groups in turn is `(n + 3) / |F|`**: the merged
schedule has `n + 2` rounds, all of degree one. -/
theorem twoHosted_errBound :
    (hostExtend (hostExtend (sumsToEvals f) (deferredGroup g')) (longGroup g c)).errBound =
      (n + 3 : ℝ≥0∞) / Fintype.card F128 := by
  have one (j : Fin (max (max (sumsToEvals f).rounds (deferredGroup g').rounds)
      (longGroup g c).rounds)) :
      max (max (paddedDegree _ (sumsToEvals f).degree j)
        (paddedDegree _ (deferredGroup g').degree j)) (paddedDegree _ (longGroup g c).degree j) =
        1 := by
    unfold paddedDegree
    split <;> split <;> split <;> rfl
  have rounds : max (max (sumsToEvals f).rounds (deferredGroup g').rounds)
      (longGroup g c).rounds = n + 2 := by
    show max (max n (n + 1)) (n + 2) = n + 2
    omega
  rw [hostExtend_hostExtend_errBound]
  simp only [one, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, mul_one]
  congr 1
  push_cast
  ring

/-- **The batch extended by both groups in turn is certified** when every `f_m`, `g'` and `g` is
multilinear. Only the first group defers, so the outer extension's native block defers. -/
theorem twoHosted_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (g'deg : ∀ d k, (g' d).degreeOf k ≤ 1) (gdeg : ∀ d k, (g d).degreeOf k ≤ 1) :
    (hostExtend (hostExtend (sumsToEvals f) (deferredGroup g')) (longGroup g c)).stage.Cert :=
  hostExtend_hostExtend_stage_cert (sumsToEvals_memberFacts deg) (deferredGroup_memberFacts g'deg)
    (longGroup_memberFacts gdeg) (.inl rfl) (.inr rfl)

/-- **The batch extended by both groups in turn, with a side family of each block, is
certified**: the native side family of `sumsToEvalsSide`, and those of the two groups. -/
theorem twoHosted_stageWithSides_cert {κ₀ κ₁ : Type}
    {h₀ : κ₀ → O.Data → MvPolynomial (Fin n) F128}
    {h₁ : κ₁ → O.Data → MvPolynomial (Fin (n + 1)) F128} (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (g'deg : ∀ d k, (g' d).degreeOf k ≤ 1) (gdeg : ∀ d k, (g d).degreeOf k ≤ 1)
    (deg₀ : ∀ i d k, (h₀ i d).degreeOf k ≤ 1) (deg₁ : ∀ i d k, (h₁ i d).degreeOf k ≤ 1)
    (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) :
    ((hostExtend (hostExtend (sumsToEvals f) (deferredGroup g')) (longGroup g c)).stageWithSide
      ((hostExtendSide ((hostExtendSide (sumsToEvalsSide f h₀ deg₀)).prod
          (hostExtendGroupSide (deferredGroupSide g' h₁ deg₁)))).prod
        (hostExtendGroupSide (longGroupSide g c h sideDeg)))).Cert :=
  hostExtend_hostExtend_stageWithSides_cert (sumsToEvals_memberFacts deg)
    (deferredGroup_memberFacts g'deg) (longGroup_memberFacts gdeg) (.inl rfl) (.inr rfl) _ _ _

end BinaryJoltQed.Piop.Stages.Examples
