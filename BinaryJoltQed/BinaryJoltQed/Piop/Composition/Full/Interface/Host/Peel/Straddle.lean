import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Draw

/-!
# The peel step of a crossing family that does not close the slot inputs

A crossing family registers in two steps
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`). The value
step draws the value point
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::draw`), reads the
values, checks that they sum to zero and appends them
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:185-189`, `ValuePoint::register`).
Only then does the gather step draw the coefficients $(\lambda, \ell, h)$
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:214-217`, `ValuePoint::register`).
So the errors of the family's three claims, and the residual of the providers registered before
it, are fixed before its coefficients.

* The value step does not touch the residual before the family. It is certified for "that
  residual is zero" at no error beyond the family's own certificate (`keptStep_checkedAt`).
* The gather step peels the family off the residual: from "the residual before the family is
  zero and its claims are true" to "the residual through the family is zero", at the row
  `StraddleGather` of three coordinates and one loss (`straddlePeel_checkedAt`).

## Main results

* `Schedule.keptStep_checkedAt`: a script step that keeps the earlier residual carries "it is
  zero" along with its own certificate.
* `Schedule.straddlePeel_checkedAt`: the gather step of a crossing family that does not close.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Ledger.Full (lift)
open BinaryJoltQed.Spec (StraddleFamily)
open scoped ENNReal

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A script step that keeps the earlier residual carries "it is zero" at no extra error.**
Take a step `Step.ofScript p script merge` certified at its rows from `start` to `finish` by a
certificate of its script. If merging never changes `rest`, the residual of the providers
registered before, the step is certified at the same rows from "`rest` is zero and `start`" to
"`rest` is zero and `finish`". A crossing family's value step is such a step: it draws the value
point and reads the values, and the residual before the family does not depend on them.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the value
point and the values) -/
theorem keptStep_checkedAt {Y : Type} (p : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (data : B.Data) {start finish : σ → Prop}
    {mid : σ → Y → B.Data → Prop} (rest : σ → F128) (exact : ExactlyPricedBy rows p)
    (keeps : ∀ x tr, ((script i x).eval data tr).2.2 = data)
    (cert : ∀ x, Checked (script i x) data (start x) (mid x) (ledgerError rows p))
    (mid_of_finish : ∀ x y, finish (merge x y) → mid x y data)
    (rest_merge : ∀ x y, rest (merge x y) = rest x) :
    (Step.ofScript p script merge).CheckedAt rows i data (fun v => rest v = 0 ∧ start v)
      fun w => rest w = 0 ∧ finish w := by
  refine Step.checkedAt_ofScript p script merge rows i data
    (mid := fun x y d => rest (merge x y) = 0 ∧ mid x y d) exact keeps (fun x => ?_)
    fun x y held => ⟨held.1, mid_of_finish x y held.2⟩
  refine Checked.and ?_ (cert x)
  by_cases zero : rest x = 0
  · exact Checked.of_holds zero
  · exact Checked.impossible fun tr held => zero ((rest_merge x _).symm.trans held)

/-- **The gather step of a crossing family that does not close peels the family off the
residual.** The step draws the three coefficients $(\lambda, \ell, h)$ and stores them. Before
the draw, `before v` is the residual of the providers registered earlier and `errors v` the
errors of the family's three claims (the trace value and the RAM low and high offsets). After
it, the residual through the family is `before` plus $\lambda e_0 + \ell e_1 + h e_2$
(`through_store`). From "the residual before is zero and the claims are true" the step is
certified to "the residual through the family is zero" at the family's `StraddleGather` row, one
loss (`prEvent_affine_eq_zero_le`).
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:187-190` (`gather_lambdas::<3>`),
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather` -/
theorem straddlePeel_checkedAt (family : StraddleFamily) (store : σ → (Fin 3 → F128) → σ)
    (i : I) (data : B.Data) (before through : σ → F128) (errors : σ → Fin 3 → F128)
    (through_store : ∀ v c, through (store v c) = before v + dotProduct c (errors v)) :
    (peelStep 3 store : Step I B σ).CheckedAt
      (lift (Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
        (Ledger.Epoch1.gatherParts [] 3 false)))
      i data (fun v => before v = 0 ∧ errors v = 0) fun w => through w = 0 := by
  refine peelStep_checkedAt store _ i data through
    (exactlyPricedBy_peelGather _ rfl [] (by decide) rfl) fun v false_start => ?_
  rw [peelRows_price (n := 3) _ rfl [] (by decide) rfl]
  simp only [through_store]
  refine (prEvent_affine_eq_zero_le (before v) (errors v) ?_).trans_eq
    (congrArg Ledger.nodeError (by decide))
  by_contra both
  exact false_start ⟨not_not.mp (not_or.mp both).1, not_not.mp (not_or.mp both).2⟩

end Schedule

end BinaryJoltQed.Piop.Composition.Full
