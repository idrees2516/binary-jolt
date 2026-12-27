import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Certificates that carry a fact through a step

A step certificate `Router.Slots.Checked s d False bad err` bounds one bad event of the step.
A composition needs more. Its next state is "an earlier bad event happened, or this step's did".
The earlier event is a fact that the step leaves unchanged.

`Checked.carry` turns the step's certificate into one with that disjunction as its output test.
Its start state is the carried fact before the step. Two small tools serve it. A true start state
needs no bound (`Checked.of_holds`, next to `Checked`). An output test may be strengthened using
the run's transcript (`Checked.weaken_run`).

## Main results

* `Checked.weaken_run`: weaken a certificate's output test on each run.
* `Checked.carry`: a step's certificate, with a fact that the step carries.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Router.Slots

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor Interaction.TwoParty.Lens

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **Weaken the output test on each run.** As `Checked.weaken`, but the new output test need
only imply the old one on what the script returns, transcript by transcript. -/
theorem Checked.weaken_run {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state prior : Prop} {post result : A → M.Data → Prop} {err : Errors p}
    (cert : Checked s d state post err) (start : state → prior)
    (finish : ∀ tr, result (s.eval d tr).2.1 (s.eval d tr).2.2 →
      post (s.eval d tr).2.1 (s.eval d tr).2.2) :
    Checked s d prior result err := by
  obtain ⟨tree⟩ := cert
  exact ⟨tree.weaken (mt start) fun tr h => ⟨h.1, finish tr h.2⟩⟩

/-- **A step's certificate with a carried fact.** Let the step `s` end in its bad event `bad`
only after a bad challenge. Let the fact `fact` hold after a run only if `before` held at the
start. Then from a false `before`, the step ends in `fact` or `bad` only after a bad challenge.

How to read it: in a composition, `before` is "an earlier step's bad event happened". The step
does not change it, so `fact` after the run is the same event. The error stays the step's.

Why each premise is there: `cert` is the step's own bound. `carried` says the step cannot make
the earlier event true. -/
theorem Checked.carry {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {before : Prop} {fact bad : A → M.Data → Prop} {err : Errors p}
    (cert : Checked s d False bad err)
    (carried : ∀ tr, fact (s.eval d tr).2.1 (s.eval d tr).2.2 → before) :
    Checked s d before (fun a data => fact a data ∨ bad a data) err := by
  by_cases h : before
  · exact Checked.of_holds h
  · exact cert.weaken_run False.elim fun tr hor =>
      hor.resolve_left fun hf => h (carried tr hf)

end BinaryJoltQed.Piop.Router.Slots
