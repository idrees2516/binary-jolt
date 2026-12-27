import BinaryJoltQed.Piop.Chains.Defs.Layer

/-!
# The part of a layer's soundness that a tick uses after the openings

A shared tick uses each layer's opening, then its rounds, report and closing. The facts about the
rounds, the report and the closing (`Layer.TailSound`) do not mention the opening or the lone
form. A tick whose second opening is replaced, as in the merged tick, needs only these facts.
`Layer.Sound.tail` reads them off the full soundness of a layer.

## Main definitions

* `Layer.TailSound`: the facts about a layer's rounds, report and closing.
* `Layer.Sound.tail`: a sound layer has them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction CoreDefinitions Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X : Type}

/-- **What a layer must provide after its opening**, for the language `output` after it. These
are the fields of `Layer.Sound` other than `alone` and `opening`.
* `degrees_pos`, `degreeOf_summand_le`: every round has degree at least one, and the summand
  respects the degrees.
* `report_term`: the honest report gives the summand's value.
* `closing`: the closing reduces honest reports to `output`, under every side condition `extra`.

A tick that replaces a layer's opening by another one, such as a split opening, takes this in
place of `Layer.Sound`. -/
structure Layer.TailSound (u : Layer O X) (output : Set (X × O.Data)) : Prop where
  /-- Every round has degree at least one. -/
  degrees_pos : ∀ j, 1 ≤ u.degrees j
  /-- The summand respects the degree of every round. -/
  degreeOf_summand_le : ∀ c data j, (u.summand c data).degreeOf j ≤ u.degrees j
  /-- The honest report gives the summand's value. -/
  report_term : ∀ c point data,
    u.term c point (u.report c point data) = MvPolynomial.eval point (u.summand c data)
  /-- The closing is secure from honest reports to `output`. -/
  closing : ∀ extra : O.Data → Prop, Secure True u.closing (restrict u.reportLanguage extra)
    (restrict output extra) (restrict output extra) u.closeError

/-- **A sound layer is sound after its opening.** The facts of `Layer.TailSound` are fields of
`Layer.Sound`. -/
theorem Layer.Sound.tail {u : Layer O X} {input output : Set (X × O.Data)}
    (h : u.Sound input output) : u.TailSound output :=
  ⟨h.degrees_pos, h.degreeOf_summand_le, h.report_term, h.closing⟩

end BinaryJoltQed.Piop.Chains
