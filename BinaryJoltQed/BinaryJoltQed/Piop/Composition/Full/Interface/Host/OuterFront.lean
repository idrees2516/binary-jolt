import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Path.Reserved
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.OuterPricing

/-!
# The sparse prologue of the outer stage draws what its nonce row prices

With a BitZ front, Spartan's outer stage starts with the sparse prologue. The protocol draws the
sparse and auxiliary coefficients as one vector of `SparseShape.drawCount` entries
(`Integer.Records.sparseDrawProtocolSpec`), for the sparse plan that the verifier recovers from
the admitted BitZ plan at the declared capacities and live counts
(`Integer.Records.arithmeticPlan`). The ledger prices that vector with one nonce row, present
when the front's prologue groups (`FrontShape.prologueGroups`) have a coordinate.

The two agree on when the prologue draws nothing: no decoder piece, no comparison, no sign
extension and no auxiliary commitment. This is the one fact the pricing needs: a vector with one
entry or more is one priced challenge, and an empty vector is none. Rust grinds the prologue's
nonce only when its loss is positive
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`) and then draws
the coefficients in
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` and `AuxDraw::new`
(`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new`).

## Main results

* `drawCount_eq_zero_iff`: the recovered sparse plan draws nothing exactly when the ledger
  front's prologue groups have no coordinate.
* `outerEvents_exactlyPricedBy_sparse`: the outer stage with a BitZ front is exactly priced by
  its rows, the prologue drawing the recovered plan's coefficients.
* `ledgerShape_front`: without Xbigint and with an M reservation, the ledger shape of a full
  shape has the M front of the selected plan.
* `ledgerShape_outerEvents_exactlyPricedBy`: for that front, the plan the verifier recovers
  exists and prices the outer stage exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Hosted
open Verifier.Transcript (F128)
open Ledger.Epoch1 (coordinates FrontShape)
open Ledger.Full (FullShape)
open Integer.Records (SparsePlan arithmeticPlan sparseDrawProtocolSpec)
open Epoch1.CrossingRegistration.AdmittedShape (frontOf)
open private sparse_alignment from BinaryJoltQed.Piop.Composition.Epoch1.Path.Reserved

/-- **The prologue draws nothing exactly when its nonce row has no coordinate.** Take a sparse
plan `sp` that passes sparse admission and that uses the front's BitZ plan at the front's
capacities and some live counts. Then its prologue draws no coefficient exactly when the groups
that the ledger's nonce row prices have no coordinate. Both sides are empty exactly when no
block has a decoder piece, a comparison or a sign extension and the plan has no auxiliary
commitment.

`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new` -/
theorem drawCount_eq_zero_iff (sp : SparsePlan) (front : FrontShape)
    {live : Fin Verifier.mClassCount → ℕ} (valid : sp.Admitted)
    (uses : sp.UsesPlan front.plan front.capacities live) :
    sp.shape.drawCount = 0 ↔ coordinates front.prologueGroups = 0 :=
  (sparse_alignment sp front valid uses).1.symm

/-- **The outer stage with a BitZ front is exactly priced by its rows.** The protocol draws the
`sp.shape.drawCount` coefficients of the sparse prologue, then the F2 point and the hosted batch
with the members `shapes`.

* `front` names the BitZ front of the full shape.
* `valid` and `uses` say that `sp` passes sparse admission and uses the front's plan at its
  capacities, as for the plan the verifier recovers
  (`Epoch1.PackingAdapter.sparse_admitted`).
* `lengths` says that the members' windows have the lengths of the ledger's outer members.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem outerEvents_exactlyPricedBy_sparse (full : FullShape) {front : FrontShape}
    (hfront : full.front = some front) (sp : SparsePlan) {live : Fin Verifier.mClassCount → ℕ}
    (valid : sp.Admitted) (uses : sp.UsesPlan front.plan front.capacities live)
    (shapes : List MemberShape)
    (lengths : full.outerMembers.map List.length = shapes.map MemberShape.windowLength) :
    ExactlyPricedBy full.outerEvents
      ((sparseDrawProtocolSpec sp.shape.drawCount).append fun _ =>
        OracleProtocolSpec.challenge (Fin (coordinates full.base.f2Groups) → F128)
          (hostProtocolSpec (outerShape full.base.logT) shapes)) := by
  refine outerEvents_exactlyPricedBy full ?_ shapes lengths
  rw [hfront, Option.map_some, Option.getD_some]
  exact sparseEvents_exactlyPricedBy front _ (drawCount_eq_zero_iff sp front valid uses)

/-- **Without Xbigint, the ledger's BitZ front is the M front of the selected plan.** With an M
reservation and a selected BitZ plan `b`, the full shape's ledger front is `frontOf` at the
shape's M capacities and `b`, with the zero auxiliary inputs of `Shape.mTable`.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem ledgerShape_front (s : Spec.Full.Epoch1.Shape) (inputs : Spec.Full.Epoch1.LedgerInputs)
    (off : s.configuration.xbigint = false) {p : Spec.IntegerPlacement} {b : Spec.BitzPlan}
    (hp : s.core.placement.integer = some p) (hb : s.core.bitzPlan = some b) :
    (s.ledgerShape inputs).front = some (frontOf s.core ⟨⟨0, 0⟩, 0, []⟩ b) := by
  simp only [FullShape.front, Spec.Full.Epoch1.Shape.ledgerShape, off, Bool.false_eq_true,
    ite_false, Ledger.Epoch1.ReplayShape.front, Spec.Full.Epoch1.Shape.ledgerBase,
    Spec.Full.Epoch1.Shape.mTable, hp, hb]

/-- **The outer stage of a full shape without Xbigint is exactly priced by its rows.** With an M
reservation, a selected BitZ plan `b` and an admitted instance `i` of the shape's epoch-1
projection, the verifier recovers a sparse plan from `b` at the declared capacities and live
counts. The outer stage's rows price the protocol that draws that plan's prologue
coefficients, then the F2 point and the hosted batch with the members `shapes`.

* `lengths` says that the members' windows have the lengths of the ledger's outer members.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem ledgerShape_outerEvents_exactlyPricedBy (s : Spec.Full.Epoch1.Shape)
    (inputs : Spec.Full.Epoch1.LedgerInputs) (off : s.configuration.xbigint = false)
    {p : Spec.IntegerPlacement} {b : Spec.BitzPlan}
    (hp : s.core.placement.integer = some p) (hb : s.core.bitzPlan = some b)
    (i : Spec.Epoch1.Instance s.core) (shapes : List MemberShape)
    (lengths : (s.ledgerShape inputs).outerMembers.map List.length =
      shapes.map MemberShape.windowLength) :
    ∃ sp : SparsePlan, arithmeticPlan s.core.integerCapacity i.header.integerCount b = some sp ∧
      ExactlyPricedBy (s.ledgerShape inputs).outerEvents
        ((sparseDrawProtocolSpec sp.shape.drawCount).append fun _ =>
          OracleProtocolSpec.challenge
            (Fin (coordinates (s.ledgerShape inputs).base.f2Groups) → F128)
            (hostProtocolSpec (outerShape (s.ledgerShape inputs).base.logT) shapes)) := by
  obtain ⟨sp, recovered, _, _, valid, uses⟩ := Epoch1.PackingAdapter.sparse_admitted i hb
  exact ⟨sp, recovered, outerEvents_exactlyPricedBy_sparse _ (ledgerShape_front s inputs off hp hb)
    sp valid uses shapes lengths⟩

end BinaryJoltQed.Piop.Composition.Full
