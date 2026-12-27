import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Prologue
import BinaryJoltQed.Piop.Integer.Records.Proofs.PlacedParts

/-!
# The decoder pieces of the sparse plan recovered from the joint plan

Under Xbigint the verifier recovers the sparse plan of the outer prologue from the joint plan's
M form. That plan fails sparse admission in general, but its layout still has the blocks and
placement of the declared M capacities: binding the live counts keeps the P1 spans and
rectangles of the capacities, or one shared block per reserved class. That is all the decoder
inventory needs, so every reserved remainder class has its quotient and gap pieces, and the
outer stage is priced at the joint plan with no further premise.

## Main statements

* `boundLayout_blocksPlaced`: a bound layout has the blocks and placement of its capacities.
* `decodersPlanned_of_uses`, `decodersPlanned_of_arithmeticPlan`: every reserved remainder class
  of a recovered sparse plan has its decoder pieces.
* `ledgerShape_outerEvents_exactlyPricedBy_jointPlan`: the outer stage under Xbigint is exactly
  priced for the recovered sparse plan.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Hosted
open Verifier.Transcript (F128)
open Ledger.Epoch1 (coordinates)
open Integer.Records (SparsePlan MLayout arithmeticPlan sparseDrawProtocolSpec)
open Spec.Full.Epoch1 (Shape LedgerInputParts)

/-- **Binding the live counts keeps the blocks and placement of the capacities.** P1 keeps the
rank spans and rectangles of the declared capacities under the default widen mask, and the shared
layout keeps one block per reserved class, whatever the plan's slot and bit exponents.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::bind_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
theorem boundLayout_blocksPlaced (plan : Spec.BitzPlan)
    (caps live : Fin Verifier.mClassCount → ℕ) :
    (plan.boundLayout caps live).BlocksPlaced := by
  have same := plan.bound_capacities caps live
  revert same
  unfold Spec.BitzPlan.boundLayout MLayout.BlocksPlaced
  cases plan.layout with
  | primary =>
    intro same
    exact ⟨_, by rw [same]; rfl, by rw [same]; rfl⟩
  | shared width => intro _; rfl

/-- **Every reserved remainder class of a sparse plan that uses a BitZ plan has its decoder
pieces.** No admission is assumed: the plan may be the one recovered from the joint plan, whose
record and bit exponents count the Xbigint records too. Rust plans the quotient and the gap of
every remainder block (`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new`,
which rejects a decoder count other than two per such block).
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes` -/
theorem decodersPlanned_of_uses {sp : SparsePlan} {b : Spec.BitzPlan}
    {caps live : Fin Verifier.mClassCount → ℕ} (uses : sp.UsesPlan b caps live) :
    DecodersPlanned sp := by
  intro block hb decoder empty
  have placed : sp.layout.BlocksPlaced := by
    rw [uses.1]
    exact boundLayout_blocksPlaced b caps live
  have parts := Integer.Records.LeafProof.parts_of_placed placed hb
  rw [empty, decoder] at parts
  exact List.cons_ne_nil _ _ parts.symm

/-- Every reserved remainder class of a recovered sparse plan has its decoder pieces.
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::with_arithmetic` -/
theorem decodersPlanned_of_arithmeticPlan {caps live : Fin Verifier.mClassCount → ℕ}
    {b : Spec.BitzPlan} {sp : SparsePlan} (recovered : arithmeticPlan caps live b = some sp) :
    DecodersPlanned sp :=
  decodersPlanned_of_uses (usesPlan_of_arithmeticPlan recovered)

/-- **Under Xbigint the outer stage is exactly priced by its rows**, for the sparse plan `sp`
that the verifier recovers from the joint plan's M form at the declared M capacities and the
live counts `live`. This is `ledgerShape_outerEvents_exactlyPricedBy_xbigint` with its decoder
premise discharged by `decodersPlanned_of_arithmeticPlan`, so it holds with and without an M
reservation. `lengths` says that the members' windows have the lengths of the ledger's outer
members.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify_in` -/
theorem ledgerShape_outerEvents_exactlyPricedBy_jointPlan (s : Shape) (parts : LedgerInputParts)
    (on : s.configuration.xbigint = true) {jp : _root_.BinaryJoltQed.Full.JointPlan}
    (hplan : s.plan = some jp) (sp : SparsePlan) {live : Fin Verifier.mClassCount → ℕ}
    (recovered : arithmeticPlan s.core.integerCapacity live jp.toBitzPlan = some sp)
    (shapes : List MemberShape)
    (lengths : (s.ledgerShape (s.ledgerInputs parts)).outerMembers.map List.length =
      shapes.map MemberShape.windowLength) :
    ExactlyPricedBy (s.ledgerShape (s.ledgerInputs parts)).outerEvents
      ((sparseDrawProtocolSpec sp.shape.drawCount).append fun _ =>
        OracleProtocolSpec.challenge
          (Fin (coordinates (s.ledgerShape (s.ledgerInputs parts)).base.f2Groups) → F128)
          (hostProtocolSpec (outerShape (s.ledgerShape (s.ledgerInputs parts)).base.logT)
            shapes)) :=
  ledgerShape_outerEvents_exactlyPricedBy_xbigint s parts on hplan sp recovered
    (decodersPlanned_of_arithmeticPlan recovered) shapes lengths

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
