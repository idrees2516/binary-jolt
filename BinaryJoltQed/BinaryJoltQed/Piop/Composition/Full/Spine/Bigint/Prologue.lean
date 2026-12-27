import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.OuterFront
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Inputs.MFormSchedule

/-!
# The sparse prologue under Xbigint

With Xbigint on, the outer stage starts with the sparse prologue of the Xbigint version of the
BitZ front (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`). The
prologue has no Xbigint member and draws nothing for an Xbigint class:

* it walks the M blocks of the integer layout only, and draws a comparison, the decoder
  coefficients and a sign extension per M block
  (`crates/binary-jolt-verifier/src/bitz/sparse.rs:737-815`, `SparsePrologue::draw_in`);
* it rejects a decoder input of an Xbigint class, so a proof that passes has none
  (`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-721`).

So the Xbigint part of this host stage is empty: its member list is `[]`, and the prologue is
the M prologue of the front's plan. What Xbigint changes is which front the outer stage reads:
the ledger's front under Xbigint is the front of the shape's joint plan
(`Spec.Full.Epoch1.Shape.arithmeticInput`), not the M front of the selected plan. This file
proves that the outer stage's rows price, under Xbigint, the protocol that draws the prologue of
the sparse plan that the verifier recovers from the joint plan.

The M path also proves that this sparse plan passes sparse admission (`SparsePlan.Admitted`).
Under Xbigint that fact is false in general: admission asks for a positive M capacity, and for
the record and bit exponents of the M classes alone, while the joint plan's exponents count the
Xbigint records too. The pricing does not need it: it needs only that the prologue draws nothing
exactly when its ledger groups are empty. That follows from the recovery and from one layout
fact, that every reserved remainder class has its decoder pieces (`DecodersPlanned`).

## Main statements

* `ledgerShape_front_xbigint`: with Xbigint on and a joint plan, the ledger's BitZ front is the
  front of the joint plan.
* `arithmeticPlan_jointPlan_isSome`: from a joint plan whose levels pass admission, the verifier
  recovers a sparse plan at every covered live count.
* `not_admitted_of_unreserved`: with no M reservation, no sparse plan that uses a plan passes
  sparse admission.
* `DecodersPlanned`: every reserved remainder class has its decoder pieces in the sparse plan,
  proved here with sparse admission or with no M reservation, and for the plan recovered from
  the joint plan by `decodersPlanned_of_arithmeticPlan` (`Full/Spine/Bigint/JointDecoders.lean`).
* `drawCount_eq_zero_iff_of_uses`: such a sparse plan that uses the front's plan draws nothing
  exactly when the front's prologue groups have no coordinate.
* `ledgerShape_outerEvents_exactlyPricedBy_xbigint`: the outer stage's rows then price its
  protocol exactly, for the recovered sparse plan with its decoder pieces.
  `ledgerShape_outerEvents_exactlyPricedBy_jointPlan` (`Full/Spine/Bigint/JointDecoders.lean`)
  is the same statement with no decoder premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Hosted
open Verifier.Transcript (F128)
open Ledger.Epoch1 (coordinates)
open Integer.Records (SparsePlan SparseShape arithmeticPlan sparseDrawProtocolSpec)
open Ledger.Epoch1 (FrontShape)
open Ledger (sparseLoss auxiliaryVariables)
open private sparse_zero auxiliary_size from BinaryJoltQed.Piop.Composition.Epoch1.Path.Reserved
open private sparseLoss_zero from BinaryJoltQed.Piop.Composition.Proofs.Position.Front
open Spec.Full.Epoch1 (Shape LedgerInputParts)

/-- **Under Xbigint the ledger's BitZ front is the front of the joint plan**, at the declared
M capacities. Without the joint plan the shape has no Xbigint front and the outer stage runs no
prologue.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the Xbigint
front), `crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
theorem ledgerShape_front_xbigint (s : Shape) (parts : LedgerInputParts)
    (on : s.configuration.xbigint = true) {jp : _root_.BinaryJoltQed.Full.JointPlan}
    (hplan : s.plan = some jp) :
    (s.ledgerShape (s.ledgerInputs parts)).front =
      some (jp.toFrontShape s.core.integerCapacity) := by
  have arith : s.derivedFacts.xbigintArithmetic = true :=
    (Spec.Full.Epoch1.derivedFacts_xbigintArithmetic s).mpr ⟨on, by rw [hplan]; rfl⟩
  simp only [Ledger.Full.FullShape.front, Shape.ledgerShape, on, ite_true,
    Shape.arithmeticFront, arith, Option.map_some, Shape.ledgerInputs, Shape.arithmeticInput,
    hplan, Option.getD_some]
  rfl

/-- **The verifier's sparse plan uses the plan it was recovered from.** If binding the live counts
`live` to `b` at the capacities `caps` succeeds, the recovered sparse plan has `b`'s bound layout,
dimensions and levels.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::bind_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::with_arithmetic` -/
theorem usesPlan_of_arithmeticPlan {caps live : Fin Verifier.mClassCount → ℕ}
    {b : Spec.BitzPlan} {sp : SparsePlan} (recovered : arithmeticPlan caps live b = some sp) :
    sp.UsesPlan b caps live := by
  have covered := Integer.Records.arithmeticPlan_covered recovered
  unfold arithmeticPlan at recovered
  rw [ite_eq_left covered] at recovered
  obtain ⟨schedule, hs, rfl⟩ := Option.map_eq_some_iff.mp recovered
  have levels := (Spec.Full.Epoch1.toExponentSchedule_eq_some hs).1
  rcases b with ⟨kind, slots, bits, chain, rank, prime, reservation, rate⟩
  cases kind <;> exact ⟨rfl, rfl, rfl, rfl, levels.symm⟩

/-- **From the joint plan the verifier recovers a sparse plan.** If the joint plan's levels pass
admission and every live M count is at most its declared capacity, binding the live counts to the
joint plan's M form succeeds. Rust builds the integer layout from the joint plan and binds the
live counts of the M and Xbigint classes to it.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::bind_bigint_counts` -/
theorem arithmeticPlan_jointPlan_isSome {jp : _root_.BinaryJoltQed.Full.JointPlan} {xbigint : Bool}
    (admitted : jp.levelsAdmitted xbigint = true) {caps live : Fin Verifier.mClassCount → ℕ}
    (covered : ∀ j, live j ≤ caps j) :
    (arithmeticPlan caps live jp.toBitzPlan).isSome = true := by
  obtain ⟨schedule, hs⟩ :=
    Option.isSome_iff_exists.mp (jp.mFormRecovers_of_levelsAdmitted admitted).schedule
  unfold arithmeticPlan
  rw [ite_eq_left covered, hs, Option.map_some]
  rfl

/-- **With no M reservation, sparse admission fails.** A sparse plan that uses a plan `b` at the
capacities `caps` has the capacities `caps`. Sparse admission asks for a positive capacity, so it
fails when every M capacity is zero. Under Xbigint a program with Xbigint records and no M record
has a joint plan and such capacities: for it the premise `sp.Admitted` of the M pricing cannot
hold. `crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem not_admitted_of_unreserved {sp : SparsePlan} {b : Spec.BitzPlan}
    {caps live : Fin Verifier.mClassCount → ℕ} (uses : sp.UsesPlan b caps live)
    (unreserved : ∀ j, caps j = 0) : ¬sp.Admitted := by
  intro valid
  obtain ⟨op, positive⟩ := valid.1.2.1.1
  have same := congrFun (b.bound_capacities caps live) op
  rw [← uses.1] at same
  exact positive (same.trans (unreserved _))

/-- **Every reserved remainder class has its decoder pieces in the sparse plan.** For each class
block of `sp` with a decoder (`REM`, `REMW`), the plan's decoder inventory has a piece of that
class, so the prologue draws its decoder coefficients.

This is proved for a plan that passes sparse admission (`decodersPlanned_of_admitted`), for a
plan with no M reservation (`decodersPlanned_of_unreserved`), and for the sparse plan recovered
from the joint plan (`decodersPlanned_of_arithmeticPlan`). Sparse admission fails for the last
one, but its layout keeps the blocks and placement of the declared M capacities, and that is all
the decoder inventory reads (`LeafProof.parts_of_placed`).
Rust plans the two decoder sources of every reserved remainder class
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new`), and the prologue
draws one coefficient per decoder input of a class
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw_in`). -/
def DecodersPlanned (sp : SparsePlan) : Prop :=
  ∀ b ∈ sp.layout.classBlocks, SparseShape.hasDecoder b.opcode = true →
    sp.shape.piecesOf b.opcode ≠ []

/-- A sparse plan that passes sparse admission lists the quotient and gap pieces of every
remainder class. `crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes` -/
theorem decodersPlanned_of_admitted {sp : SparsePlan} (valid : sp.Admitted) :
    DecodersPlanned sp := by
  intro b hb decoder empty
  have parts := Integer.Records.LeafProof.parts valid hb
  rw [empty, decoder] at parts
  exact List.cons_ne_nil _ _ parts.symm

/-- With no M reservation the sparse plan has no class block, so it has no remainder class. -/
theorem decodersPlanned_of_unreserved {sp : SparsePlan} {b : Spec.BitzPlan}
    {caps live : Fin Verifier.mClassCount → ℕ} (uses : sp.UsesPlan b caps live)
    (unreserved : ∀ j, caps j = 0) : DecodersPlanned sp := by
  intro block hb
  have same : sp.layout.capacities = fun op => caps op.index := by
    rw [uses.1]
    exact b.bound_capacities caps live
  obtain ⟨op, mem, -⟩ := List.mem_map.mp hb
  have reserved := (List.mem_filter.mp mem).2
  rw [same] at reserved
  exact absurd (unreserved op.index) (of_decide_eq_true reserved)

/-- **The prologue draws nothing exactly when its ledger loss is zero**, for a sparse plan whose
remainder classes have their decoder pieces.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new` -/
private theorem drawCount_eq_zero_iff_loss (sp : SparsePlan) (decoders : DecodersPlanned sp) :
    sp.shape.drawCount = 0 ↔ sparseLoss sp.layout.classBlocks
      (sp.shape.auxiliary.map Integer.Records.AuxiliaryGeometry.variableCount) = 0 := by
  have block (b : Integer.Records.Block) (hb : b ∈ sp.layout.classBlocks) :
      sp.shape.blockDraws b = 0 ↔ SparseShape.hasDecoder b.opcode = false ∧
        SparseShape.comparisonDraws b = 0 ∧ SparseShape.signExtensionDraws b = 0 := by
    unfold SparseShape.blockDraws SparseShape.decoderDraws
    cases decoder : SparseShape.hasDecoder b.opcode
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.add_eq_zero_iff, true_and]
    · have pieces := List.length_pos_iff.mpr (decoders b hb decoder)
      simp only [ite_true, Bool.true_eq_false, false_and, iff_false]
      omega
  have draws (bs : List Integer.Records.Block) :
      (bs.map sp.shape.blockDraws).sum = 0 ↔ ∀ b ∈ bs, sp.shape.blockDraws b = 0 := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp [ih]
  have auxiliary : sp.shape.auxiliaryClaims = 0 ↔
      sp.shape.auxiliary.map Integer.Records.AuxiliaryGeometry.variableCount = none := by
    unfold SparseShape.auxiliaryClaims SparsePlan.shape SparsePlan.capacity
    split <;> rename_i branch <;> simp [branch]
  rw [SparseShape.drawCount, Nat.add_eq_zero_iff, auxiliary, SparseShape.sparseDraws, draws,
    sparseLoss_zero, and_comm]
  exact and_congr_right fun _ => forall_congr' fun b => forall_congr' (block b)

/-- **The prologue draws nothing exactly when its nonce row has no coordinate**, for a sparse
plan that uses the front's plan at the front's capacities and some live counts, and whose
remainder classes have their decoder pieces. Unlike `Full.drawCount_eq_zero_iff`, sparse
admission is not assumed, since it fails for the sparse plan recovered from the joint plan.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new` -/
theorem drawCount_eq_zero_iff_of_uses (sp : SparsePlan) (f : FrontShape)
    {live : Fin Verifier.mClassCount → ℕ} (uses : sp.UsesPlan f.plan f.capacities live)
    (decoders : DecodersPlanned sp) :
    sp.shape.drawCount = 0 ↔ coordinates f.prologueGroups = 0 := by
  have caps : f.layout.capacities = sp.layout.capacities := by
    rw [uses.1, Spec.BitzPlan.bound_capacities, FrontShape.layout, Spec.BitzPlan.toMLayout]
    cases f.plan.layout with
    | primary => exact Integer.Records.MLayout.capacity_map _ _ rfl
    | shared => rfl
  have aux := auxiliary_size sp f uses
  have empty : coordinates f.auxiliaryGroups = 0 ↔ auxiliaryVariables f.plan = none := by
    unfold FrontShape.auxiliaryGroups FrontShape.auxiliary auxiliaryVariables
    cases f.plan.levels with
    | nil => exact iff_of_true rfl rfl
    | cons x xs =>
      cases xs with
      | nil => exact iff_of_true rfl rfl
      | cons y ys => simp [Ledger.Epoch1.group_coordinates, Ledger.GroupKind.len]
  symm
  rw [FrontShape.prologueGroups, Ledger.Epoch1.coords_append, Nat.add_eq_zero_iff, empty,
    sparse_zero, drawCount_eq_zero_iff_loss sp decoders, sparseLoss_zero, aux, and_comm]
  simp only [FrontShape.blocks, Integer.Records.MLayout.classBlocks, caps, List.forall_mem_map,
    SparseShape.comparisonDraws, SparseShape.signExtensionDraws]

/-- **Under Xbigint the outer stage is exactly priced by its rows.** Take the sparse plan `sp`
that the verifier recovers from the joint plan's M form at the declared M capacities and the live
counts `live` (`arithmeticPlan_jointPlan_isSome` gives one when the joint plan's levels pass
admission), and whose remainder classes have their decoder pieces (`DecodersPlanned`). The outer
stage's rows price the protocol that draws `sp`'s prologue coefficients, then the F2 point and
the hosted batch with the members `shapes`.

How to read it: Xbigint adds no member to the prologue, so the protocol is the one of the M
front, read at the joint plan. Sparse admission of `sp` is not assumed: it fails in general under
Xbigint (`not_admitted_of_unreserved`), and the pricing needs only
`drawCount_eq_zero_iff_of_uses`. `decodersPlanned_of_arithmeticPlan` discharges `decoders` for
every recovered plan, and `ledgerShape_outerEvents_exactlyPricedBy_jointPlan` is this statement
without it. `lengths` says that the members' windows have the lengths of the ledger's outer
members.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify_in` -/
theorem ledgerShape_outerEvents_exactlyPricedBy_xbigint (s : Shape) (parts : LedgerInputParts)
    (on : s.configuration.xbigint = true) {jp : _root_.BinaryJoltQed.Full.JointPlan}
    (hplan : s.plan = some jp) (sp : SparsePlan) {live : Fin Verifier.mClassCount → ℕ}
    (recovered : arithmeticPlan s.core.integerCapacity live jp.toBitzPlan = some sp)
    (decoders : DecodersPlanned sp) (shapes : List MemberShape)
    (lengths : (s.ledgerShape (s.ledgerInputs parts)).outerMembers.map List.length =
      shapes.map MemberShape.windowLength) :
    ExactlyPricedBy (s.ledgerShape (s.ledgerInputs parts)).outerEvents
      ((sparseDrawProtocolSpec sp.shape.drawCount).append fun _ =>
        OracleProtocolSpec.challenge
          (Fin (coordinates (s.ledgerShape (s.ledgerInputs parts)).base.f2Groups) → F128)
          (hostProtocolSpec (outerShape (s.ledgerShape (s.ledgerInputs parts)).base.logT)
            shapes)) := by
  refine outerEvents_exactlyPricedBy _ ?_ shapes lengths
  rw [ledgerShape_front_xbigint s parts on hplan, Option.map_some, Option.getD_some]
  exact sparseEvents_exactlyPricedBy _ _
    (drawCount_eq_zero_iff_of_uses sp _ (usesPlan_of_arithmeticPlan recovered) decoders)

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
