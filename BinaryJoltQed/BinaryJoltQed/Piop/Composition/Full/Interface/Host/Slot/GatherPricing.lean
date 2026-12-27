import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.GapPricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Pricing

/-!
# Exact pricing of the slot section with a closing gather

The slot section of the ledger (`FullShape.slotEvents`) holds the gather registrations
(`FullShape.slotRegistrationRows`), then the rows of `router.slots`
(`FullShape.routerSlotsRows`). Rust runs the registrations in `read_body` before the slot batch:
M's gathers (`verifier/commitments/stream.rs::read_body`), the binary
products (`RegisteredProduct::register`), then per occupied crossing family its value point
(`ValuePoint::draw`), its values and its gather (`register`). It then runs the slot batch
(`slots::verify_stream`).

## Where the lane pair and the mix sit

The slot batch draws the lane pair
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`) and then the mix
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`) before its 17 rounds. With a
closing gather, Rust's grinding phase of that gather accounts for both draws: the phase's groups
are the gather's coefficients widened by the two lane coordinates, then a group of the two mix
coordinates
(`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`). The gather
itself squeezes only its own coefficients, and leaves the lane pair and the mix to the slot
reader (`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::gather_lambdas`).

The ledger lists the closing gather as one squeeze with two parts
(`Ledger.Epoch1.gatherParts`), so two nodes: the first prices the gather's coefficients together
with the lane pair, the second prices the mix. The lane pair has no node of its own, and no cut of
the event list separates it from the gather's coefficients. The ledger's cut between the
registrations and `router.slots` is therefore the only cut at which both sides are exactly
priced, and it puts the lane pair and the mix inside the registration.

At that cut the registration's wire is `FullShape.slotRegistrationSpec`: per gather phase one
vector per ledger part, so the closing gather draws its coefficients and the lane pair as one
vector, then the mix as a second. The slot batch after it is `slotRoundsSpec`, its 17 rounds.
Rust draws the gather's coefficients and the lane pair with separate squeezes. Reading them as
one vector is the same step as reading the gather's scalar squeezes as one vector, which the
product registration already takes (`productRegistrationLengths`).

## Main definitions

* `mRegistrationSpec`, `crossingRegistrationSpec`: the wires of M's registration and of one
  crossing family's registration.
* `FullShape.slotRegistrationSegments`: the registrations, each with its ledger rows and wire.
* `FullShape.slotRegistrationSpec`: the wire of the registrations, at the ledger's cut.

## Main results

* `FullShape.slotRegistrationRows_eq_segments`: the registration rows are those of the segments.
* `slotRegistration_exactlyPricedBy`: the registration rows price the registrations exactly,
  the crossing values included.
* `slotEvents_exactlyPricedBy_open`: without a closing gather the slot section prices the
  registrations followed by the slot batch exactly.
* `slotEvents_exactlyPricedBy_closing`: with a closing gather the slot section prices the
  registrations, closed by the lane pair and the mix, followed by the slot rounds exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (BridgePlan ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (FullShape lift)
open VirtualOperands (ExitShape)

/-! ### Phases and their vectors -/

/-- **A phase with nonempty parts prices one vector per part.** The lifted draw has one node
per part (`length_ledgerNodes_liftDraw`), and each vector has some coordinate. -/
theorem exactlyPricedBy_liftPhase (site : Ledger.Epoch1.Site) {guard : Ledger.Epoch1.Guard}
    (priced : guard.priced = true) (parts : List (List ChallengeGroup))
    (pos : ∀ part ∈ parts, coordinates part ≠ 0) :
    ExactlyPricedBy (lift (Ledger.Epoch1.draw site guard parts))
      (challengesThen (parts.map coordinates) OracleProtocolSpec.done) := by
  have run := exactlyPricedBy_challengesThen (parts.map coordinates)
    (e₁ := lift (Ledger.Epoch1.draw site guard parts)) ?pos ?count exactlyPricedBy_done
  · rwa [List.append_nil] at run
  case pos =>
    simp only [List.mem_map]
    rintro n ⟨part, mem, rfl⟩
    exact pos part mem
  case count =>
    rw [length_ledgerNodes_liftDraw site priced parts pos, List.length_map]

/-- Each part of a crossing family's gather phase draws some coordinate. -/
theorem coordinates_crossingGatherParts (closing : Bool) :
    ∀ part ∈ Ledger.Epoch1.gatherParts [] 3 closing, coordinates part ≠ 0 := by
  cases closing <;>
    simp [Ledger.Epoch1.gatherParts, coordinates_group, GroupKind.len]

/-! ### The registrations -/

/-- **The wire of M's registration**: the membership point, then the gather coefficients.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
def mRegistrationSpec (bridge : BridgePlan) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin bridge.logRecords → F128)
    (OracleProtocolSpec.challenge (Fin (bridge.endpointCount + 2) → F128)
      OracleProtocolSpec.done)

/-- **The number of values a crossing family sends**: the trace value and the two old words,
and for stores the increment.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def crossingValueFields : Spec.StraddleFamily → ℕ
  | .load => 3
  | .store => 4

/-- **The wire of one crossing family's registration**: the value point, the values the prover
sends, then one vector per part of the gather phase. The closing family's gather phase has a
second part, the mix, and its first part takes the lane pair after the three coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::draw`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
def crossingRegistrationSpec (family : Spec.StraddleFamily) (records : ℕ)
    (closing : Bool) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin (Ledger.Epoch1.straddleValueWidth family records) → F128)
    (OracleProtocolSpec.message (Fin (crossingValueFields family) → F128) fun _ =>
      challengesThen ((Ledger.Epoch1.gatherParts [] 3 closing).map coordinates)
        OracleProtocolSpec.done)

/-- **M's registration rows price its wire exactly.** -/
theorem mRegistration_exactlyPricedBy (bridge : BridgePlan) :
    ExactlyPricedBy
      (lift (Ledger.Epoch1.draw .membership (.phase 1) [group (.point bridge.logRecords) 0] ++
        Ledger.Epoch1.plainLinear .gather (bridge.endpointCount + 2)))
      (mRegistrationSpec bridge) := by
  have gather := exactlyPricedBy_lift_sharedDraw .gather (guard := .plain)
    (group (.linear (bridge.endpointCount + 2)) 0) [] rfl exactlyPricedBy_done
  have both := exactlyPricedBy_lift_sharedDraw .membership (guard := .phase 1)
    (group (.point bridge.logRecords) 0) [] rfl gather
  rw [List.append_nil, coordinates_group, coordinates_group] at both
  rw [Ledger.Full.lift_append]
  exact both

/-- **A crossing family's registration rows price its wire exactly.** The identity check and the
absorbed terms take no node, and the prover's values take no draw.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem crossingRegistration_exactlyPricedBy (family : Spec.StraddleFamily)
    (records : ℕ) (closing : Bool) :
    ExactlyPricedBy
      (lift (Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
          [group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
        [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
        Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
          (Ledger.Epoch1.gatherParts [] 3 closing)))
      (crossingRegistrationSpec family records closing) := by
  have gather := exactlyPricedBy_liftPhase (.straddleGather family) (guard := .phase 1) rfl _
    (coordinates_crossingGatherParts closing)
  have terms := gather.of_length_eq
    (e' := lift [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
      lift (Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
        (Ledger.Epoch1.gatherParts [] 3 closing))) (by rw [ledgerNodes_append]; rfl)
  have both := exactlyPricedBy_lift_sharedDraw (.straddleValue family) (guard := .phase 1)
    (group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0) [] rfl
    (ExactlyPricedBy.message (X := Fin (crossingValueFields family) → F128) fun _ => terms)
  rw [coordinates_group] at both
  rw [Ledger.Full.lift_append, Ledger.Full.lift_append, List.append_assoc]
  exact both

namespace FullShape

variable (full : FullShape)

/-- **The registrations of the slot section, each with its ledger rows and its wire**, in
Rust's order: M's gathers, each occupied binary product's gather phase, then each occupied
crossing family's value point, values and gather phase. A gather phase draws one vector per
ledger part. -/
def slotRegistrationSegments : List (List Ledger.Full.Event × OracleProtocolSpec) :=
  full.base.reserved.toList.map (fun bridge =>
      (lift (Ledger.Epoch1.draw .membership (.phase 1) [group (.point bridge.logRecords) 0] ++
          Ledger.Epoch1.plainLinear .gather (bridge.endpointCount + 2)),
        mRegistrationSpec bridge)) ++
    full.base.products.map (fun (product, dims) =>
      (lift (Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
          (Ledger.Epoch1.gatherParts (group (.point dims.recordBits) 0) 5
            (full.base.finalProduct = some product))),
        challengesThen ((productGatherParts dims.recordBits
          (full.base.finalProduct = some product)).map coordinates) OracleProtocolSpec.done)) ++
    full.base.crossings.map (fun (family, records) =>
      (lift (Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
            [group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
          [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
          Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
            (Ledger.Epoch1.gatherParts [] 3 (full.base.finalCrossing = some family))),
        crossingRegistrationSpec family records (full.base.finalCrossing = some family)))

/-- **The wire of the gather registrations at the ledger's cut.** The registrations run one
after another. With a closing gather, its last vectors are the lane pair, drawn with its
coefficients, and the mix: the two draws that Rust's slot batch makes first
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, the lane pair;
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, the mix) and that the gather's
phase accounts for (`crates/binary-jolt-verifier/src/grinding/phase.rs:138`). -/
def slotRegistrationSpec : OracleProtocolSpec :=
  appendAll ((slotRegistrationSegments full).map Prod.snd) OracleProtocolSpec.done

/-- **The registration rows are the rows of the segments, in order.** -/
theorem slotRegistrationRows_eq_segments :
    slotRegistrationRows full = (slotRegistrationSegments full).flatMap Prod.fst := by
  simp only [slotRegistrationRows, slotRegistrationSegments, lift, List.map_append,
    List.map_flatMap, List.flatMap_append, List.flatMap_map]

end FullShape

/-- **The registration rows price the registrations exactly**, the crossing values included. M's
membership point and coefficients, each product's gather phase and each crossing family's value
point and gather phase take one node per vector; the identity check, the absorbed terms and the
prover's values take none.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (from
`register_integer` to the last crossing gather at line 245) -/
theorem slotRegistration_exactlyPricedBy (full : FullShape) :
    ExactlyPricedBy (FullShape.slotRegistrationRows full)
      (FullShape.slotRegistrationSpec full) := by
  rw [FullShape.slotRegistrationRows_eq_segments]
  refine exactlyPricedBy_appendAll _ fun x mem => ?_
  simp only [FullShape.slotRegistrationSegments, List.mem_append, List.mem_map] at mem
  rcases mem with (⟨bridge, -, rfl⟩ | ⟨⟨product, dims⟩, -, rfl⟩) |
    ⟨⟨family, records⟩, -, rfl⟩
  · exact mRegistration_exactlyPricedBy bridge
  · exact exactlyPricedBy_liftPhase _ rfl _ (coordinates_productGatherParts _ _)
  · exact crossingRegistration_exactlyPricedBy family records _

/-! ### The registrations and the slot batch as one block -/

section Block

variable {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
  {d : Schedule.CycleJoinStage I B σ}

/-- **Without a closing gather the slot section prices the registrations, then the slot batch,
exactly.** No gather phase accounts for the lane pair or the mix, so the registrations end with
the last gather's own coefficients and the slot batch makes its 19 draws.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the registrations
and the call of `slots::verify_stream`) -/
theorem slotEvents_exactlyPricedBy_open (h : SlotBatchHasShape d)
    (noClosing : full.base.gathered = false) :
    ExactlyPricedBy full.slotEvents
      ((FullShape.slotRegistrationSpec full).append fun _ => d.preSpec) := by
  rw [FullShape.slotEvents_eq]
  exact (slotRegistration_exactlyPricedBy full).append fun _ =>
    routerSlotsRows_exactlyPricedBy full h noClosing

/-- **With a closing gather the slot section prices the registrations, closed by the lane pair
and the mix, then the slot rounds, exactly.** The closing gather's phase accounts for the lane
pair with its coefficients and for the mix, so these two draws end the registrations, and the
slot batch after them is its 17 rounds.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem slotEvents_exactlyPricedBy_closing (closing : full.base.gathered = true)
    (exit : ExitShape) :
    ExactlyPricedBy full.slotEvents
      ((FullShape.slotRegistrationSpec full).append fun _ => slotRoundsSpec exit) := by
  rw [FullShape.slotEvents_eq]
  exact (slotRegistration_exactlyPricedBy full).append fun _ =>
    routerSlotsRows_exactlyPricedBy_rounds full closing exit

end Block

end BinaryJoltQed.Piop.Composition.Full
