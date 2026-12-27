import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Conjunction
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Coverage
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Coverage
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
import BinaryJoltQed.Piop.Integer.Records.Proofs.VerifiedDigits

/-!
# Membership through coverage registration

Coverage registration reduces class membership to one sum over the gathers of M.
The slot prefix tests that sum with the pointer that the data selects. One-hot
pointer digits supply such a pointer before any coverage challenge.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Classical Ledger Ledger.Epoch1 Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots (Checked Errors)
open Memory.Bytecode.HostComposition (errors)
open Commitment (reader)
open PathBudget (atNode coverageNodes coverageUniform)
open private Integer.Bridge.gather_on_live Integer.Bridge.endpoint_live from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured
open private Integer.Records.RecordPlacement.selected_cycle from
  BinaryJoltQed.Piop.Integer.Records.Proofs.VerifiedDigits

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows


variable {B : OracleBundle}

/-- One-hotness supplies a route for the analysis of the gathers. This route is selected
from the sheet cells before any coverage challenge. -/
theorem pointer_exists (v : BridgeView B) (d : B.Data)
    (hot : v.pointer.OneHot v.live d) : ∃ π, PointersAgree v d π := by
  have selected := Integer.Records.RecordPlacement.selected_cycle v d hot
  let cycle := fun r => (selected r).choose
  refine ⟨fun j => if h : j < 2 ^ v.logRecords then (cycle ⟨j, h⟩).val else 0, ?_⟩
  exact fun r _ => ⟨cycle r, by simp only [dite_eq_left r.isLt], (selected r).choose_spec.2⟩

/-- The slot prefix checks a sum. Its sign is opposite to the discrepancy used by
coverage registration, which subtracts the virtual claim from the reported value. -/
theorem coverage_of_sum (v : BridgeView B) (d : B.Data) (π : ℕ → ℕ)
    (agree : PointersAgree v d π) (out : Coverage v)
    (zero : ((mGathers v
      (gatherWeight v.registration v.live out.membershipPoint out.coefficients)
      out.gatherValues π).map fun g => g.residual v.logT d).sum = 0) :
    (out, d) ∈ coverageSumLanguage v := by
  have live := Integer.Bridge.gather_on_live v out.membershipPoint out.coefficients
    (Integer.Bridge.endpoint_live v)
  have virtual : VirtualAgreesWithTrace v d := fun _ _ _ _ => rfl
  change coverageResidual v out d = 0
  rw [coverageResidual, Finset.sum_sub_distrib, sub_eq_zero]
  rw [mGathers, List.map_ofFn, List.sum_ofFn] at zero
  simp only [Function.comp_apply, Router.Slots.Virtual.RoutedGather.residual, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_sub_distrib, sub_eq_zero] at zero
  exact zero.symm.trans (Finset.sum_congr rfl fun source _ =>
    pair_mGather v _ π source d agree virtual (live source))

/-- The registration draws reduce coverage to the sum of the M gather residuals.
The membership point costs zero when the reservation has just one rank. -/
theorem coverage_checked (v : BridgeView B) (d : B.Data) (π : ℕ → ℕ)
    (agree : PointersAgree v d π) :
    Checked (coverageProtocol v v.registration.endpointValues) d
      ((v.registration.endpointValues, d) ∈ coverageInputLanguage v)
      (fun out data => data = d ∧ ((mGathers v
        (gatherWeight v.registration v.live out.membershipPoint out.coefficients)
        out.gatherValues π).map fun g => g.residual v.logT data).sum = 0)
      (PathBudget.atNode (PathBudget.coverageUniform v.logRecords v.registration.endpointCount)
        (PathBudget.coverageNodes v.logRecords)) := by
  rw [PathBudget.coverage_price_eq]
  have sound := coverageSum_round_by_round_sound v
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  refine Checked.of_sound (s := coverageProtocol v) (a := v.registration.endpointValues)
    (d := d) sound id ?_
  intro tr h
  exact coverage_of_sum v _ π (h.1.symm ▸ agree) _ h.2

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))

include occupied in
/-- Bind the membership point and the coefficient vector to the slot proof.
The selected pointer indexes the residual even when the public script uses a
different pointer. A fact `S` that the suffix proves passes through coverage. -/
theorem coverage_prefix (S : Prop) [u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec front)]
    (selected : ℕ → ℕ) (agree : PointersAgree v d selected)
    (later : ∀ cov : Coverage v,
      let r := replay i a
      let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
        (rows r.slotEvents).map Prod.snd
      let tail := CoveredCycles.moves front
      let weights := gatherWeight v.registration v.live cov.membershipPoint cov.coefficients
      @Checked B .empty Unit tail.spec ⟨tail.uniform⟩
        (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
        (((mGathers v weights cov.gatherValues selected).map fun g => g.residual v.logT d).sum = 0 ∧
          S) (fun _ _ => True) (atNode tail.uniform ((PublicRows.slotRows s).map Prod.snd ++
          (reservedNodes s).drop pre.length))) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    Checked (ReboundCoverage.bindCoverage front fit pointer route c access seed) d
      ((v.registration.endpointValues, d) ∈ coverageInputLanguage v ∧ S) (fun _ _ => True)
      (atNode u.uniform ((reservedNodes s).drop before.length)) := by
  intro r before
  let tail := CoveredCycles.moves front
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ua : Choreo.HasUniformChallenges (coverageProtocolSpec v.logRecords v.registration.endpointCount) :=
    ⟨coverageUniform v.logRecords v.registration.endpointCount⟩
  rw [coverage_nodes_cut i a front c occupied,
    coverage_price_split v.logRecords v.registration.endpointCount tail.uniform u.uniform]
  refine CrossingRegistration.rbrTree_change_sampler (u := @Choreo.HasUniformChallenges.append
    (coverageProtocolSpec v.logRecords v.registration.endpointCount) (fun _ => tail.spec)
    ua (fun _ => ub)) (v := u) ?_
  refine Checked.bind_evaluated (q := tail.spec)
    (s := coverageProtocol v v.registration.endpointValues)
    (k := fun cov => CoveredCycles.afterCoverage front fit pointer route cov c access seed)
    (post := fun _ _ => True)
    (cost := atNode tail.uniform ((PublicRows.slotRows s).map Prod.snd ++
      (reservedNodes s).drop (before ++ (rows r.slotEvents).map Prod.snd).length))
    (checked_with_fixed S (coverage_checked v d selected agree)) ?_
  intro tr _
  rw [ReboundCoverage.draws]
  exact (later _).weaken (fun zero => ⟨⟨rfl, zero.1⟩, zero.2⟩) (fun _ _ h => h)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
