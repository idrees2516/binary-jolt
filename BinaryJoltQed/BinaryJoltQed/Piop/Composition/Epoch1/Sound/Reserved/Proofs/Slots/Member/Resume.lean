import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.CycleJoin
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Folds
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Router
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Scale
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.SourceTerminal

/-!
# Carrying the reserved slot return through the cycle draws

Only evaluated, passing histories reach the memory continuation. The first
check identifies the split that supplied the cycle statement. The suffix
must justify the joined opening and the RAM fields on the original datum,
along with any earlier store claim from the grouped exchange.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberResume

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Router.Slots.Virtual (VirtualOutput honestPortFields)
open PathBudget (atNode)
open private CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter
open private CrossingRegistration.cycle_wire from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private CrossingRegistration.staged_split from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot
open private Router.Slots.Checked.rejected from
  BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- The checked cycle batch followed by the suffix tests virtual output validity and `prior`.
The suffix premise covers every accepting cycle transcript with the expected statement, scale
and split. On each, the suffix must test the retained claims (`LivePost`), the port equality
and `prior`. The composed run then tests that `(v, d)` lies in the virtual output language,
together with `prior`. The checked cycle rows precede the pointer certificate and memory rows.
A rejected split consumes no part of the error bound. -/
theorem resume (c : PointerCertificateView b) (access : FrontAccess front)
    (seed d : B.Data) (prior : Prop)
    (pack : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape)
    (r : ReplayShape) (ns : List Ledger.Epoch1.Node) :
    let m := CoveredCycles.joined front fit pointer route cov xs
    let h := m.toJoinHost
    let src := CoveredCycles.integer front fit pointer route cov xs
    let stmt := cast pack v
    let q := CoveredCycles.remaining front
    letI : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    let ports := v.port = honestPortFields b.logT h.registered.gathers h.exit v.alpha v.prefixPoint d
    CycleDimensions h r →
    (∀ tr : OracleTranscript src.checked.checkedSpec,
      let out := (src.checked.run stmt).eval d tr
      let y := out.2.1
      (∀ chk ∈ out.1, chk.holds = true) →
      y.after.output.linked.statement = stmt →
      h.native.view stmt = Join.cycleInput b.admitted v.toOutput →
      h.registered.ofOutput v = some (h.joined stmt) →
      (h.crossingPrefix y.after).map (fun e => (e.ram, e.alpha)) =
        h.registered.ram.map (fun g => (g, v.alpha)) →
      Checked ((withInteger m src c front access y).run q.spec
        (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs y)) d
        ((LivePost src.checked y d ∧ ports) ∧ prior) (fun _ _ => True) (atNode q.uniform ns)) →
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs stmt) d
      ((v, d) ∈ Router.Slots.Virtual.outputLanguage (CoveredCycles.routing p)
        h.registered.gathers h.exit ∧ prior) (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform
        ((checkedCycleEvents r).flatMap Event.nodes ++ ns)) := by
  intro m h src stmt q ports dims next
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have run := CoveredCycles.follows front fit pointer route cov c access seed xs stmt
  have runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  by_cases ok : h.registered.splits (h.slots stmt) = true
  · obtain ⟨slot, split⟩ := MemberScale.projected front fit pointer route cov xs pack v ok
    have term := MemberSources.terminal front fit pointer route cov xs
      (MemberRouter.routers_terminal p _)
    have first := CrossingRegistration.carry_checked
      (MemberFolds.checked_output front fit pointer route cov xs pack v d
        (MemberSources.trace_eq p d) (nodeError (phaseLoss r.linkGroups)) term split) prior
    rw [src.checked.cycle_weight_error_eq dims] at first
    rw [← cycleRows_nodes]
    refine checked_split_at_batch (b := q.spec) (wire := (CoveredCycles.localTail front).spec)
      (src.checked.run stmt) src.checked.checkedPhases (withInteger m src c front access)
      runs run d _ ns
      (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) ns)
      first ?_
    intro tr out passed
    have same : out.2.2 = d := CrossingRegistration.cycle_data src.checked stmt d tr
    have wire : out.2.1.after.output.linked.statement = stmt :=
      (CrossingRegistration.cycle_wire src.checked stmt d tr passed).1
    rw [same]
    exact next tr passed wire slot split
      (MemberScale.ram_scale front fit pointer route cov xs v out.2.1.after (by rw [wire]; exact split))
  · exact ⟨Router.Slots.Checked.rejected fun tr success =>
      ok (CrossingRegistration.staged_split src.checked stmt (withInteger m src c front access)
        run d tr success.1)⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberResume
