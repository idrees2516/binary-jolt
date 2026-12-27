import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Obligations
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Coverage
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Prefix
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.SlotInput
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Reduction

/-!
# The shared tree after the sparse report

After the joint outer report the reserved verifier runs coverage, the grouped slot
exchange, the cycle join, memory, bytecode and the final openings. One certificate
on that suffix proves four facts about the report. The slot input is valid, the
reported endpoints pass coverage, the advice tensors hold and the pending auxiliary
opening holds. The outer, membership, sparse and arithmetic blocks all use it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.PostReport

open Interactive Interaction PFunctor Verifier.Transcript Hosted Integer Integer.Bridge
open Integer.Records (SparseOutput)
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Reduce.Ports (PortClaimsHold)
open Spec.Epoch1 (Shape Instance)
open PathBudget (atNode)

variable {s : Shape} {i : Instance s} (k : PackedInput.Input i)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)

/-- The four facts that the suffix after the joint outer report establishes.

The slot input is in the slot language of the placed routing. That routing reads the placed crossing
rows, as the grouped slot exchange does. The registered endpoint values pass coverage. Each equals
its weighted claim on the virtual source it names. Class membership holds on every record in use.
The advice tensor claims hold on the committed table. The last opening, with its pending auxiliary
partials, holds. -/
def Facts (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes)
    (d : (reader).bundle.Data) : Prop :=
  let reb := (setup).rebind split x output
  let v := reb.order.registeredView
  let batch := Prologue.ofSparse (reader).queries split x
  (slotInput (domain := ⟨(setup).bridge.logT⟩) (shapes := batch.batch.shapes) output, d) ∈
      Router.Slots.inputLanguage (CoveredCycles.routing (setup).placed) ∧
    (v.registration.endpointValues, d) ∈ coverageInputLanguage v ∧
    PortClaimsHold (committedTable v) d
      (reb.layout.front.endpoints.advice.map (reb.layout.physical.adviceClaim (committedTable v))) ∧
    reb.access.opening.Holds d

/-- One certificate on the suffix after the joint outer report proves `Facts`.

The certificate holds at every datum. If `Facts` fails, the verifier accepts with at most the
reserved budget from the first position after the outer report. The only premise is `conf`.
It says the bridge bytecode and the placed frame use the same registration configuration. The
statement needs no agreement of the original cells and no one-hot chunks. -/
theorem afterReport_checked (a : Auxiliary) (π : ℕ → ℕ) (route : UnreservedVerifier.Route)
    (conf : (setup).bridge.bytecode.configuration = (setup).placed.frame.registration.configuration)
    (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := CrossingRegistration.AdmittedShape.replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      (Facts k split x output d) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro r before tail
  let reb := (setup).rebind split x output
  let view := reb.order.registeredView
  let fit := CoverageJoin.reboundShape setup conf split x output
  let u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec reb.layout) :=
    ⟨(PathBudget.coverageUniform view.logRecords view.registration.endpointCount).append
      fun _ => (CoveredCycles.moves reb.layout).uniform⟩
  have present := (AdmittedShape.registered_coverage i a reb.layout d k.selected.frame
    k.plan k.layout π ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩).1
  let script := ReboundCoverage.bindCoverage reb.layout fit π route reb.certificate reb.access k.seed
  have fixed := coverage_preserves_fixed_tests (u := u) i a reb.layout fit k.selected.frame
    k.selected.admitted π route reb.certificate reb.access k.seed d present
  have cert := checked_and fixed fun tests => by
    obtain ⟨selected, agree⟩ := pointer_exists view d tests.1.1
    exact coverage_prefix i a reb.layout fit π route reb.certificate reb.access k.seed d present
      _ (u := u) selected agree fun cov => SlotInput.slot_input_checked i a reb.layout fit
        k.selected.frame k.selected.admitted π route reb.certificate reb.access k.seed d present
        cov selected agree tests.1.1 tests.1.2
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script d d
    ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken (fun h => ⟨h.2.2, h.2.1, h.1.2⟩) (fun _ _ ok => ok))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.PostReport
