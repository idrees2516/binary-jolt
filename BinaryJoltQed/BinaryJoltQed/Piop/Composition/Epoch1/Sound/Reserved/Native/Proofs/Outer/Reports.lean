import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Front
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Sparse.Host
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Sources
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoverageJoin

/-!
# The reports after the joint outer batch

The suffix after the joint outer batch tests four facts about its output. Two of them fix
the output of the joint batch. The slot input gives the three native values at the host
point. Coverage, the advice tensors and the last opening give every sparse member output.
The members are replaced by members with the same final claims that read the physical
columns, as in the configured proof.

## Main results

* `native_values`: the slot input fixes the native values of the joint batch.
* `member_outputs`: coverage, the advice tensors and the last opening fix the member outputs.
* `pending_opening_holds`: the last opening gives the pending auxiliary partials.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterReports

open Interactive Interaction Hosted Integer Integer.Bridge Integer.Records Verifier
  Verifier.Transcript Reduce.Ports
open CrossingRegistration CrossingRegistration.IntegerHost

variable {B : OracleBundle} {front : CommittedFront} {queries : FrontOracles B front.stage}
  (setup : FrontSetup front queries) (split : front.stage.Split)
  (x : SparseOutput front.stage.Stage (front.stage.sparseShape split).drawCount)

local notation "t" => setup.bridge.logT
local notation "sparse" => Prologue.ofSparse queries split x

/-- The joint batch and the slot routing read the same trace. -/
private theorem joint_outer (d : B.Data) :
    jointWitness setup.placed d =
      outerWitness (oracles := cycleOracles setup.bridge) setup.placed setup.bridge.bytecode d := by
  unfold jointWitness
  rw [← ReservedExtraction.MemberSources.trace_eq setup.placed d]
  rfl

/-- **The slot input fixes the native values.** Let the slot input of an output lie in the
language of the placed routing. Its three native values are then the factors of the joint
witness at the host point.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem native_values (tau : Fin (6 + t) → F128)
    (output : HostOutput (outerShape t) (sparse).batch.shapes) (d : B.Data)
    (input : (slotInput (domain := ⟨t⟩) (shapes := (sparse).batch.shapes) output, d) ∈
      Router.Slots.inputLanguage (CoveredCycles.routing setup.placed)) :
    output.2.2.1 = (routedPart (bundle := B) (jointWitness setup.placed) tau).values d
      (tailPoint (6 + t) output.1) := by
  let point := tailPoint (6 + t) output.1
  let slots := slotInput (domain := ⟨t⟩) (shapes := (sparse).batch.shapes) output
  have fixed : slots.outerPoint = ⟨List.ofFn point, by simp [point]⟩ := by
    apply Subtype.ext
    change List.ofFn (fun j : Fin 6 => point (Fin.castAdd t j)) ++
      List.ofFn (fun j => point (Fin.natAdd 6 j)) = _
    rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd]
  change (output.2.2.1 0, output.2.2.1 1, output.2.2.1 2) =
    (CoveredCycles.routing setup.placed).factorTriple slots.outerPoint d at input
  rw [fixed] at input
  change _ = (_, _, _) at input
  rw [← joint_outer setup d] at input
  funext j
  fin_cases j
  · exact congrArg Prod.fst input
  · exact congrArg (fun v => v.2.1) input
  · exact congrArg (fun v => v.2.2) input

/-- **The last opening gives the pending auxiliary partials.** Take an output of the joint
outer batch after the sparse draw. If the front has a pending opening at that output, the
opening holds on the extended datum. Read the Lean as follows. `opening` is the last opening
report of the rebound front access. The conclusion is that every pending opening of the stage
holds on the payload of the extended queries. A front without nonterminal levels has no
pending opening, and the claim is then vacuous. -/
theorem pending_opening_holds (output : HostOutput (outerShape t) (sparse).batch.shapes)
    (d : B.Data) (opening : (setup.rebind split x output).access.opening.Holds d) :
    ∀ pending, front.stage.pendingOpening (nativeShape := outerShape t) split
      (sparse).batch output = some pending → pending.Holds ((sparse).queries.extend d).2 := by
  intro pending found
  by_cases one : front.stage.levels.nonterminalCount = 0
  · have none := (setup.pending_iff split x output).mpr one
    cases found.symm.trans none
  have rebound : ¬(setup.rebind split x output).layout.front.stage.levels.nonterminalCount = 0 :=
    one
  have present := (setup.rebind split x output).access.present rebound
  have same := Option.some.inj (found.symm.trans (Option.some_get present).symm)
  subst same
  unfold FrontAccess.opening at opening
  rw [dite_eq_right rebound] at opening
  have payload : ((sparse).queries.extend d).2 = (queries.payload one).f d := by
    exact dite_eq_right one
  rw [payload]
  exact Composition.Configured.LivePlan.pending_of_answers opening.2

/-- **Coverage, the advice tensors and the last opening fix the member outputs.** Some members
have the final claims of the hosted sparse members. They agree with every native part. For each
output, the three reports of the suffix give the outputs of these members at the host point.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem member_outputs (d : B.Data) :
    ∃ ms : HostedMembers B (sparse).batch.shapes,
      (∀ j, (ms j).expectedFinalClaim = (projectMembers (bundle := B)
        (extended := (sparse).stage.extended) (sparse).queries.extend (sparse).batch.members
          j).expectedFinalClaim) ∧
      (∀ {shape : NativeShape} (native : NativePart B shape), MemberTermsAgree native ms) ∧
      ∀ output : HostOutput (outerShape t) (sparse).batch.shapes,
        let reb := setup.rebind split x output
        let v := reb.order.registeredView
        (v.registration.endpointValues, d) ∈ coverageInputLanguage v →
        PortClaimsHold (committedTable v) d (reb.layout.front.endpoints.advice.map
          (reb.layout.physical.adviceClaim (committedTable v))) →
        reb.access.opening.Holds d →
        ∀ j, output.2.2.2.1 j =
          (ms j).outputs d (tailPoint ((sparse).batch.shapes.get j).windowLength output.1) := by
  let physical := physicalAt setup.placed.frame setup.reservation front.stage.plan
  obtain ⟨ms, same, terms, reported⟩ :=
    Configured.PhysicalSparse.members front.stage split
    ((sparse).queries.extend d) (sparse).draws (sparse).batch (sparse).represents
    (Configured.PhysicalSparse.columns setup.bridge physical d) B
  refine ⟨ms, same, terms, ?_⟩
  intro output reb v covered advice opening
  refine reported output d ?_ (pending_opening_holds setup split x output d opening)
  refine Configured.PhysicalSparse.endpoints setup.bridge physical d reb.order covered ?_
    (Configured.PhysicalSparse.unrouted front.stage split (sparse).draws (sparse).batch
      output)
  intro c hc
  exact (advice _ (List.mem_map.mpr ⟨c, hc, rfl⟩)).symm

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterReports
