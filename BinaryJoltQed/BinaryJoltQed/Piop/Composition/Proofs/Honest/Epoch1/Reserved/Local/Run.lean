import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Coverage
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Input
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prefix
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Report
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

/-!
# From the selected reader to the reserved cycle batch

A supported split determines the actual extension of the oracle data. The
joint output fixes both the opening of that extension and the endpoint order.
After coverage, the slot batch returns its checked statement on those data.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Hosted Verifier.Transcript
open Integer Integer.Bridge Router.Slots.Virtual
open Integer.Records (SparseOutput)
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed LiveReads)
open CrossingRegistration CrossingRegistration.IntegerHost
open private LocalCoverage.coverage_input from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Coverage
open private LocalMachine.joint_at LocalMachine.joint_facts from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine
open private LocalInput.stage_input LocalInput.registered from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Input
open private reader_within split_passes align_last from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prefix
open private report_facts from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Report
open private placed_trace placed_names pointers_of_names coverage_slots from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

/-- The joint and slot batches read the same trace before any endpoint is registered. -/
private theorem joint_outer {B : OracleBundle} {bridge : BridgeView B}
    (p : Placement (committedTable bridge)) (data : B.Data) :
    jointWitness p data = outerWitness (oracles := cycleOracles bridge) p bridge.bytecode data := by
  have trace := placed_trace p data
  unfold jointWitness
  rw [← trace]
  rfl

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)
    {π : ℕ → ℕ} (ρ : UnreservedVerifier.Route) (k : PackedInput.Input i)

/-- Every supported play after the BitZ front reaches a registered cycle batch with the
reported endpoints, the pending opening, and the checked slot output. The honest play of the
reader therefore succeeds except when the front's prime sampler aborts. -/
private theorem supported (committed : Committed i d) (names : NamesCycles i d.2 π ρ)
    (resume :
      let stage := (k.u.front k.v k.a).stage
      let reader := SparseReport.selected k.u k.v k.a
      ∀ (x : reader.bundle.Data), reader.queries.original.f x = k.read d.2 →
      PublicVerifier.JointAt k x d.2 →
      ∀ rs, LiveReads k.host.placed k.host.bridge.bytecode x rs →
      ∀ (split : stage.Split) (draw : SparseOutput stage.Stage (stage.sparseShape split).drawCount),
      let batch := Prologue.ofSparse reader.queries split draw
      ∀ output : HostOutput (outerShape k.host.bridge.logT) batch.batch.shapes,
      let r := k.host.setup.rebind split draw output
      let b := r.order.registeredView
      let front := r.layout
      let fit := CoverageJoin.reboundShape k.host.setup k.host.bytecode_configuration
        split draw output
      stage.plan.BridgeHolds (k.read d.2) b x → b.pointer.OneHot b.live x →
      PointersAgree b x π →
      (∀ f, ∀ g < (k.host.placed.frame.census f).live,
        ρ f g = ((Placed.table k.host.placed x f).row g).cycle) →
      front.front.endpoints.Holds stage.plan (stage.plan.recordsOf (k.read d.2)) →
      (∀ pending, stage.pendingOpening (nativeShape := outerShape b.logT)
        split batch.batch output = some pending → pending.Holds (reader.queries.extend x).2) →
      ∀ (cov : Coverage b), (cov, x) ∈ coverageOutputLanguage b →
      ∀ xs : Selections k.host.placed.frame, ExchangeSupport.Replies k.host.placed b.bytecode x xs →
      ∀ out : CoveredCycles.Result front π ρ cov xs,
        (out, x) ∈ configuredHonestOutputLanguage (CoveredCycles.routing k.host.placed)
          (families k.host.placed.frame).exitShape (CoveredCycles.gathers front π ρ cov xs) →
        Native.Counted (domain := ⟨b.logT⟩) (exit := (families k.host.placed.frame).exitShape)
          (CoveredCycles.gathers front π ρ cov xs) out →
        (CoveredCycles.batches front fit π ρ cov r.certificate r.access xs out).CompleteAt x) :
    1 - primeAbortProbability
        (sampledSource k.a.plan (k.u.front k.v k.a).stage.plan.system k.u.cursor) ≤
      honestSuccess (SparseReport.run k.host π ρ k.seed) (SparseReport.moves k.host).uniform.draw
        () (k.read d.2) true Set.univ := by
  let stage := (k.u.front k.v k.a).stage
  let reader := SparseReport.selected k.u k.v k.a
  let setup := k.host.setup
  have cfg := FrontPacking.Host.bytecode_configuration k.host
  obtain ⟨input, checks⟩ := LocalInput.stage_input i d k committed
  refine reader_within π ρ k.host k.seed _ input ?_
  rintro ⟨earlier, split⟩ x original valid
  have joint := LocalMachine.joint_at i d k x original
  obtain ⟨lanes, rs, reads⟩ := LocalMachine.joint_facts i d k x committed joint
  have sparse : ∀ op j, j < stage.plan.layout.counts op →
      Integer.Records.SparseChecksHold op (stage.plan.recordsOf (reader.queries.original.f x) op j) := by
    rw [show reader.queries.original.f x = k.read d.2 from original]
    exact checks
  refine split_passes setup cfg π ρ k.seed (k.u.pinned k.v k.a)
    earlier split x lanes valid sparse ?_
  intro draw m hm
  let batch := Prologue.ofSparse reader.queries split draw
  let output := m.2.1.1.1
  let r := setup.rebind split draw output
  let b := r.order.registeredView
  let fit := CoverageJoin.reboundShape setup cfg split draw output
  obtain ⟨slots, endpoints, pending⟩ := report_facts x setup earlier split draw
    (joint_outer k.host.placed x) lanes valid sparse m hm
  have reported : r.layout.front.endpoints.Holds stage.plan (stage.plan.recordsOf (k.read d.2)) := by
    rw [← original]
    exact endpoints
  obtain ⟨placed, trace, bridge, hot, positions, selected⟩ :=
    LocalInput.registered i d k committed x original r.order
  have coverage := LocalCoverage.coverage_input stage (k.read d.2) x split
    (stage.sparseShape split) batch.draws batch.batch (nativeShape := outerShape k.host.bridge.logT)
    output r.plan r.order placed trace bridge hot positions selected reported
  obtain ⟨indices, live⟩ := placed_names names k.selected.frame joint.1
  have pointers := pointers_of_names (b := b) π x hot indices r.layout
  refine align_last (ReboundCoverage.schedule r.layout k.seed)
    (ReboundCoverage.bindCoverage r.layout fit π ρ r.certificate r.access k.seed) x ?_
  exact coverage_slots r.layout fit π ρ x r.certificate r.access k.seed reads pointers live
    coverage slots (resume x original joint rs reads split draw output bridge hot pointers live
      reported pending)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
