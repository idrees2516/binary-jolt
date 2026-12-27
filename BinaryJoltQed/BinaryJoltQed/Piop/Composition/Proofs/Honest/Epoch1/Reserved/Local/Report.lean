import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.OuterSupport
import BinaryJoltQed.Piop.Composition.Proofs.Honest.LiveOuter
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment

/-!
# Claims returned by the joint outer batch

The routed lane equations give the native target and the split gives the sparse
targets. The report supplies three slot factors on the placed trace as well as
the registered M endpoints and the optional opening of the auxiliary payload.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Hosted Protocol Verifier.Transcript
open CrossingRegistration CrossingRegistration.IntegerHost
open Integer Integer.Bridge
open Integer.Records (SparseOutput SparseChecksHold)
open private OuterSupport.zero_sum from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.OuterSupport
open private sparse_claims outer_endpoints from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.LiveOuter

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} {b : BridgeView B} (p : Placement (committedTable b)) (d : B.Data)

/-- The native tail of the report is the input point and all three factors
of the slot check, regardless of the sparse windows that precede it. -/
private theorem report_slots (same : jointWitness p d =
      outerWitness (oracles := cycleOracles b) p b.bytecode d)
    (tau : Fin (6 + b.logT) → F128) {shapes : List MemberShape}
    (members : HostedMembers B shapes) (out : HostOutput (outerShape b.logT) shapes)
    (reported : (out, d) ∈ hostOutputLanguage
      (routedPart (bundle := B) (jointWitness p) tau) members) :
    (slotInput (domain := ⟨b.logT⟩) (shapes := shapes) out, d) ∈
      Router.Slots.inputLanguage (CoveredCycles.routing p) := by
  let t := b.logT
  let point := tailPoint (6 + t) out.1
  let input := slotInput (domain := ⟨t⟩) (shapes := shapes) out
  have fixed : input.outerPoint = ⟨List.ofFn point, by simp [point]⟩ := by
    apply Subtype.ext
    change List.ofFn (fun j : Fin 6 => point (Fin.castAdd t j)) ++
      List.ofFn (fun j => point (Fin.natAdd 6 j)) = _
    rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd]
  have values : out.2.2.1 = (routedPart (bundle := B) (jointWitness p) tau).values d point :=
    reported.1
  change (out.2.2.1 0, out.2.2.1 1, out.2.2.1 2) =
    (CoveredCycles.routing p).factorTriple input.outerPoint d
  rw [fixed, values]
  let atPoint : Router.Slots.OuterPoint ⟨t⟩ := ⟨List.ofFn point, by simp [point]⟩
  exact congrArg (fun w : Fin 448 → Fin (2 ^ t) → F128 =>
    (Router.Slots.outerFactor atPoint (Tables.laneA w),
      Router.Slots.outerFactor atPoint (Tables.laneB Encoding.theta w),
      Router.Slots.outerFactor atPoint (Tables.laneC Encoding.theta w))) same

variable {front : CommittedFront} {queries : FrontOracles B front.stage}
    (setup : FrontSetup front queries)

/-- Project the members back to the bundle selected by the front. The native
and sparse outputs refer to the same host point on every supported branch. -/
private theorem report_output (prologue : Prologue B)
    (lanes : ∀ row cycle, Tables.laneResidual Encoding.theta
      (jointWitness setup.placed d) row cycle = 0)
    (claims : (prologue.stage.sparseShape prologue.split).SparseClaimsHold
      (prologue.stage.sparseInput prologue.split)
      (prologue.stage.sourcesForSparse (prologue.stage.sparseShape prologue.split)
        (prologue.queries.extend d)) prologue.draws) :
    let members := projectMembers (bundle := B) (extended := prologue.stage.extended)
      prologue.queries.extend prologue.batch.members
    ∀ m ∈ support ((Choreo.challenge (Fin (6 + setup.bridge.logT) → F128) fun tau =>
      hostProtocol (routedPart (bundle := B) (jointWitness setup.placed) tau) members
        (Fin.append ![0] prologue.batch.claims)).jointRunAux () d true),
      (m.2.1.1.1, d) ∈ hostOutputLanguage
        (routedPart (bundle := B) (jointWitness setup.placed) m.1.1) members := by
  intro members m hm
  simp only [Choreo.jointRunAux_challenge, mem_support_bind_iff,
    Choreo.support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hm
  obtain ⟨tau, _, result, supported, rfl⟩ := hm
  let native := routedPart (bundle := B) (jointWitness setup.placed) tau
  let shape := prologue.stage.sparseShape prologue.split
  let input := prologue.stage.sparseInput prologue.split
  let sources := prologue.stage.sourcesForSparse shape ∘ prologue.queries.extend
  let batch := prologue.batch
  let projected : SparseBatch B :=
    ⟨batch.shapes, members, batch.claims, batch.register, batch.terminal⟩
  have rep : projected.Represents shape input sources prologue.draws :=
    ⟨prologue.represents.1, fun x => prologue.represents.2 (prologue.queries.extend x)⟩
  have terms := integerMember_terms_agree native projected.members
    (.outer shape input sources prologue.draws projected
      (configured_routing prologue.stage prologue.split).1.valid rep)
  have zero (j : Fin (outerShape setup.bridge.logT).claimCount) :
      (![0] : Fin 1 → F128) j = cubeSum (native.summand j d) := by
    rw [Fin.eq_zero j]
    exact (OuterSupport.zero_sum (B := B) (jointWitness setup.placed) tau d lanes 0).symm
  have valid := (sparseInput_of_prologue native shape input sources prologue.draws projected
    d ![0] rep claims zero).1
  have perfect := Reduce.Cycles.perfect_of_complete (host_complete native members
    ⟨OuterSupport.routed_terms_agree (B := B) (jointWitness setup.placed) tau, terms.1⟩
    (terms.2.le.trans (Nat.zero_le _)))
  let targets := Fin.append (![0] : Fin 1 → F128) batch.claims
  have output := (perfect (targets, d) () valid result supported).2
  have kept : result.2.1.1.2 = d := by
    rw [Choreo.jointRunAux_claim_eq_evalClaim (hostProtocol native members targets)
      () d true result supported]
    exact Reduce.Cycles.host_data native members targets d result.1
  change (result.2.1.1.1, result.2.1.1.2) ∈ hostOutputLanguage native members at output
  rw [kept] at output
  exact output

/-- The returned endpoints and pending auxiliary claim hold for the actual
split. Rebinding the registration keeps this entire front result. -/
private theorem report_facts (earlier : front.stage.Stage) (split : front.stage.Split)
    (draw : SparseOutput front.stage.Stage (front.stage.sparseShape split).drawCount)
    (same : jointWitness setup.placed d =
      outerWitness (oracles := cycleOracles setup.bridge) setup.placed setup.bridge.bytecode d)
    (lanes : ∀ row cycle, Tables.laneResidual Encoding.theta
      (jointWitness setup.placed d) row cycle = 0)
    (valid : ((earlier, split), queries.extend d) ∈ front.stage.outputLanguage)
    (checks : ∀ op j, j < front.stage.plan.layout.counts op →
      SparseChecksHold op (front.stage.plan.recordsOf (front.stage.witness (queries.extend d).1) op j)) :
    let prologue := Prologue.ofSparse queries split draw
    ∀ m ∈ support ((CoverageJoin.joint setup prologue).jointRunAux () d true),
      let result := prologue.finish (logT := setup.bridge.logT) m.2.1.1.1
      (result.slots, d) ∈ Router.Slots.inputLanguage (CoveredCycles.routing setup.placed) ∧
      result.endpoints.Holds front.stage.plan
        (front.stage.plan.recordsOf (front.stage.witness (queries.extend d).1)) ∧
      ∀ pending, front.stage.pendingOpening (nativeShape := outerShape setup.bridge.logT)
        split prologue.batch m.2.1.1.1 = some pending → pending.Holds (queries.extend d).2 := by
  intro prologue m hm result
  have claims := sparse_claims front.stage split (queries.extend d) earlier valid checks prologue.draws
  have reported := report_output d setup prologue lanes claims m hm
  refine ⟨report_slots setup.placed d same m.1.1 _ _ reported, ?_⟩
  exact outer_endpoints front.stage split (queries.extend d) earlier valid prologue.draws
    prologue.batch (outerShape setup.bridge.logT) m.2.1.1.1 prologue.represents claims reported.2.1

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
