import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Cycles
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Preparation
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PreparedReads
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# Preparing the M record after the cycle join

The joined output provides the pushed weights and extra column reads. There
are no other advice consumers in this host. The shared coefficient draw
keeps the input used by both the record member and the column reduction.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalPrepare

open Interactive Interaction OracleComp Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Integer (multilinearAt)
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles
open private Integer.Bridge.gather_on_live Integer.Bridge.endpoint_live from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured
open private CrossingRegistration.IntegerHost.noGroups from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private CrossingRegistration.no_classes from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PreparedReads
open private bridge_mle from BinaryJoltQed.Piop.Composition.Proofs.Interfaces

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- Project the joined opening and all its values from the checked cycle report. -/
private theorem claims (m : MJoin b) (i : IntegerSource m p) (stmt : m.toJoinHost.Statement)
    (d : B.Data) (y : CycleResult m.toJoinHost i.checked.links p)
    (fields : ∃ tr, CycleSupport.Fields i.checked stmt d tr y.result) :
    (y.after.output, d) ∈ m.toJoinHost.outputClaims := by
  obtain ⟨tr, _, _, _, _, _, _, _, openings, values, _⟩ := fields
  rw [y.same]
  exact ⟨openings, values m.joins⟩

/-- The retained preparation has the original input and the original oracle data. -/
private theorem retained (certificate : PointerCertificateView b) (cycle : Fin b.logT → F128)
    {n : ℕ} (input : RecordPreparationInput b.sourceCount n) (data : B.Data)
    (transcript : OracleTranscript (Ledger.sharedRecordProtocolSpec b certificate n)) :
    let result := (Ledger.prepareSharedRecords b certificate cycle n input).evalClaim data transcript
    result.1.1 = input ∧ result.2 = data := by
  obtain ⟨contribution, draws, ⟨⟩⟩ := transcript
  exact ⟨rfl, rfl⟩

/-- The shared draw yields both the record sum and the folded read claim. -/
private theorem shared (m : MJoin b) (certificate : PointerCertificateView b)
    (after : m.toJoinHost.AfterBatch) (d : B.Data)
    (rest : RecordPreparation b certificate (Integer.Bridge.readPlan b).length → Batches B) :
    let h := m.toJoinHost
    let input := m.mInput after.output after.outcome
    let cycle := h.cyclePoint after.output
    let bit := h.bitPoint after.output
    let reads := Integer.Bridge.readPlan b
    (input, d) ∈ recordTraceLanguage b m.weights bit cycle reads.get →
    (∀ prep, ((input, prep), d) ∈ recordPreparationOutputLanguage b certificate m.weights
      bit cycle reads.get → (rest prep).CompleteAt d) →
    (Batches.applyBatch (Ledger.prepareSharedRecords b certificate cycle reads.length)
      input (Ledger.recordPhaseId b certificate reads.length) (fun out => rest out.2)).CompleteAt d := by
  intro h input cycle bit reads trace next
  have valid := record_input_of_trace b certificate m.weights bit cycle reads.get trace
  have perfect := Reduce.Cycles.perfect_of_complete
    (Ledger.shared_records_complete b certificate m.weights bit cycle reads.get)
  refine Batches.complete_step fun obs possible => ?_
  obtain ⟨accepted, prepared⟩ := perfect (input, d) () valid obs possible
  have kept : obs.2.1.1.1.1 = input ∧ obs.2.1.1.2 = d := by
    rw [Choreo.jointRunAux_claim_eq_evalClaim
      (Ledger.prepareSharedRecords b certificate cycle reads.length input) () d true obs possible]
    exact retained certificate cycle input d obs.1
  refine ⟨accepted, ?_⟩
  rw [kept.2]
  apply next
  rw [← kept.1, ← kept.2]
  exact prepared

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- A reserved Advice opening and the absence of all other consumers give
the two counts used by the record check. -/
private theorem trace_input (stmt : Result front π ρ cov xs) (d : B.Data)
    (pointers : PointersAgree b d π) (hot : b.pointer.OneHot b.live d)
    (coverage : ∀ cycle, liveCountTable b d cycle = b.adviceTable d cycle) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let i := integer front fit π ρ cov xs
    ∀ y : CycleResult h i.checked.links p,
      (∃ tr, CycleSupport.Fields i.checked stmt d tr y.result) →
      ProductOutcome.counts y.after.outcome = [] →
      (m.mInput y.after.output y.after.outcome, d) ∈
        recordTraceLanguage b m.weights (h.bitPoint y.after.output) (h.cyclePoint y.after.output)
          (Integer.Bridge.readPlan b).get := by
  intro m h i y fields counts
  have output := claims m i stmt d y fields
  refine m.mInput_record _ d _ output pointers ?_ ?_ ?_ hot
    (Integer.Bridge.gather_on_live b cov.membershipPoint cov.coefficients
      (Integer.Bridge.endpoint_live b))
  · have present : p.frame.placement.integer.isSome = true := congrArg Option.isSome front.selected
    have advice : h.advicePresent = true := by
      change (families p.frame).advice = true
      simp [families, cycleFamilies, Join.Families.advice, present]
    rw [JoinHost.advice, JoinHost.cells, output.1.1, CycleValues.adviceValue,
      dite_eq_left advice, bridge_mle]
    rfl
  · have flags : portFlagsOf h.phase = 0 := (CrossingRegistration.IntegerHost.noGroups p.frame).1
    have zero : (∑ j, h.ports.flagCount y.after.output.portOpening j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      exact Fin.elim0 (Fin.cast flags j)
    rw [JoinHost.otherCounts, zero, CrossingRegistration.no_classes m i, counts]
    simp [BridgeView.otherCountTable, multilinearAt]
  · intro cycle
    rw [coverage, BridgeView.otherCountTable, add_zero]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalPrepare
