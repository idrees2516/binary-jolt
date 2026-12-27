import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.CycleReturns
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.TerminalKeys

/-!
# Checked returns of the reserved cycle host

M owns the residual even for an empty live prefix. The checked router retains
the fields of the native, joined and key openings. The following draw supplies
the crossing coefficients and leaves the original commitment unchanged.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCycles

open Interactive Interaction OracleComp PFunctor Verifier Verifier.Transcript
open Router.Cycles Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open Reduce.Cycles (TableView)
open CycleReturns
open private CycleReturns.Pass CycleReturns.pass_bind CycleReturns.pass_eval
  CycleReturns.vector_pass CycleReturns.prepare_pass CycleReturns.products_pass from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.CycleReturns
open private CycleSupport.batch_support CycleSupport.fields_of_report CycleSupport.attach_honest from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.CycleSupport
open private CycleSource.output_checks from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.BatchRejection
open private CrossingRegistration.IntegerHost.counted_m from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges

section Return

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle}
    {p : Placement v} {host : JoinHost a o} (source : CycleSource host p)

include source in
/-- Registration of M defers advice coverage to the shared record check.
The crossing coefficients are the only draws here. -/
private theorem after_pass (present : host.registered.integer.isSome = true)
    (output : host.Output) (d : o.bundle.Data) :
    CycleReturns.Pass (host.afterBatch output) d (fun _ post =>
      post.output = output ∧ post.bigint = none ∧ ProductOutcome.counts post.outcome = []) := by
  obtain ⟨products, big⟩ := source.afterBatch_shape
  unfold JoinHost.afterBatch
  refine CycleReturns.pass_bind (CycleReturns.vector_pass o.bundle host.families.crossingCount d) ?_
  intro draw betas _ picked
  refine CycleReturns.pass_bind (CycleReturns.prepare_pass o.bundle
    (host.prepareBigint output) _ big d) ?_
  intro _ bigint _ empty
  refine CycleReturns.pass_bind (CycleReturns.products_pass o.bundle host.advicePresent
    (fun index data => (host.honestCounts output data).getD index 0) _ products d) ?_
  intro _ outcome _ counts
  apply CycleReturns.pass_eval
  rintro ⟨⟩
  refine ⟨?_, rfl, rfl, empty, counts⟩
  intro c hc
  change c ∈ [(⟨"router.cycles: advice coverage without M", decide
    (host.registered.integer.isSome = true ∨
      host.otherCounts output outcome = host.advice output)⟩ : Choreo.VerifierCheck)] at hc
  rw [List.mem_singleton.mp hc]
  exact decide_eq_true (Or.inl present)

/-- The staged continuation receives the actual batch output on the input datum. -/
private theorem staged (present : host.registered.integer.isSome = true)
    (stmt : host.Statement) (d : o.bundle.Data)
    (rest : CycleResult host source.links p → Batches o.bundle)
    (split : host.registered.splits (host.slots stmt) = true)
    (agree : source.checkedBatch.batch.toMemberBatch.TerminalAgrees)
    (honest : source.checkedBatch.batch.toMemberBatch.HonestOpenings)
    (truth : (stmt, d) ∈ configuredInputLanguage host.phase source.checkedBatch.toNativeConfiguration none)
    (next : ∀ y : CycleResult host source.links p,
      (∃ tr, CycleSupport.Fields source stmt d tr y.result) →
      y.after.bigint = none → ProductOutcome.counts y.after.outcome = [] →
      (rest y).CompleteAt d) :
    (source.staged stmt rest).CompleteAt d := by
  have checked : CycleReturns.Pass (host.runWith source.checkedBatch stmt) d
      (CycleSupport.Fields source stmt d) := by
    intro obs possible
    obtain ⟨accepted, kept, report⟩ := CycleSupport.batch_support (host := host)
      source.checkedBatch stmt d split (CycleSource.output_checks source) agree honest
      truth obs possible
    exact ⟨accepted, kept, CycleSupport.fields_of_report source stmt d obs.1 obs.2.1.1.1 report⟩
  have returned : CycleReturns.Pass (source.run stmt) d (fun _ y =>
      (∃ tr, CycleSupport.Fields source stmt d tr y.result) ∧
      y.after.bigint = none ∧ ProductOutcome.counts y.after.outcome = []) := by
    unfold CycleSource.run
    refine CycleReturns.pass_bind checked ?_
    intro t result seen fields
    let output := (keyBatch host source.links).toBatch.result result
    refine CycleReturns.pass_bind (after_pass source present output d) ?_
    intro u post drawn after
    apply CycleReturns.pass_eval
    intro z
    exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl, ⟨t, fields⟩, after.2⟩
  unfold CycleSource.staged Batches.applyBatch
  refine Batches.complete_step fun obs possible => ?_
  obtain ⟨ok, kept, fields, big, counts⟩ := returned obs possible
  refine ⟨ok, ?_⟩
  rw [kept]
  exact next _ fields big counts

end Return

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route)
    (cov : Coverage b) (xs : Selections p.frame)

open CoveredCycles

/-- The native opening and both key links satisfy their own output claims. -/
private theorem honest :
    let source := (integer front fit π ρ cov xs).checked
    source.checkedBatch.batch.toMemberBatch.HonestOpenings := by
  intro source
  let host := (joined front fit π ρ cov xs).toJoinHost
  have pair : host.portPair.HonestOpenings := fun _ _ _ => ⟨rfl, rfl⟩
  change (keyBatch host source.links).batch.toMemberBatch.HonestOpenings
  unfold keyBatch
  split
  · exact CycleSupport.attach_honest host.gatherBatch source.links
      (host.gatherBatch_honestOpenings source.contract pair)
  · exact CycleSupport.attach_honest host.portBatch source.links
      (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)

/-- The counted prefix gives a valid split even when neither crossing family is occupied.
Only the checked input, terminal agreement and suffix remain. -/
private theorem complete (cert : PointerCertificateView b) (access : FrontAccess front)
    (out : Result front π ρ cov xs) (d : B.Data)
    (count : Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) out) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let i := integer front fit π ρ cov xs
    let source := i.checked
    h.native.batch.toMemberBatch.TerminalAgrees → h.SourcesAgree →
    (out, d) ∈ configuredInputLanguage h.phase source.checkedBatch.toNativeConfiguration none →
    (∀ y : CycleResult h source.links p,
      (∃ tr, CycleSupport.Fields source out d tr y.result) →
      y.after.bigint = none → ProductOutcome.counts y.after.outcome = [] →
      (withInteger m i cert front access y).CompleteAt d) →
    (batches front fit π ρ cov cert access xs out).CompleteAt d := by
  intro m h i source terminal sources truth next
  let provider := mProvider b
    (gatherWeight b.registration b.live cov.membershipPoint cov.coefficients)
    cov.gatherValues π
  have size : provider.gathers.length = b.sourceCount := by
    simp only [provider, mProvider, mGathers, List.length_ofFn]
  have positive : 0 < b.sourceCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) b.registration.adviceSource.isLt
  have split := (CrossingRegistration.IntegerHost.counted_m (domain := ⟨b.logT⟩)
    (exit := h.exit) h.registered provider b.sourceCount positive size m.integer_eq
    rfl rfl rfl out count).1
  have present : h.registered.integer.isSome = true := congrArg Option.isSome m.integer_eq
  exact staged source present out d (withInteger m i cert front access) split
    (source.checkedBatch_terminal terminal (fun _ => sources))
    (honest front fit π ρ cov xs) truth next

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCycles
