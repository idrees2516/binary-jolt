import BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

/-!
# The cycle run after a checked batch

A certificate of the checked batch gives one of the whole cycle run, when the retained claims
and separated crossing weights imply the batch's output condition. The
post-batch draw combines the separated weights. The statement is over a variable host and
source, so that its proof never unfolds a concrete router run.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingWeight

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Router.Cycles Integer.Bridge Reduce.Ports Reduce.Ports.Epoch1
open CrossingRegistration (cycleWeightError)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}

/-- **The cycle run keeps the retained claims and combines the weights.** Take a certificate
of the checked batch with output condition `mid`. Suppose the retained claims `keep` and the
separated crossing weights give `mid` at each accepted output. Then the cycle run ends with
`keep` and the combined weights at the drawn betas.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem run_combined (source : CycleSource host p) (stmt : host.Statement) (d : o.bundle.Data)
    {state : Prop} {loss : ℝ≥0∞}
    {mid : (source.checkedBatch.batch.withHosted a none).Out → o.bundle.Data → Prop}
    (keep : (keyBatch host source.links).batch.Out → o.bundle.Data → Prop)
    (batch : Checked (host.runWith source.checkedBatch stmt) d state mid
      (host.runRoundError loss source.checkedBatch))
    (step : ∀ tr,
      (∀ chk ∈ ((host.runWith source.checkedBatch stmt).eval d tr).1, chk.holds = true) →
      let result := ((host.runWith source.checkedBatch stmt).eval d tr).2
      let r := (keyBatch host source.links).batch.nativeOut a none result.1
      keep r result.2 ∧ Separate source r result.2 → mid result.1 result.2) :
    Checked (source.run stmt) d state
      (fun y data => keep y.result data ∧ Combined source y.result data y.after.betas)
      (cycleWeightError source loss) := by
  unfold CycleSource.run
  refine Router.Slots.Checked.bind_evaluated
    (q := FreeM.append host.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (after_error host) (fun _ => 0)) batch ?_
  intro tr checks
  let result := ((host.runWith source.checkedBatch stmt).eval d tr).2
  let r := (keyBatch host source.links).batch.nativeOut a none result.1
  let out := (keyBatch host source.links).toBatch.result result.1
  refine Router.Slots.Checked.weaken (state := keep r result.2 ∧ Separate source r result.2)
    (post := fun y data => keep y.result data ∧ Combined source y.result data y.after.betas)
    ?_ (step tr checks) (fun _ _ h => h)
  refine Router.Slots.Checked.bind_evaluated (q := OracleProtocolSpec.done)
    (cost := fun _ => 0) (after_checked source r result.2 (keep r result.2)) ?_
  intro u passed
  let post := ((host.afterBatch out).eval result.2 u).2
  obtain ⟨same, datum, coverage, ram⟩ := after_facts out result.2 u passed
  refine ⟨.done fun hn accepted => hn ?_⟩
  have valid : keep r post.2 ∧ Combined source r post.2 post.1.betas := accepted.2
  have preserved : post.2 = result.2 := datum
  rw [preserved] at valid
  exact ⟨valid.1, valid.2, same, preserved, coverage, ram⟩

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingWeight
