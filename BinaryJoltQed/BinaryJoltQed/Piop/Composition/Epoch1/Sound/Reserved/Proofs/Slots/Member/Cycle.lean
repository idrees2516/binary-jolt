import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ActiveWeights
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.SoundnessTree
import BinaryJoltQed.Piop.Router.Cycles.Proofs.Configured

/-!
# The joined claim at the cycle batch

Membership uses the router folds and the joined sum. Both are fixed before
the crossing key vector. It suffices to project these equations from a true
core input at the actual targets. The crossing equations remain in the core
and the single combined weight test still uses its own vector.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberCycle

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Router.Cycles Integer.Bridge Integer.Bridge.AdapterProofs CrossingRegistration
open Router.Slots (Checked)
open CrossingWeight (Separate Combined after_checked after_facts after_error)
open Memory.Bytecode.HostComposition (errors)
open Reduce.Cycles (TableView)
open private Integer.Bridge.JoinHost.runWith_sound from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
open private CrossingRegistration.checked_contract from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private Router.Cycles.core_polynomials Router.Cycles.afterLinks from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.Configured
open private forall_append from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Bridge.Adapter

open private CycleSource.batch_iff from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {o : ConfiguredOracles a}

/-- The link event depends on the sampled vector. A pending target can
be supplied after the draw. It is therefore excluded from the event. -/
theorem draw_input {S : Type} {phase : Option LinkPhase}
    (n : NativeConfiguration a o S phase) (loss : ℝ≥0∞)
    (terminal : (n.batch.withHosted a none).TerminalAgrees) (contract : n.OutputContract)
    (test : S → o.bundle.Data → (Fin (linkDrawCount phase) → F128) → Prop)
    (project : ∀ x d, (x, d) ∈ configuredCoreInputLanguage n none →
      test x.statement d x.links.draws)
    (bound : ∀ x d, (∃ w, ¬ test x d w) →
      Pr{let w ← $ᵗ (Fin (linkDrawCount phase) → F128)}[test x d w] ≤ loss) :
    (Choreo.oracleVerifier (configuredProtocol a phase n none)).rbrSoundness
      {q | ∀ w, test q.1 q.2 w} (configuredOutputLanguage n none)
      (configuredRoundError a.logT loss phase (n.batch.withHosted a none).count
        (n.batch.withHosted a none).Opening) := by
  have core : (Choreo.oracleVerifier (configuredCore a (n.batch.withHosted a none)
      (n.batch.firstRouter a none))).rbrSoundnessUsing
      (configuredCoreInputLanguage n none) (configuredOutputLanguage n none)
      ⟨Choreo.uniformDraw (configuredCoreSpec a.logT (n.batch.withHosted a none).count
        (n.batch.withHosted a none).Opening)⟩
      (configuredCoreRoundError a.logT (n.batch.withHosted a none).count
        (n.batch.withHosted a none).Opening) := by
    have c := Router.Cycles.core_polynomials (ι := Empty) n none (fun i => nomatch i)
      (fun _ _ => True) terminal contract (fun i => nomatch i)
    simpa [Router.Cycles.afterLinks, configuredPolynomialOutputLanguage] using c
  cases phase with
  | none =>
    apply sound_of_pointwise
    rintro ⟨x, d⟩ bad
    refine soundAt_of_verifier core (x, d) (fun h => bad ?_) (fun _ h => h)
    intro w
    have same : w = LinkData.draws (phase := none) () := funext fun i => Fin.elim0 i
    rw [same]
    exact project x d h
  | some phase =>
    have first : (Choreo.oracleVerifier (Router.Cycles.linkPhase a phase n)).rbrSoundnessUsing
        {q | ∀ w, test q.1 q.2 w} (configuredCoreInputLanguage n none)
        ⟨Choreo.uniformDraw (linkPhaseSpec phase)⟩ (fun _ => loss) := by
      refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
        fun ⟨x, d⟩ bad => ?_
      refine .oracleChallenge (test x d) (fun _ => ?_) fun draws => .messageKeep fun targets =>
        .done fun failed accepted => failed ?_
      · exact bound x d (not_forall.mp bad)
      · erw [Choreo.oracleVerifier_validAcceptance_iff] at accepted
        exact project (LinkedInput.mk x draws targets) d accepted.2
    have full := Choreo.rbrSoundnessUsing_bind (Router.Cycles.linkPhase a phase n)
      (configuredCore a (n.batch.withHosted a none) (n.batch.firstRouter a none)) first core
    refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
    erw [Choreo.uniformDraw_append (linkPhaseSpec phase) (fun _ =>
      configuredCoreSpec a.logT (n.batch.withHosted a none).count
        (n.batch.withHosted a none).Opening)]
    exact full

variable {view : TableView a o.bundle} {p : Placement view} {host : JoinHost a o}

/-- Removing the key and port members keeps the native router inputs and
the joined scalar equation at the very same linked statement. -/
private theorem project_core (source : CycleSource host p)
    (linked : LinkedStatement host.Statement host.phase) (data : o.bundle.Data)
    (input : (linked, data) ∈ configuredCoreInputLanguage
      source.checkedBatch.toNativeConfiguration none) :
    (linked, data) ∈ host.native.batch.toMemberBatch.inputLanguage ∧
      (host.registered.joins = true → Join.claimValue (host.joined linked.statement) =
        Hosted.cubeSum (Join.joinSummand a.logT (host.joined linked.statement) data)) := by
  have members := input.1
  let P (value : F128) (member : CycleMember a o.bundle) :=
    ((value, FixedCycleCoordinates.initial a), data) ∈ member.toSummand.language ![0, 1] a.logT
  have dropKeys (batch : NativeBatch a o host.Statement host.phase)
      (all : (linked, data) ∈ (attachKeyLinks batch source.links).inputLanguage) :
      (linked, data) ∈ batch.inputLanguage :=
    ((forall_append P (batch.claim linked) (source.links.claim linked)
      (batch.member linked) (source.links.member linked)).mp all).1
  have dropPorts (pair : (linked, data) ∈ host.portPair.inputLanguage) :
      (linked, data) ∈ host.native.batch.toMemberBatch.inputLanguage :=
    ((forall_append P (host.native.batch.claim linked) (host.portLinks.claim linked)
      (host.native.batch.member linked) (host.portLinks.member linked)).mp pair).1
  change (linked, data) ∈ (keyBatch host source.links).batch.inputLanguage at members
  unfold keyBatch at members
  split at members
  · obtain ⟨pair, joint⟩ := (host.gatherBatch_inputLanguage_iff linked data).mp
      (dropKeys host.gatherBatch members)
    exact ⟨dropPorts pair, fun _ => joint⟩
  · rename_i absent
    exact ⟨dropPorts ((host.portBatch_inputLanguage_iff linked data).mp
      (dropKeys host.portBatch members)), fun present => (absent present).elim⟩

/-- The physical weight equations imply the output claims of the core
before the betas are drawn. Only their combination is carried onward. -/
private theorem tested (source : CycleSource host p) (stmt : host.Statement)
    (d : o.bundle.Data) (linkError : ℝ≥0∞)
    (terminal : (source.checkedBatch.batch.withHosted a none).TerminalAgrees)
    (test : host.Statement → o.bundle.Data → (Fin (linkDrawCount host.phase) → F128) → Prop)
    (project : ∀ x data, (x, data) ∈ configuredCoreInputLanguage
      source.checkedBatch.toNativeConfiguration none → test x.statement data x.links.draws)
    (bound : ∀ x data, (∃ w, ¬ test x data w) →
      Pr{let w ← $ᵗ (Fin (linkDrawCount host.phase) → F128)}[test x data w] ≤ linkError) :
    Checked (source.run stmt) d (∀ w, test stmt d w)
      (LivePost source) (cycleWeightError source linkError) := by
  have sound := Integer.Bridge.JoinHost.runWith_sound host source.checkedBatch linkError
    (draw_input source.checkedBatch.toNativeConfiguration linkError terminal
      (CrossingRegistration.checked_contract source) test project bound)
  let claims := configuredOutputLanguage source.checkedBatch.toNativeConfiguration none
  have batch : Checked (host.runWith source.checkedBatch stmt) d
      (∀ w, test stmt d w)
      (fun y data => (y, data) ∈ claims) (host.runRoundError linkError source.checkedBatch) :=
    Router.Slots.Checked.of_sound sound id (fun _ h => h)
  unfold CycleSource.run
  refine Router.Slots.Checked.bind_evaluated
    (q := FreeM.append host.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (after_error host) (fun _ => 0)) batch ?_
  intro tr _
  let result := ((host.runWith source.checkedBatch stmt).eval d tr).2
  let r := (keyBatch host source.links).batch.nativeOut a none result.1
  let out := (keyBatch host source.links).toBatch.result result.1
  let keep := LiveKeep source r result.2
  refine Router.Slots.Checked.weaken (state := keep ∧ Separate source r result.2)
    (post := LivePost source) ?_ (live_recovers_configured source stmt d tr) (fun _ _ h => h)
  refine Router.Slots.Checked.bind_evaluated (q := OracleProtocolSpec.done)
    (cost := fun _ => 0) (after_checked source r result.2 keep) ?_
  intro u passed
  let post := ((host.afterBatch out).eval result.2 u).2
  obtain ⟨same, datum, coverage, ram⟩ := after_facts out result.2 u passed
  refine ⟨.done fun hn accepted => hn ?_⟩
  have valid : LiveKeep source r post.2 ∧ Combined source r post.2 post.1.betas := accepted.2
  have preserved : post.2 = result.2 := datum
  rw [preserved] at valid
  exact ⟨valid.1, valid.2, same, preserved, coverage, ram⟩

/-- **The cycle batch tests a consequence of the native and join equations.** The input claim
is `state stmt d`. The output condition is `LivePost source`, at the error
`cycleWeightError source linkError`.

The premise `terminal` is the terminal agreement of the cycle batch. With it, the batch tests
any consequence `state` of the native and applicable join equations. The premise `project`
derives `state` from a member input whose join equation holds when joins are registered.
The continuation must establish `LivePost`: the retained claims and the crossing equations at
the sampled weights. The native and join equations are fixed before the links are sampled. -/
theorem joined_checked (source : CycleSource host p) (stmt : host.Statement)
    (d : o.bundle.Data) (linkError : ℝ≥0∞)
    (terminal : (source.checkedBatch.batch.withHosted a none).TerminalAgrees)
    (state : host.Statement → o.bundle.Data → Prop)
    (project : ∀ linked data,
      (linked, data) ∈ host.native.batch.toMemberBatch.inputLanguage →
      (host.registered.joins = true → Join.claimValue (host.joined linked.statement) =
        Hosted.cubeSum (Join.joinSummand a.logT (host.joined linked.statement) data)) →
      state linked.statement data) :
    Checked (source.run stmt) d (state stmt d)
      (LivePost source) (cycleWeightError source linkError) := by
  have fixed := tested source stmt d linkError terminal (fun x e _ => state x e)
    (fun linked data h => (project_core source linked data h).elim (project linked data))
    (fun _ _ bad => by
      obtain ⟨_, ne⟩ := bad
      exact (prEvent_eq_zero_of_forall_not _ _ fun _ => ne).trans_le bot_le)
  exact Checked.weaken fixed (fun all => all 0) (fun _ _ h => h)

/-- Read the key members alone, retaining the pending record targets. The batch tests key
matching at every draw `w`. `bound` bounds accidental matches. If some draw fails matching, a
fresh uniform draw matches with probability at most `linkError`. The continuation must
establish `LivePost`: the retained claims and the crossing equations at the sampled weights.
The error is `cycleWeightError source linkError`. -/
theorem keys_checked (source : CycleSource host p) (stmt : host.Statement)
    (d : o.bundle.Data) (linkError : ℝ≥0∞)
    (terminal : (source.checkedBatch.batch.withHosted a none).TerminalAgrees)
    (bound : ∀ x data, (∃ w, ¬ source.KeyMatching x data w) →
      Pr{let w ← $ᵗ (Fin (linkDrawCount host.phase) → F128)}[source.KeyMatching x data w] ≤ linkError) :
    Checked (source.run stmt) d (∀ w, source.KeyMatching stmt d w)
      (LivePost source) (cycleWeightError source linkError) := by
  exact tested source stmt d linkError terminal source.KeyMatching
    (fun x data h => ((CycleSource.batch_iff source x data h.2).mp h.1).2) bound

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberCycle
