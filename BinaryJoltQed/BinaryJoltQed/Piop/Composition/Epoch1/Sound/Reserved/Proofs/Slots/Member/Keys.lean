import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Correction
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Cycle
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Load
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Corrected

/-!
# Testing the crossing keys before interpreting the RAM read

The corrected batch has the same verifier as the actual cycle batch.
Only the semantic opening equation for the native memory member changes.
The key vector is priced at the reserved link draw.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberKeys

open Interactive Interaction PFunctor Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost Ledger Ledger.Epoch1
open Router.Slots (Checked)
open scoped ENNReal
open Memory.Bytecode.HostComposition (errors)
open CrossingWeight (Separate Combined after_checked after_facts after_error)
open private CrossingRegistration.checked_contract from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private Integer.Bridge.JoinHost.runWith_sound from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
open private CycleSource.batch_iff from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison


/-- A sound changed configuration transfers to the original verifier. Only the members and
output claims change, and the verifier reads neither. -/
private theorem transfer_sound {a : Admitted} {o : ConfiguredOracles a} {S : Type}
    {phase : Option LinkPhase} (old : NativeConfiguration a o S phase)
    (other : LinkedStatement S phase → Fin old.batch.count → CycleMember a o.bundle)
    (claims : Set (old.batch.Out × o.bundle.Data)) {input : Set (S × o.bundle.Data)}
    {loss : ℝ≥0∞} :
    let alt : NativeConfiguration a o S phase :=
      {old with batch := {old.batch with member := other, outputClaims := claims}}
    (Choreo.oracleVerifier (configuredProtocol a phase alt none)).rbrSoundness input
      (configuredOutputLanguage alt none)
      (configuredRoundError a.logT loss phase (alt.batch.withHosted a none).count
        (alt.batch.withHosted a none).Opening) →
    (Choreo.oracleVerifier (configuredProtocol a phase old none)).rbrSoundness input
      (configuredOutputLanguage alt none)
      (configuredRoundError a.logT loss phase (old.batch.withHosted a none).count
        (old.batch.withHosted a none).Opening) := by
  intro alt sound
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨s, d⟩ bad => ?_
  refine (HostProofs.soundnessTree sound (x := (s, d)) bad).weaken id ?_
  intro tr accepted
  erw [Choreo.oracleVerifier_validAcceptance_iff] at accepted ⊢
  have eq : (configuredProtocol a phase alt none s).eval d tr =
      (configuredProtocol a phase old none s).eval d tr :=
    CrossingObligations.corrected_eval old other claims s d tr
  erw [eq]
  exact accepted

/-- The checked batch at one input, read with the output language of a changed configuration.
Stated for any host, so that Lean compares the two batches only as free variables. -/
private theorem batch_checked {a : Admitted} {o : ConfiguredOracles a} (host : JoinHost a o)
    (batch : host.Batch)
    (other : LinkedStatement host.Statement host.phase → Fin batch.batch.count →
      CycleMember a o.bundle)
    (claims : Set (batch.batch.Out × o.bundle.Data)) {input : Set (host.Statement × o.bundle.Data)}
    (loss : ℝ≥0∞) (stmt : host.Statement) (d : o.bundle.Data) :
    let alt : NativeConfiguration a o host.Statement host.phase :=
      {batch.toNativeConfiguration with
        batch := {batch.batch with member := other, outputClaims := claims}}
    (Choreo.oracleVerifier (configuredProtocol a host.phase alt none)).rbrSoundness input
      (configuredOutputLanguage alt none)
      (configuredRoundError a.logT loss host.phase (alt.batch.withHosted a none).count
        (alt.batch.withHosted a none).Opening) →
    Checked (host.runWith batch stmt) d ((stmt, d) ∈ input)
      (fun r e => (r, e) ∈ configuredOutputLanguage alt none) (host.runRoundError loss batch) :=
  fun link => Router.Slots.Checked.of_sound
    (Integer.Bridge.JoinHost.runWith_sound host batch loss
      (transfer_sound batch.toNativeConfiguration other claims link)) id (fun _ h => h)

/-- Changing the members and output claims keeps the output contract. -/
private theorem contract_of {a : Admitted} {o : ConfiguredOracles a} {S : Type}
    {phase : Option LinkPhase} (old : NativeConfiguration a o S phase)
    (other : LinkedStatement S phase → Fin old.batch.count → CycleMember a o.bundle)
    (claims : Set (old.batch.Out × o.bundle.Data)) (contract : old.OutputContract) :
    ({old with batch := {old.batch with member := other, outputClaims := claims}} :
      NativeConfiguration a o S phase).OutputContract :=
  contract

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)
    (z : F128)

set_option hygiene false in
local notation "original" => (CoveredCycles.integer front fit pointer route cov xs).checked
set_option hygiene false in
local notation "actual" => (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
set_option hygiene false in
local notation "changed" => MemberCorrection.source front fit pointer route cov xs z
set_option hygiene false in
local notation "other" => MemberCorrection.revised front fit pointer route cov xs z

/-- Repack the same reported fields at the corrected interpretation. -/
private def repack (r : (keyBatch actual (original).links).batch.Out) :
    (keyBatch other (changed).links).batch.Out :=
  let out := (keyBatch actual (original).links).joinOutput r
  let native : (other).Output :=
    ⟨out.linked, out.point, out.nativeOpening, out.portOpening, out.values⟩
  (native, out.linked, out.point, (keyBatch actual (original).links).crossing r)

/-- The key and trace weights are still combined at the original betas. -/
private def post (y : CycleResult actual (original).links p) (d : B.Data) : Prop :=
  LiveKeep changed (repack front fit pointer route cov xs z y.result) d ∧
    CrossingWeight.Combined original y.result d y.after.betas

section Members

/-! The facts below are stated for a variable native batch `routers` and variable replaced
fields. The kernel then compares the two hosts' batches only as free variables. -/

variable (routers : NativeBatch b.admitted (cycleOracles b) (actual).Statement (actual).phase)
    (wire : routers.Opening = (actual).native.batch.Opening)
    (src : CycleSource (MemberCorrection.withBatch actual routers wire) p)
    (members : LinkedStatement (actual).Statement (actual).phase → Fin routers.count →
      CycleMember b.admitted B)
    (openings : LinkedStatement (actual).Statement (actual).phase →
      (Fin b.admitted.logT → F128) → B.Data → routers.Opening)
    (outputs : Set (routers.Out × B.Data))

set_option hygiene false in
local notation "baseHost" => MemberCorrection.withBatch actual routers wire
set_option hygiene false in
local notation "memberHost" =>
  MemberCorrection.withMembers actual routers wire members openings outputs
set_option hygiene false in
local notation "memberSrc" =>
  MemberCorrection.sourceWith actual routers wire src members openings outputs

/-- Repack the same reported fields at the replaced members. -/
private def repackWith (r : (keyBatch baseHost src.links).batch.Out) :
    (keyBatch memberHost (memberSrc).links).batch.Out :=
  let out := (keyBatch baseHost src.links).joinOutput r
  let native : (memberHost).Output :=
    ⟨out.linked, out.point, out.nativeOpening, out.portOpening, out.values⟩
  (native, out.linked, out.point, (keyBatch baseHost src.links).crossing r)

set_option hygiene false in
local notation "repacked" =>
  repackWith front fit pointer route cov xs routers wire src members openings outputs

/-- Repacking keeps the slot point and the link data of the output. -/
private theorem repacked_points (q : (keyBatch baseHost src.links).batch.Out) :
    (keyBatch memberHost (memberSrc).links).batch.outputSlotPoint (repacked q) =
        (keyBatch baseHost src.links).batch.outputSlotPoint q ∧
      (keyBatch memberHost (memberSrc).links).batch.outputLinks (repacked q) =
        (keyBatch baseHost src.links).batch.outputLinks q :=
  ⟨rfl, rfl⟩

/-- The checked configuration of `src` with the members and output claims of `memberSrc`. -/
private abbrev correctedWith : NativeConfiguration b.admitted (cycleOracles b)
    (baseHost).Statement (baseHost).phase :=
  let old := src.checkedBatch.toNativeConfiguration
  let next := (memberSrc).checkedBatch.toNativeConfiguration
  let kept : Set (old.batch.Out × B.Data) :=
    {q | (repacked q.1, q.2) ∈ next.batch.outputClaims}
  {old with batch := {old.batch with member := next.batch.member, outputClaims := kept}}

set_option hygiene false in
local notation "corrected" =>
  correctedWith front fit pointer route cov xs routers wire src members openings outputs

/-- The corrected core input still fixes the key test. -/
private theorem keys_with (x : LinkedStatement (baseHost).Statement (baseHost).phase)
    (e : B.Data) (h : (x, e) ∈ configuredCoreInputLanguage corrected none) :
    src.KeyMatching x.statement e x.links.draws :=
  ((CycleSource.batch_iff (memberSrc) x e h.2).mp h.1).2

/-- The corrected configuration is sound for the key test. -/
private theorem link_with
    (terminal : ((memberSrc).checkedBatch.batch.withHosted b.admitted none).TerminalAgrees)
    (s : ReplayShape) (dims : CycleDimensions baseHost s) :
    (Choreo.oracleVerifier (configuredProtocol b.admitted (baseHost).phase corrected
      none)).rbrSoundness
      {q | ∀ w, src.KeyMatching q.1 q.2 w} (configuredOutputLanguage corrected none)
      (configuredRoundError b.admitted.logT (nodeError (phaseLoss s.linkGroups))
        (baseHost).phase ((corrected).batch.withHosted b.admitted none).count
        ((corrected).batch.withHosted b.admitted none).Opening) :=
  let old := src.checkedBatch.toNativeConfiguration
  let next := (memberSrc).checkedBatch.toNativeConfiguration
  let kept : Set (old.batch.Out × B.Data) :=
    {q | (repacked q.1, q.2) ∈ next.batch.outputClaims}
  MemberCycle.draw_input corrected (nodeError (phaseLoss s.linkGroups)) terminal
    (contract_of old next.batch.member kept (CrossingRegistration.checked_contract src))
    src.KeyMatching (keys_with front fit pointer route cov xs routers wire src members openings
      outputs) (fun x e bad => MemberLoad.key_matching_bound src dims x e bad)

/-- A key discrepancy is tested with the replaced members. The prover sees the same checks
and returns the same fields in both interpretations. -/
private theorem checked_with
    (terminal : ((memberSrc).checkedBatch.batch.withHosted b.admitted none).TerminalAgrees)
    (s : ReplayShape) (dims : CycleDimensions baseHost s) (stmt : (baseHost).Statement)
    (d : B.Data) :
    Checked (src.run stmt) d (∀ w, src.KeyMatching stmt d w)
      (fun y d => LiveKeep (memberSrc) (repacked y.result) d ∧
        CrossingWeight.Combined src y.result d y.after.betas)
      (cycleWeightError src (nodeError (phaseLoss s.linkGroups))) := by
  let old := src.checkedBatch.toNativeConfiguration
  let next := (memberSrc).checkedBatch.toNativeConfiguration
  let kept : Set (old.batch.Out × B.Data) :=
    {q | (repacked q.1, q.2) ∈ next.batch.outputClaims}
  have batch := batch_checked baseHost src.checkedBatch next.batch.member kept
    (nodeError (phaseLoss s.linkGroups)) stmt d
    (link_with front fit pointer route cov xs routers wire src members openings outputs
      terminal s dims)
  refine CrossingWeight.run_combined src stmt d
    (fun r e => LiveKeep (memberSrc) (repacked r) e) batch ?_
  intro tr _ result r
  rintro ⟨⟨base, prior, cells, pending, routed, ranks⟩, separate⟩
  obtain ⟨_, linked, point, opening, _, built, _⟩ := src.runWith_shape stmt d tr
  have eq : r = (keyBatch baseHost src.links).batch.output linked point opening := built
  clear_value result
  let moved := repacked r
  have shape : moved = (keyBatch memberHost (memberSrc).links).batch.output linked point
      opening := by
    change repacked r = _
    rw [eq]
    rfl
  obtain ⟨weights, suffix⟩ :=
    (CrossingWeight.live_separate_iff (memberSrc) moved result.2 routed ranks).mp separate
  have joined := (CrossingWeight.joined_values_iff
    ((keyBatch memberHost (memberSrc).links).joinOutput moved) result.2).mpr ⟨prior, suffix⟩
  have lang := ((memberSrc).key_output_iff moved result.2 linked point opening shape).mpr
    ⟨base, joined, cells, weights, pending⟩
  refine ⟨lang.1, ?_⟩
  have pending := lang.2
  change (memberSrc).pending
    ((keyBatch memberHost (memberSrc).links).batch.outputSlotPoint (repacked r))
    ((keyBatch memberHost (memberSrc).links).batch.outputLinks (repacked r)) result.2 at pending
  obtain ⟨slot, links⟩ :=
    repacked_points front fit pointer route cov xs routers wire src members openings outputs r
  rw [slot, links] at pending
  show src.pending ((keyBatch baseHost src.links).batch.outputSlotPoint r)
    ((keyBatch baseHost src.links).batch.outputLinks r) result.2
  exact pending

end Members

/-- A key discrepancy is tested with a corrected memory opening. The prover
sees the same checks and returns the same fields in both interpretations. -/
private theorem checked (s : ReplayShape) (dims : CycleDimensions actual s)
    (stmt : (actual).Statement) (d : B.Data) :
    Checked ((original).run stmt) d (∀ w, (original).KeyMatching stmt d w)
      (post front fit pointer route cov xs z)
      (cycleWeightError original (nodeError (phaseLoss s.linkGroups))) :=
  checked_with front fit pointer route cov xs (actual).native.batch rfl original _ _ _
    (MemberCorrection.revised_terminal front fit pointer route cov xs z) s dims stmt d

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberKeys
