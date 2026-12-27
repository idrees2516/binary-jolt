import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PaddedCycles
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Correction
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Sparse.Cycles
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ChosenKeys
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.CycleRun

/-!
# A corrected cycle member for the load-only key check

For each input statement and datum the correction coefficient is fixed
before the link draw. Subtracting the corresponding protected word from
the memory source preserves its five-factor form. The other four routers
and the provider sources do not read the changed RAM cell.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Reduce.Cycles (TableView)
open EvalContext (mleAt slice)
open Configured.LinkProof (adjust wordCoefficient unchanged_term)
open private Configured.LinkProof.product_initial Configured.LinkProof.adjusted_term from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Correction
open private Configured.LinkProof.core_eval_eq from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Sparse.Cycles
open private extend_eq extend_constant from BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues
open private Native.joined_part Native.scalar_only Native.store_cell Native.load_cell from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement

variable {a : Admitted} {o : ConfiguredOracles a}
    {view : TableView a o.bundle} {p : Placement view} (plan : Native o p)

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

/-- The corrected source is a linear combination of the two cycle tables. -/
private theorem corrected_mle (x : Fin a.logT → F128)
    (u b : Fin (2 ^ a.logT) → F128) (w c : F128) :
    mleAt x (fun i => u i - w * (c * b i)) = mleAt x u - w * (c * mleAt x b) := by
  simp only [mleAt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  apply congrArg (fun r => mleAt x u - r)
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The changed member depends only on the slot statement. At every cycle
point its terminal uses exactly the corrected RAM opening. -/
theorem corrected_routers (scale : plan.Statement → o.bundle.Data → F128) :
    ∃ members : plan.Statement → Fin 5 → CycleMember a o.bundle,
      ∀ (s : plan.Statement) (x : Fin a.logT → F128) (d : o.bundle.Data) (i : Fin 5),
        let u := plan.input s
        let z := scale s d * tableAt a (Memory.Read.protectedResidual (readConfig plan.program)
          (plan.trace d)) (slice u.slotPoint 0 6) x
        Protocol.eq u.outerCyclePoint x * Configured.routerTerm plan.program.configuration.zicclsm
          u.slotPoint (adjust (plan.opening u x d).cells z) i =
          ((members s i).poly (FixedCycleCoordinates.initial a) d).eval x := by
  let wide := plan.program.configuration.zicclsm
  let changed (s : plan.Statement) (d : o.bundle.Data) :=
    let u := plan.input s
    let f := plan.factors u 2 d
    let b := cycleFactor a (Memory.Read.protectedResidual (readConfig plan.program) (plan.trace d))
      (slice u.slotPoint 0 6)
    fun i : Fin 5 => if i = 1 then
      fun j => f 1 j - wordCoefficient wide u.slotPoint * (scale s d * b j)
    else f i
  let memory (s : plan.Statement) : CycleMember a o.bundle :=
    { poly := fun fixed d => Router.Cycles.cycleProduct fixed (changed s d)
      degreeOf_le := fun fixed d => cycleProduct_degreeOf_le fixed (changed s d)
      partialEvalFirst_poly := fun fixed d => partialEvalFirst_cycleProduct fixed (changed s d) }
  refine ⟨fun s i => if i = 2 then memory s else plan.member (plan.input s) i, ?_⟩
  intro s x d i u z
  have original (k : Fin 5) :
      Protocol.eq u.outerCyclePoint x * Configured.routerTerm wide u.slotPoint
        (plan.opening u x d).cells k =
        (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial a)
          (plan.factors u k d)).eval x :=
    (plan.router_product u x d k).symm.trans
      (Configured.LinkProof.product_initial x (plan.factors u k d)).symm
  dsimp only
  by_cases h : i = 2
  case neg =>
    rw [ite_eq_right h, unchanged_term _ _ _ _ i h]
    exact original i
  subst i
  rw [ite_eq_left rfl]
  let m := changed s d
  let f := plan.factors u 2 d
  let v := (plan.opening u x d).cells
  have diff : mleAt x (m 1) = mleAt x (f 1) - wordCoefficient wide u.slotPoint * z := by
    simp only [m, changed, ite_true, f, z, tableAt, u]
    apply corrected_mle (a := a)
  have eq : mleAt x (f 0) = Protocol.eq u.outerCyclePoint x := extend_eq _ _
  have pos : mleAt x (f 2) = v.base.pos0 := rfl
  have access : mleAt x (f 3) = v.base.accessKind := rfl
  have one : mleAt x (f 4) = 1 := extend_constant _ _
  have same (j : Fin 5) (hj : j ≠ 1) : m j = f j := by
    simp only [m, changed, hj, ite_false, f, u]
  change Protocol.eq u.outerCyclePoint x * Configured.routerTerm wide u.slotPoint
    (adjust v z) 2 = (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial a) m).eval x
  rw [Configured.LinkProof.adjusted_term, mul_sub, original 2,
    Configured.LinkProof.product_initial, Configured.LinkProof.product_initial, diff,
    same 0 (by decide), same 2 (by decide), same 3 (by decide), same 4 (by decide),
    eq, pos, access, one]
  ring

/-- A crossing provider reads the destination and increment coordinates.
For both possible registration orders these are unchanged by the correction. -/
private theorem corrected_scalar {B : OracleBundle} {n : ℕ}
    (lo st : Option (Join.CrossingGather B)) (data : B.Data)
    (b : Fin 6 → F128) (x : Fin n → F128)
    (v : CycleValues false (lo.map (·.table.logRecords)).isSome
      (st.map (·.table.logRecords)).isSome) (z : F128) :
    (Join.crossingProvider (logT := n) lo st).SourcesAgree data b x v.expanded →
    (Join.crossingProvider (logT := n) lo st).SourcesAgree data b x (adjust v z).expanded := by
  intro old term
  refine Eq.trans ?_ (old term)
  have read (i : ℕ) :
      (((lo.toList.map fun _ => true) ++ st.toList.map fun _ => false)[i]?).elim 0
        (Join.crossingSource (adjust v z).expanded) =
      (((lo.toList.map fun _ => true) ++ st.toList.map fun _ => false)[i]?).elim 0
        (Join.crossingSource v.expanded) := by
    have store : Join.crossingSource (adjust v z).expanded false =
        Join.crossingSource v.expanded false :=
      (Native.store_cell (adjust v z)).trans (Native.store_cell v).symm
    -- Past the list end both sides are `0`. Plain `rfl` first compares the two
    -- source functions, which fails only after unfolding them.
    have none_elim {f g : Bool → F128} : Option.elim none 0 f = Option.elim none 0 g :=
      (Option.elim_none 0 f).trans (Option.elim_none 0 g).symm
    cases lo with
    | none =>
      cases st with
      | none => exact none_elim
      | some c =>
        cases i with
        | zero => exact store
        | succ => exact none_elim
    | some c =>
      have load : Join.crossingSource (adjust v z).expanded true =
          Join.crossingSource v.expanded true :=
        (Native.load_cell (adjust v z) rfl).trans (Native.load_cell v rfl).symm
      cases i with
      | zero => exact load
      | succ j =>
        cases st with
        | none => exact none_elim
        | some c =>
          cases j with
          | zero => exact store
          | succ => exact none_elim
  exact read term.val

/-- The joined split is fixed before any cycle draw. Its scalar provider
continues to read the same columns at every reported point. -/
theorem corrected_sources (sources : plan.host.SourcesAgree)
    (l : LinkedStatement plan.Statement plan.host.phase) (x : Fin a.logT → F128)
    (d : o.bundle.Data) (z : F128) :
    ∀ pair ∈ plan.host.joined l.statement, pair.1.SourcesAgree d pair.2.bitPoint x
      (adjust (plan.opening (plan.input l.statement) x d).cells z).expanded := by
  intro pair mem
  let v := plan.opening (plan.input l.statement) x d
  have old : pair.1.SourcesAgree d pair.2.bitPoint x v.cells.expanded :=
    sources l x v d rfl pair mem
  have provider := (Native.joined_part (domain := ⟨a.logT⟩) (exit := plan.host.exit)
    plan.registered l.statement pair mem).1
  have scalar := Native.scalar_only plan.load plan.store pair.1 provider
  rw [scalar] at old ⊢
  exact corrected_scalar plan.load plan.store d pair.2.bitPoint x v.cells z old

open PFunctor in
/-- On a fixed transcript both configurations check the same messages.
Only the prover's summands and the output predicate differ. -/
theorem corrected_eval {S : Type} {phase : Option LinkPhase}
    (batch : NativeConfiguration a o S phase)
    (other : LinkedStatement S phase → Fin batch.batch.count → CycleMember a o.bundle)
    (claims : Set (batch.batch.Out × o.bundle.Data))
    (s : S) (d : o.bundle.Data) (tr : OracleTranscript
      (configuredProtocolSpec a.logT phase batch.batch.count batch.batch.Opening)) :
    let changed : NativeConfiguration a o S phase :=
      {batch with batch := {batch.batch with member := other, outputClaims := claims}}
    (configuredProtocol a phase changed none s).eval d tr =
      (configuredProtocol a phase batch none s).eval d tr := by
  cases phase with
  | none =>
    exact Configured.LinkProof.core_eval_eq batch.batch.toMemberBatch
      (batch.batch.firstRouter a none) other claims batch.batch.openingAt s d tr
  | some phase =>
    rw [← Generic.Transcript.append_split (linkPhaseSpec phase) (fun _ =>
      configuredCoreSpec a.logT batch.batch.count batch.batch.Opening) tr]
    generalize Generic.Transcript.split _ _ tr = parts
    rcases parts with ⟨⟨draws, targets, ⟨⟩⟩, rest⟩
    have run := Configured.LinkProof.core_eval_eq batch.batch.toMemberBatch
      (batch.batch.firstRouter a none) other claims batch.batch.openingAt
      (LinkedInput.mk s draws targets) d rest
    dsimp only [configuredProtocol]
    conv_lhs => erw [Choreo.eval_bind]
    conv_rhs => erw [Choreo.eval_bind]
    dsimp only [linkPhase, Choreo.eval, Choreo.withInputOracles]
    exact run

open Integer.Bridge.AdapterProofs
open private forall_append from BinaryJoltQed.Piop.Integer.Bridge.Proofs.Bridge.Adapter
open private CycleSource.members_iff Native.core_at_draw from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching

section Attached

/-! The facts below are stated for a variable host `H`. The kernel then compares the host with
replaced routers and `H` only through the fields of `H`, never by unfolding concrete routers. -/

variable (H : JoinHost a o)
    (members : LinkedStatement H.Statement H.phase → Fin H.native.batch.count →
      CycleMember a o.bundle)
    (cells : LinkedStatement H.Statement H.phase → (Fin a.logT → F128) → o.bundle.Data →
      H.native.batch.Opening)
    (outs : Set (H.native.batch.Out × o.bundle.Data))

/-- The host `H` with other router members, openings and output claims. -/
private def replaced : JoinHost a o :=
  { H with native := { H.native with batch :=
      { H.native.batch with member := members, openingAt := cells, outputClaims := outs } } }

/-- The source `src` read for `replaced`. Its fields do not read the replaced ones. -/
private def replacedSource (src : CycleSource H p) :
    CycleSource (replaced H members cells outs) p :=
  ⟨src.contract, src.native, src.configuration, src.families, src.layout⟩

/-- The true openings of the key batch of `H` at the native cells `cells`. -/
private def keyClaims (links : CycleKeys H) :
    Set ((keyBatch H links).batch.Out × o.bundle.Data) := {q |
  let out := (keyBatch H links).joinOutput q.1
  out.nativeOpening = cells out.linked out.point q.2 ∧
  out.portOpening = H.ports.openingAt out.linked out.point q.2 ∧
  (H.registered.joins = true → ∀ j : Fin H.registered.outputCount,
    out.values j = (H.registered.honestOutputs q.2 (H.bitPoint out)
      (H.cyclePoint out)).getD j 0) ∧
  (keyBatch H links).crossing q.1 = links.openingAt out.linked out.point q.2}

/-- Attach the keys of `src` to the replaced routers. The part of the input that precedes the key
draw includes the joined claim exactly when the registry has a provider. -/
private theorem attached_batch (src : CycleSource H p)
    (prior : H.Statement → o.bundle.Data → Prop)
    (outs_of : ∀ l x v d, v = cells l x d → (H.native.batch.output l x v, d) ∈ outs)
    (ports_of : ∀ l x v d, v = H.ports.openingAt l x d →
      (H.ports.output l x v, d) ∈ H.ports.outputClaims)
    (native : (replaced H members cells outs).native.batch.toMemberBatch.TerminalAgrees)
    (port : ∀ l d, (l, d) ∈ (replaced H members cells outs).portPair.inputLanguage ↔
      prior l.statement d)
    (sources : H.registered.joins = true → (replaced H members cells outs).SourcesAgree) :
    let k := keyBatch H src.links
    ∃ (other : LinkedStatement H.Statement H.phase → Fin k.batch.count →
        CycleMember a o.bundle)
      (fixed : H.Statement → o.bundle.Data → Prop),
      let batch := {k.batch with member := other, outputClaims := keyClaims H cells src.links}
      batch.toMemberBatch.TerminalAgrees ∧
      ∀ (l : LinkedStatement H.Statement H.phase) (d : o.bundle.Data),
        src.pending (H.native.view l.statement).slotPoint l.links d →
        ((l, d) ∈ batch.inputLanguage ↔ fixed l.statement d ∧
          src.KeyMatching l.statement d l.links.draws) := by
  let alt := replaced H members cells outs
  let next := replacedSource H members cells outs src
  have pair := next.portPair_terminal native
  have extend (b : NativeBatch a o H.Statement H.phase)
      (l : LinkedStatement H.Statement H.phase) (d : o.bundle.Data)
      (pending : src.pending (H.native.view l.statement).slotPoint l.links d) :
      (l, d) ∈ (attachKeyLinks b src.links).inputLanguage ↔
        (l, d) ∈ b.inputLanguage ∧ src.KeyMatching l.statement d l.links.draws := by
    let P (z : F128) (m : CycleMember a o.bundle) :=
      ((z, FixedCycleCoordinates.initial a), d) ∈ m.toSummand.language ![0, 1] a.logT
    exact (forall_append P (b.claim l) (src.links.claim l) (b.member l)
      (src.links.member l)).trans (and_congr Iff.rfl (CycleSource.members_iff src l d pending))
  by_cases joins : H.registered.joins = true
  · have full := attachKeys_terminal alt.gatherBatch src.links
      (alt.gatherBatch_terminalAgrees next.contract pair (sources joins))
    dsimp -zeta only [keyClaims]
    rw [keyBatch, ite_eq_left joins]
    intro k
    refine ⟨(attachKeyLinks alt.gatherBatch src.links).member,
      fun s d => prior s d ∧ Join.claimValue (H.joined s) =
        Hosted.cubeSum (Join.joinSummand a.logT (H.joined s) d), ?_⟩
    intro batch
    constructor
    · intro l x opening d valid
      obtain ⟨n, portEq, joint, links⟩ := valid
      exact full l x opening d
        ⟨⟨⟨n, portEq, outs_of _ _ _ _ n, ports_of _ _ _ _ portEq⟩, joint joins⟩, links⟩
    · intro l d pending
      exact (extend alt.gatherBatch l d pending).trans (and_congr
        ((alt.gatherBatch_inputLanguage_iff l d).trans (and_congr (port l d) Iff.rfl)) Iff.rfl)
  · have base : alt.portBatch.toMemberBatch.TerminalAgrees := by
      intro l x opening d valid
      obtain ⟨_, _, n, ports⟩ := valid
      exact pair l x opening d ⟨n, ports⟩
    have full := attachKeys_terminal alt.portBatch src.links base
    dsimp -zeta only [keyClaims]
    rw [keyBatch, ite_eq_right joins]
    intro k
    refine ⟨(attachKeyLinks alt.portBatch src.links).member, prior, ?_⟩
    intro batch
    constructor
    · intro l x opening d valid
      obtain ⟨n, portEq, _, links⟩ := valid
      exact full l x opening d
        ⟨⟨n, portEq, outs_of _ _ _ _ n, ports_of _ _ _ _ portEq⟩, links⟩
    · intro l d pending
      exact (extend alt.portBatch l d pending).trans (and_congr
        ((alt.portBatch_inputLanguage_iff l d).trans (port l d)) Iff.rfl)

end Attached

section Instance

variable (members : plan.Statement → Fin 5 → CycleMember a o.bundle)
    (cells : plan.Statement → (Fin a.logT → F128) → o.bundle.Data → plan.Cells)

/-- The router outputs that report the cells `cells`. -/
private def correctedOuts : Set (plan.host.native.batch.Out × o.bundle.Data) :=
  {q | q.1.2.2 = cells q.1.1.statement q.1.2.1 q.2}

/-- The host of `plan` with the routers `members`, which open the cells `cells`. -/
private abbrev correctedHost : JoinHost a o :=
  replaced plan.host (fun l => members l.statement) (fun l => cells l.statement)
    (correctedOuts plan cells)

/-- The corrected routers agree with their terminal at the cells `cells`. -/
private theorem corrected_native
    (terminal : ∀ (s : plan.Statement) (x : Fin a.logT → F128) (d : o.bundle.Data) (i : Fin 5),
      Protocol.eq (plan.input s).outerCyclePoint x * Configured.routerTerm
        plan.program.configuration.zicclsm (plan.input s).slotPoint (cells s x d).cells i =
        ((members s i).poly (FixedCycleCoordinates.initial a) d).eval x) :
    (correctedHost plan members cells).native.batch.toMemberBatch.TerminalAgrees := by
  intro l x opening d valid
  change opening = cells l.statement x d at valid
  subst opening
  exact terminal l.statement x d

/-- The corrected host has no port links. Its routers and port links hold their claims exactly
when every corrected router does. -/
private theorem corrected_port (l : LinkedStatement plan.Statement plan.host.phase)
    (d : o.bundle.Data) :
    (l, d) ∈ (correctedHost plan members cells).portPair.inputLanguage ↔
      ∀ i : Fin 5, (((plan.input l.statement).folds i, FixedCycleCoordinates.initial a), d) ∈
        (members l.statement i).toSummand.language ![0, 1] a.logT := by
  let alt := correctedHost plan members cells
  let P (z : F128) (m : CycleMember a o.bundle) :=
    ((z, FixedCycleCoordinates.initial a), d) ∈ m.toSummand.language ![0, 1] a.logT
  refine (forall_append P (alt.native.batch.claim l) (alt.portLinks.claim l)
    (alt.native.batch.member l) (alt.portLinks.member l)).trans ?_
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => Fin.elim0 i⟩⟩

/-- The providers read true sources at the cells `cells`. -/
private theorem corrected_agree
    (sources : plan.host.registered.joins = true →
      ∀ (l : LinkedStatement plan.Statement plan.host.phase) x d,
        ∀ pair ∈ plan.host.joined l.statement, pair.1.SourcesAgree d pair.2.bitPoint x
          (cells l.statement x d).cells.expanded)
    (joins : plan.host.registered.joins = true) :
    (correctedHost plan members cells).SourcesAgree := by
  intro l x opening d valid
  change opening = cells l.statement x d at valid
  subst opening
  exact sources joins l x d

end Instance

open scoped ENNReal
open PFunctor FreeM Ledger Ledger.Epoch1
open CrossingRegistration
open CrossingWeight (Separate Combined after_checked after_facts after_error)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open private Native.sound_of_matching from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PhaseSoundness
open private CycleSource.input_of_targets from BinaryJoltQed.Piop.Composition.Proofs.Reduction.Input
open private CrossingRegistration.checked_contract from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private Integer.Bridge.JoinHost.runWith_sound from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
open private key_fields opening_iff from BinaryJoltQed.Piop.Composition.Proofs.Reduction.BatchResult

/-- A revised family of summands can be used on the original wire if the
terminal matches those summands on the revised output relation. -/
private theorem corrected_transfer {S : Type} {phase : Option LinkPhase}
    (old : NativeConfiguration a o S phase)
    (other : LinkedStatement S phase → Fin old.batch.count → CycleMember a o.bundle)
    (claims : Set (old.batch.Out × o.bundle.Data)) (loss : ℝ≥0∞) :
    let alt : NativeConfiguration a o S phase :=
      {old with batch := {old.batch with member := other, outputClaims := claims}}
    (alt.batch.withHosted a none).TerminalAgrees → old.OutputContract →
    LinkPhaseSound loss phase alt none →
    (Choreo.oracleVerifier (configuredProtocol a phase old none)).rbrSoundness
      (configuredInputLanguage phase alt none) (configuredOutputLanguage alt none)
      (configuredRoundError a.logT loss phase old.batch.count old.batch.Opening) := by
  intro alt terminal contract link
  have sound := configured_round_by_round_sound a o S phase alt none loss terminal contract link
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨s,d⟩ bad => ?_
  refine (HostProofs.soundnessTree sound (x := (s,d)) bad).weaken id ?_
  intro tr accepted
  erw [Choreo.oracleVerifier_validAcceptance_iff] at accepted ⊢
  have eq : (configuredProtocol a phase alt none s).eval d tr =
      (configuredProtocol a phase old none s).eval d tr :=
    corrected_eval old other claims s d tr
  erw [eq]
  exact accepted

/-- The corrected router and join identities are fixed before the link draw.
Only the key matching test contributes a link error. -/
private theorem run_with (H : JoinHost a o) (src : CycleSource H p)
    (other : LinkedStatement H.Statement H.phase → Fin src.checkedBatch.batch.count →
      CycleMember a o.bundle)
    (claims : Set (src.checkedBatch.batch.Out × o.bundle.Data))
    (fixed : H.Statement → o.bundle.Data → Prop) (loss : ℝ≥0∞)
    (holds : ∀ s d, H.native.familyHolds s d)
    (bound : ∀ s d, (∃ w, ¬ src.KeyMatching s d w) →
      Pr{let x ← $ᵗ (Fin (linkDrawCount H.phase) → F128)}[src.KeyMatching s d x] ≤ loss)
    (stmt : H.Statement) (d : o.bundle.Data) :
    let old : NativeConfiguration a o H.Statement H.phase := src.checkedBatch.toNativeConfiguration
    let revised : NativeBatch a o H.Statement H.phase :=
      ⟨⟨⟨old.batch.count, other, old.batch.claim, old.batch.Opening, old.batch.openingAt,
          old.batch.Out, old.batch.output, claims⟩, old.batch.terminal⟩,
        old.batch.routers_le, old.batch.outputSlotPoint, old.batch.outputCyclePoint,
        old.batch.outputLinks⟩
    let alt : NativeConfiguration a o H.Statement H.phase :=
      ⟨old.view, revised, old.linkClaimsAt, old.pendingLinks, old.familyHolds⟩
    alt.batch.toMemberBatch.TerminalAgrees →
    (∀ (l : LinkedStatement H.Statement H.phase) (data : o.bundle.Data),
      src.pending (H.native.view l.statement).slotPoint l.links data →
      ((l, data) ∈ alt.batch.inputLanguage ↔ fixed l.statement data ∧
        src.KeyMatching l.statement data l.links.draws)) →
    Checked (H.runWith src.checkedBatch stmt) d (∀ draws, src.KeyMatching stmt d draws)
      (fun r data => (r, data) ∈ configuredOutputLanguage alt none)
      (H.runRoundError loss src.checkedBatch) := by
  intro old revised alt terminal matchesAt
  have project (l : LinkedStatement H.Statement H.phase) (data : o.bundle.Data)
      (core : (l, data) ∈ configuredCoreInputLanguage alt none) :
      fixed l.statement data ∧ src.KeyMatching l.statement data l.links.draws :=
    (matchesAt l data core.2).mp core.1
  have link : LinkPhaseSound loss H.phase alt none := by
    refine Native.sound_of_matching (S := H.Statement) alt fixed src.KeyMatching
      loss project ?_ bound
    intro s data prior allDraws
    refine CycleSource.input_of_targets src s data alt src.targetCount rfl
      ⟨holds s data, src.keySums_of_matching s data allDraws⟩ ?_
    intro l same targets
    subst s
    exact ⟨(matchesAt l data targets).mpr ⟨prior, allDraws l.links.draws⟩, targets⟩
  have sound := Integer.Bridge.JoinHost.runWith_sound H src.checkedBatch loss
    (corrected_transfer old other claims loss terminal
      (CrossingRegistration.checked_contract src) link)
  refine Checked.of_sound sound ?_ (fun _ h => h)
  intro input draws
  obtain ⟨l, same, drawn, core⟩ := Native.core_at_draw alt stmt d input draws
  rw [← same, ← drawn]
  exact (project l d core).2

/-- Before the crossing draw each key weight must be individually correct. After it the same
opening at the cells `cells` travels with the combined equations. -/
private theorem cycle_with (H : JoinHost a o) (src : CycleSource H p)
    (cells : LinkedStatement H.Statement H.phase → (Fin a.logT → F128) → o.bundle.Data →
      H.native.batch.Opening)
    (other : LinkedStatement H.Statement H.phase → Fin (keyBatch H src.links).batch.count →
      CycleMember a o.bundle)
    (fixed : H.Statement → o.bundle.Data → Prop) (loss : ℝ≥0∞)
    (holds : ∀ s d, H.native.familyHolds s d)
    (bound : ∀ s d, (∃ w, ¬ src.KeyMatching s d w) →
      Pr{let x ← $ᵗ (Fin (linkDrawCount H.phase) → F128)}[src.KeyMatching s d x] ≤ loss)
    (crossingOnly : ((H.registered.integer.toList ++ H.registered.products ++
      H.registered.bigint.toList).map Join.Provider.outputCount).sum = 0)
    (stmt : H.Statement) (d : o.bundle.Data) :
    let k := keyBatch H src.links
    let keyed := {k.batch with member := other, outputClaims := keyClaims H cells src.links}
    keyed.toMemberBatch.TerminalAgrees →
    (∀ (l : LinkedStatement H.Statement H.phase) (data : o.bundle.Data),
      src.pending (H.native.view l.statement).slotPoint l.links data →
      ((l, data) ∈ keyed.inputLanguage ↔
        fixed l.statement data ∧ src.KeyMatching l.statement data l.links.draws)) →
    let keep := fun (r : k.batch.Out) (data : o.bundle.Data) =>
      let out := k.joinOutput r
      out.nativeOpening = cells out.linked out.point data ∧
      out.portOpening = H.ports.openingAt out.linked out.point data ∧
      (k.crossing r).cells = (src.links.openingAt out.linked out.point data).cells ∧
      src.pending (H.native.view out.linked.statement).slotPoint out.linked.links data ∧
      Route src data ∧ LiveRanks src data
    Checked (src.run stmt) d (∀ draws, src.KeyMatching stmt d draws)
      (fun y data => keep y.result data ∧ Combined src y.result data y.after.betas)
      (cycleWeightError src loss) := by
  intro k _ terms matchesAt keep
  have batch := run_with H src other (keyClaims H cells src.links) fixed loss holds bound stmt d
    terms matchesAt
  refine CrossingWeight.run_combined src stmt d keep batch ?_
  intro tr _ result r
  let out := k.joinOutput r
  rintro ⟨⟨native, ports, shared, pending, route, ranks⟩, separate⟩
  obtain ⟨_, l, x, opening, _, built, _⟩ := src.runWith_shape stmt d tr
  have actual : r = k.batch.output l x opening := built
  clear_value result
  obtain ⟨weights, suffix⟩ :=
    (CrossingWeight.live_separate_iff src r result.2 route ranks).mp separate
  have joined := (CrossingWeight.joined_values_iff out result.2).mpr
    ⟨fun _ => by simp only [crossingOnly, List.take_zero], suffix⟩
  refine ⟨⟨native, ports, joined, (opening_iff _ _).mpr ⟨shared, weights⟩⟩, ?_⟩
  have points : k.batch.outputSlotPoint r = (H.native.view out.linked.statement).slotPoint ∧
      k.batch.outputLinks r = out.linked.links := by
    unfold out
    rw [actual]
    obtain ⟨_, _, slot, _, links, _⟩ := key_fields (host := H) src.links l x result.2 opening
    let y := k.joinOutput (k.batch.output l x opening)
    have own := src.contract y.linked y.point y.nativeOpening
    exact ⟨slot.trans own.1, links.trans own.2.2⟩
  exact (congrArg₂ (fun s l => src.pending s l result.2) points.1 points.2).mpr pending

/-- Before the crossing draw each key weight must be individually correct.
After it the same corrected opening travels with the combined equations, at the key matching
loss of the replay shape `shape`. -/
theorem corrected_cycle {shape : ReplayShape} (dims : CycleDimensions plan.host shape)
    (members : plan.Statement → Fin 5 → CycleMember a o.bundle)
    (cells : plan.Statement → (Fin a.logT → F128) → o.bundle.Data → plan.Cells)
    (terminal : ∀ (s : plan.Statement) (x : Fin a.logT → F128) (d : o.bundle.Data) (i : Fin 5),
      Protocol.eq (plan.input s).outerCyclePoint x * Configured.routerTerm
        plan.program.configuration.zicclsm (plan.input s).slotPoint (cells s x d).cells i =
        ((members s i).poly (FixedCycleCoordinates.initial a) d).eval x)
    (sources : plan.host.registered.joins = true →
      ∀ (l : LinkedStatement plan.Statement plan.host.phase) x d,
        ∀ pair ∈ plan.host.joined l.statement, pair.1.SourcesAgree d pair.2.bitPoint x
          (cells l.statement x d).cells.expanded)
    (stmt : plan.Statement) (d : o.bundle.Data) :
    let k := keyBatch plan.host plan.source.links
    let keep := fun (r : k.batch.Out) (data : o.bundle.Data) =>
      let out := k.joinOutput r
      out.nativeOpening = cells out.linked.statement out.point data ∧
      out.portOpening = plan.host.ports.openingAt out.linked out.point data ∧
      (k.crossing r).cells = (plan.source.links.openingAt out.linked out.point data).cells ∧
      plan.source.pending (plan.input out.linked.statement).slotPoint out.linked.links data ∧
      Route plan.source data ∧ LiveRanks plan.source data
    let loss := nodeError (phaseLoss shape.linkGroups)
    Checked (plan.source.run stmt) d (∀ draws, plan.source.KeyMatching stmt d draws)
      (fun y data => keep y.result data ∧ Combined plan.source y.result data y.after.betas)
      (cycleWeightError plan.source loss) := by
  obtain ⟨other, fixed, terms, matchesAt⟩ := attached_batch plan.host
    (fun l => members l.statement) (fun l => cells l.statement) (correctedOuts plan cells)
    plan.source (fun s d => ∀ i : Fin 5, (((plan.input s).folds i,
      FixedCycleCoordinates.initial a), d) ∈ (members s i).toSummand.language ![0, 1] a.logT)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (corrected_native plan members cells terminal)
    (corrected_port plan members cells) (corrected_agree plan members cells sources)
  exact cycle_with plan.host plan.source (fun l => cells l.statement) other fixed _
    (fun _ data f _ => plan.valid data f) (plan.key_matching_bound dims) rfl
    stmt d terms matchesAt

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
