import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Bytecode
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CompressedRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.OpeningRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Coverage
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
import BinaryJoltQed.Piop.Integer.Records.Proofs.VerifiedDigits
import BinaryJoltQed.Piop.Ledger.Proofs.Records

/-!
# Pointer and coverage claims of the reserved reader

The original projection determines the pointer digits, the Advice flag and the immediate.
Consequently the three tests are independent of the auxiliary message and of the rebinding
of endpoints after the outer batch. Coverage registration passes a single sum to the slot
prefix. The shared record draw checks the pointer residual and the columns together.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction Verifier.Transcript
open Integer (multilinearAt)
open Classical
open Integer.Bridge Ledger CrossingRegistration CrossingRegistration.IntegerHost
open Spec.Epoch1 (Shape Instance)
open Router.Slots (Checked Errors)

variable {B : OracleBundle} {v : BridgeView B}

/-- The two membership sources depend only on the trace and the pointer indicators. -/
private theorem membership_iff (v : BridgeView B) (d : B.Data) :
    MembershipHolds v d ↔
      ∀ r : Fin (2 ^ v.logRecords), r.val < v.live →
        v.recordBit .advice d r ⟨0, Nat.two_pow_pos _⟩ = 1 ∧
        ∑ bit, bitPacking bit * v.recordBit .imm d r bit =
          rawField (v.registration.recordCode r) := by
  simp only [MembershipHolds, BridgeView.virtualSource, v.registration.advice_eq,
    v.registration.imm_eq]

/-- Auxiliary values never enter a stored pointer indicator. -/
private theorem same_entries {d e : B.Data} (cells : v.pointer.cell d = v.pointer.cell e) :
    v.pointer.entryAt d = v.pointer.entryAt e := by
  have stored : v.pointer.stored d = v.pointer.stored e := by
    funext r digit j
    unfold PointerLayout.stored
    rw [cells]
  funext r digit j
  simp only [PointerLayout.entryAt, stored]

/-- All three tests are functions of the original cells, including on malformed sheets. -/
private theorem same_tests {d e : B.Data} (cells : v.pointer.cell d = v.pointer.cell e)
    (hot : v.pointer.OneHot v.live d) (parity : ParityCoverage v d) :
    v.pointer.OneHot v.live e ∧ ParityCoverage v e ∧
      (MembershipHolds v d → MembershipHolds v e) := by
  have entries := same_entries (v := v) cells
  have indicators : v.pointerIndicator d = v.pointerIndicator e := by
    funext r t
    simp only [BridgeView.pointerIndicator, PointerLayout.indicator, entries]
  have trace : v.trace d = v.trace e := by
    funext t j
    simp only [BridgeView.trace, cells]
  have advice : v.adviceTable d = v.adviceTable e := by
    rw [BridgeView.adviceTable, BridgeView.adviceTable, trace]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [PointerLayout.OneHot, entries] using hot
  · simpa only [ParityCoverage, liveCountTable, indicators, BridgeView.otherCountTable,
      advice] using parity
  · intro member
    rw [membership_iff] at member ⊢
    simpa only [BridgeView.recordBit, indicators, BridgeView.nativeSource, advice, trace]
      using member

/-- The front may attach an auxiliary table. Every agreeing reading sees the same cells
as the datum that the front passed on. -/
theorem reading_inherits_tests {s : Shape} {on : s.placement.integer ≠ none}
    {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    {i : Instance s} {w : s.Sheets} (r : ReaderReading on cursor π i w) :
    let k := PublicVerifier.input on i cursor
    let b := readerBridge on cursor i π
    ∀ d, (SparseReport.selected k.u k.v k.a).queries.original.f d = k.read w →
      b.pointer.OneHot b.live d → ParityCoverage b d →
      r.1.Pointers ∧ r.1.Parity ∧ (MembershipHolds b d → r.1.Membership) := by
  intro k b d same
  have original : (SparseReport.selected k.u k.v k.a).queries.original.f r.1.data =
      k.read w := r.2.1
  intro hot parity
  refine same_tests (v := b) (d := d) (e := r.1.data) ?_ hot parity
  funext t j
  exact (k.selected.flat d t j).trans ((congrFun (congrFun (congrFun
    (same.trans original.symm) _) _) _).trans (k.selected.flat r.1.data t j).symm)

/-- In the mirror weights the residual has zero constant term. -/
private theorem affine (c : PointerCertificateView v) (x : Fin v.logT → F128) :
    AffineMirrorResidual c x := by
  intro d r
  obtain ⟨a, eq⟩ := ((pointer_residual_degrees v c d).2 r).2 x
  exact ⟨0, a, fun w => (eq w).trans (zero_add _).symm⟩

/-- The contribution message does not advance the ledger. The entire certificate and
the column coefficients occupy one row, also when the read plan is empty. -/
theorem record_preparation_price (c : PointerCertificateView v) (n : ℕ)
    (u : Choreo.UniformChallenges (sharedRecordProtocolSpec v c n))
    (tail : List Ledger.Epoch1.Node) :
    PathBudget.atNode u (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ :: tail) =
      sharedRecordRbrError v c n := by
  let w : Choreo.UniformChallenges (sharedRecordProtocolSpec v c n) :=
    .message _ fun _ => .challenge _ .done
  rw [(PathBudget.uniform_independent u w _).2]
  have pos : 0 < pointerDrawCount v c + n := by unfold pointerDrawCount; omega
  funext node
  rcases node with ⟨_ | ⟨_, ⟨⟩ | ⟨⟨⟩, child⟩⟩, h⟩
  · exact nomatch h
  · change (if Subsingleton (Fin (pointerDrawCount v c + n) → F128) then 0 else
      PathBudget.lookup (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ :: tail) 0) =
        nodeError (v.logRecords + 3)
    exact ite_eq_right (BinarySample.vector pos).charged
  · exact child.elim

/-- A successful reduction of the record member and folded column authenticates the
preparation input at the sampled cycle point. -/
theorem record_preparation_checked (m : MJoin v) (c : PointerCertificateView v)
    (after : m.toJoinHost.AfterBatch) (d : B.Data) :
    let x := m.toJoinHost.cyclePoint after.output
    let bits := m.toJoinHost.bitPoint after.output
    let reads := Integer.Bridge.readPlan v
    let input := m.mInput after.output after.outcome
    Checked (prepareSharedRecords v c x reads.length input) d
      ((input, d) ∈ recordPreparationInputLanguage v c m.weights bits x reads.get)
      (fun out data => (out, data) ∈
        recordPreparationOutputLanguage v c m.weights bits x reads.get)
      (sharedRecordRbrError v c reads.length) := by
  intro x bits reads input
  have sound := shared_records_round_by_round_sound v c m.weights bits x reads.get (affine c x)
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  exact Checked.of_sound (s := prepareSharedRecords v c x reads.length) (a := input)
    (d := d) sound id (fun _ h => h)

/-- The record input implies the two sampled identities once the native Advice and
other-count openings are authenticated. -/
private theorem sampled_identities (m : MJoin v) (c : PointerCertificateView v)
    (after : m.toJoinHost.AfterBatch) (d : B.Data)
    (prep : (m.mInput after.output after.outcome, d) ∈
      recordPreparationInputLanguage v c m.weights (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output) (Integer.Bridge.readPlan v).get)
    (advice : m.toJoinHost.advice after.output =
      multilinearAt (m.toJoinHost.cyclePoint after.output) (v.adviceTable d))
    (other : m.toJoinHost.otherCounts after.output after.outcome =
      multilinearAt (m.toJoinHost.cyclePoint after.output) (v.otherCountTable d)) :
    m.residualsAt c after.output d := by
  refine ⟨prep.2.2.2, ?_⟩
  rw [CertificateProofs.count_eq c d, ← advice, ← other]
  exact prep.2.1

/-- Transport a certificate through a wire equality and a change of the input bundle.
Only the ordered checks enter the leaf test. -/
theorem checked_of_wire_eq {A C : OracleBundle} {p q : OracleProtocolSpec}
    (eq : p = q) (u : Choreo.HasUniformChallenges p) (w : Choreo.HasUniformChallenges q)
    (target : Script A .empty Unit p) (source : Script C .empty Unit q)
    (d : A.Data) (e : C.Data) (nodes : List Ledger.Epoch1.Node) {state : Prop}
    (same : ∀ tr, (target.eval d tr).1 = (source.eval e (GroupedSlots.pull eq tr)).1)
    (cert : @Checked C .empty Unit q w source e state (fun _ _ => True)
      (PathBudget.atNode w.uniform nodes)) :
    @Checked A .empty Unit p u target d state (fun _ _ => True)
      (PathBudget.atNode u.uniform nodes) := by
  subst q
  rw [(PathBudget.uniform_independent u.uniform w.uniform nodes).2]
  have moved : @Checked C .empty Unit p u source e state (fun _ _ => True)
      (PathBudget.atNode w.uniform nodes) :=
    CrossingRegistration.rbrTree_change_sampler (u := w) (v := u) cert
  obtain ⟨tree⟩ := moved
  refine ⟨tree.weaken (fun h => h) ?_⟩
  intro tr h
  exact ⟨fun chk mem => h.1 chk ((same tr).symm ▸ mem), trivial⟩

/-- The public wire uses exactly the checks of the selected reader on the packed sheets. -/
theorem public_reserved_checked {s : Shape} (on : s.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data)
    (state : Prop) :
    let k := PublicVerifier.input on i cursor
    let moves := SparseReport.moves k.host
    @Checked (k.u.front k.v k.a).stage.bundle .empty Unit moves.spec ⟨moves.uniform⟩
      (SparseReport.run k.host π ρ k.seed) (k.read d.2) state (fun _ _ => True)
      (PathBudget.atNode moves.uniform (reservedNodes s)) →
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d state (fun _ _ => True)
      (reservedRate on) := by
  intro k moves cert
  exact checked_of_wire_eq (CommonSchedule.spec_eq on k) (CommonSchedule.reservedUniform s on)
    ⟨moves.uniform⟩ (PublicVerifier.reservedRemaining on cursor π ρ i)
    (SparseReport.run k.host π ρ k.seed) d (k.read d.2) (reservedNodes s)
    (fun tr => congrArg Prod.fst (PublicVerifier.reserved_eval on cursor π ρ i d tr)) cert

open scoped ENNReal
open Router.Cycles PFunctor Verifier
open Memory.Bytecode.HostComposition (errors)
open private Integer.Bridge.CycleProofs.configured_tree from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.CycleResidual
open private Integer.Bridge.MJoin.failed_identity Integer.Bridge.JoinHost.runWith_sound from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join
open private CrossingRegistration.checked_contract from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

variable {p : Placement (committedTable v)}

/-- Attaching the two key columns does not change the join's cycle point. -/
private theorem key_point (m : MJoin v) (s : CycleSource m.toJoinHost p) :
    let k := keyBatch m.toJoinHost s.links
    ∀ r : k.batch.Out, k.batch.outputCyclePoint r = m.toJoinHost.cyclePoint (k.joinOutput r) := by
  unfold keyBatch
  split <;> exact fun _ => rfl

/-- Apply the nonzero identity test to the reader's key batch. The polynomial is fixed
before the link coefficients and all cycle coordinates are drawn. -/
private theorem batch_identities (m : MJoin v) (s : CycleSource m.toJoinHost p)
    (c : PointerCertificateView v) (loss : ℝ≥0∞) :
    let h := m.toJoinHost
    let b := s.checkedBatch
    (Choreo.oracleVerifier (h.runWith b)).rbrSoundness
      {x | v.pointer.OneHot v.live x.2 ∧ ParityCoverage v x.2}
      {y | m.residualsAt c (b.result y.1) y.2}
      (h.runRoundError loss b) := by
  intro h b
  apply Integer.Bridge.JoinHost.runWith_sound h b loss
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨stmt, d⟩ bad => ?_
  apply Classical.choice
  obtain ⟨q, hd, ne, kill⟩ := Integer.Bridge.MJoin.failed_identity m c d bad
  constructor
  refine (Integer.Bridge.CycleProofs.configured_tree b.toNativeConfiguration stmt d loss
    (CrossingRegistration.checked_contract s) q hd ne).weaken (fun hn => hn) ?_
  intro tr ha
  rw [Choreo.oracleVerifier_validAcceptance_iff] at ha
  intro result same
  rw [show b.batch.outputCyclePoint result.1 = h.cyclePoint (b.result result.1) from
    key_point m s result.1]
  refine kill (b.result result.1) ?_
  rw [← same]
  exact ha.2

/-- The crossing draw retains the residuals at the same point and on the same data.
The continuation can therefore discharge them using shared record preparation. -/
theorem cycle_residuals_checked (m : MJoin v) (s : CycleSource m.toJoinHost p)
    (c : PointerCertificateView v) (stmt : m.toJoinHost.Statement) (d : B.Data)
    (loss : ℝ≥0∞) :
    Checked (s.run stmt) d (v.pointer.OneHot v.live d ∧ ParityCoverage v d)
      (fun y e => m.residualsAt c y.after.output e) (cycleWeightError s loss) := by
  let h := m.toJoinHost
  have sound := batch_identities m s c loss
  have batch : Checked (h.runWith s.checkedBatch stmt) d
      (v.pointer.OneHot v.live d ∧ ParityCoverage v d)
      (fun r e => m.residualsAt c (s.checkedBatch.result r) e)
      (h.runRoundError loss s.checkedBatch) :=
    Checked.of_sound sound id (fun _ a => a)
  unfold CycleSource.run
  refine Checked.bind_evaluated (q := FreeM.append h.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (CrossingWeight.after_error h) (fun _ => 0))
    batch ?_
  intro tr _
  let result := ((h.runWith s.checkedBatch stmt).eval d tr).2
  let out := (keyBatch h s.links).toBatch.result result.1
  let keep := m.residualsAt c out result.2
  have carry : Checked (h.afterBatch out) result.2 keep (fun _ _ => keep)
      (CrossingWeight.after_error h) :=
    ⟨HostProofs.staticTree fun _ accepted => accepted.2⟩
  refine Checked.bind_evaluated (q := OracleProtocolSpec.done) (cost := fun _ => 0) carry ?_
  intro u passed
  let post := ((h.afterBatch out).eval result.2 u).2
  have same : post.2 = result.2 := (CrossingWeight.after_facts out result.2 u passed).2.1
  refine ⟨.done fun hn accepted => hn ?_⟩
  exact (congrArg (m.residualsAt c out) same).mp accepted.2

open Hosted Reduce.Cycles
open private CrossingRegistration.no_classes from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PreparedReads
open private Native.zero_flags from BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleCharges
open private CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

/-- There are no port flag, class or product counts on the reserved wire. -/
private theorem other_counts (m : MJoin v) (s : IntegerSource m p)
    (after : m.toJoinHost.AfterBatch) (d : B.Data) :
    m.toJoinHost.otherCounts after.output after.outcome =
      multilinearAt (m.toJoinHost.cyclePoint after.output) (v.otherCountTable d) := by
  have flags : portFlagsOf m.toJoinHost.families.phase = 0 := by
    rw [s.families, Join.Families.phase, Join.CrossingLinks.phase]
    split <;> rfl
  have counts {shape : List ℕ} (h : shape = []) (x : ProductOutcome shape) :
      x.counts = [] := by subst shape; rfl
  rw [JoinHost.otherCounts, Native.zero_flags flags, CrossingRegistration.no_classes m s,
    counts s.checked.afterBatch_shape.1]
  simp [multilinearAt, BridgeView.otherCountTable]

/-- The host checks the original record polynomial because the degree cap is exact.
The extra column uses the cycle point carried in the final reduction record. -/
theorem prepared_record_output (m : MJoin v) (after : m.toJoinHost.AfterBatch)
    {c : PointerCertificateView v}
    (prepared : RecordPreparation v c (Integer.Bridge.readPlan v).length)
    (d : B.Data) (record : StageInput v.admitted)
    (point : pointOf record.r₃ = m.toJoinHost.cyclePoint after.output)
    (target : let claim := integerRecord m after prepared
              claim.target = cubeSum (claim.member.summand d))
    (column : ∀ claim ∈ integerColumn m after prepared,
      termsSum ((committedTable v).traceRow d)
        (addedClaimTerms record ![claim] ![1]) = claim.value) :
    ((m.mInput after.output after.outcome, prepared), d) ∈
      recordPreparationOutputLanguage v c m.weights (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output) (Integer.Bridge.readPlan v).get := by
  refine ⟨?_, ?_⟩
  · simp only [integerRecord, recordMember_summand] at target
    exact target
  · have folded := (bridge_column_claim_iff v record (m.toJoinHost.bitPoint after.output)
      (Integer.Bridge.readPlan v).get prepared.readCoefficients
      (m.mInput after.output after.outcome).reads d (by rw [ReadPlanMatches, List.ofFn_get])).mp column
    rw [point] at folded
    exact folded

/-- Every report of the first hosted member is authenticated by the corresponding
tensor in the integer prefix of the final family. -/
private theorem prepared_tensors (m : MJoin v) (after : m.toJoinHost.AfterBatch)
    {c : PointerCertificateView v}
    (prepared : RecordPreparation v c (Integer.Bridge.readPlan v).length)
    {shapes : List MemberShape}
    (out : HostOutput (addressShape v.admitted) (recordShape v c :: shapes)) (d : B.Data)
    (trueCells : ∀ t ∈ integerTensors m after prepared (shapes := shapes) out,
      ∑ j, ∑ z, t.weight j z * (committedTable v).cells d j z = t.value) :
    out.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
      (integerRecord m after prepared).member.outputs d (tailPoint v.logRecords out.1) := by
  refine funext ((pointer_claims_iff v c (m.toJoinHost.cyclePoint after.output)
    (mirrorCoefficients prepared.pointerDraws) (tailPoint v.logRecords out.1)
    (out.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩) d).mp ?_)
  intro i
  exact trueCells _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Once Advice is authenticated, the only obligations passed to memory by the cycle
identity test are the hosted sum and the folded column. -/
theorem sampled_identities_checked (m : MJoin v) (s : IntegerSource m p)
    (c : PointerCertificateView v) (after : m.toJoinHost.AfterBatch) (d : B.Data) :
    let x := m.toJoinHost.cyclePoint after.output
    let reads := Integer.Bridge.readPlan v
    let input := m.mInput after.output after.outcome
    Checked (prepareSharedRecords v c x reads.length input) d
      (m.residualsAt c after.output d)
      (fun out data => (out, data) ∈ recordPreparationOutputLanguage v c m.weights
          (m.toJoinHost.bitPoint after.output) x reads.get ∧
        m.toJoinHost.advice after.output = multilinearAt x (v.adviceTable d))
      (sharedRecordRbrError v c reads.length) := by
  intro x reads input
  exact (CrossingRegistration.carry_checked (record_preparation_checked m c after d)
    (m.toJoinHost.advice after.output = multilinearAt x (v.adviceTable d))).weaken
    (fun h => sampled_identities m c after d h.1 h.2 (other_counts m s after d))
    (fun _ _ h => h)

open Openings
open PathBudget (atNode)
open private CrossingRegistration.same_schedule from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OuterCycles
open private run_applyBatch from BinaryJoltQed.Piop.Composition.Proofs.Carry
open private Router.Slots.Checked.rejected from
  BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness
/-- Split a ledger at an evaluated batch, allowing a change of oracle bundle.
The schedule equality is needed only when a transcript actually exists. -/
theorem checked_split_at_batch {C : OracleBundle} {X : Type} {a b wire : OracleProtocolSpec}
    [ua : Choreo.HasUniformChallenges a] [ub : Choreo.HasUniformChallenges b]
    [uw : Choreo.HasUniformChallenges wire]
    (batch : Script B C X a) (phases : PhaseMap a) (rest : X → Batches C)
    (runs : ∀ x, (rest x).Follows b) (h : (Batches.step batch phases rest).Follows wire)
    (d : B.Data) {state : Prop} {mid : X → C.Data → Prop} {err : Errors a}
    (nodes later : List Ledger.Epoch1.Node)
    (prices : ∀ w : Choreo.UniformChallenges (FreeM.append a fun _ => b),
      atNode w nodes = errors err (atNode ub.uniform later))
    (first : Checked batch d state mid err)
    (next : ∀ tr : OracleTranscript a, let r := batch.eval d tr
      (∀ chk ∈ r.1, chk.holds = true) →
      Checked ((rest r.2.1).run b (runs r.2.1)) r.2.2 (mid r.2.1 r.2.2)
        (fun _ _ => True) (atNode ub.uniform later)) :
    Checked ((Batches.step batch phases rest).run wire h) d state
      (fun _ _ => True) (atNode uw.uniform nodes) := by
  have bound := Checked.bind_evaluated (k := fun x => (rest x).run b (runs x))
    (cost := atNode ub.uniform later) (post := fun _ _ => True) first next
  by_cases available : Nonempty (OracleTranscript wire)
  · obtain ⟨tr⟩ := available
    have eq : wire = FreeM.append a (fun _ => b) :=
      CrossingRegistration.same_schedule (Batches.step batch phases rest)
        h ⟨b, rfl, runs⟩ d tr
    subst wire
    have bind : (Batches.step batch phases rest).run _ h =
        batch.bind (fun x => (rest x).run b (runs x)) :=
      run_applyBatch (fun _ : Unit => batch) id phases (fun _ : Unit => rest)
        (fun _ => runs) (fun _ => h) () tr
    rw [bind, prices]
    exact CrossingRegistration.rbrTree_change_sampler (u := @Choreo.HasUniformChallenges.append a
      (fun _ => b) ua (fun _ => ub)) (v := uw) bound
  · exact ⟨Router.Slots.Checked.rejected fun tr _ => available ⟨tr⟩⟩

open private ReductionRows.host_draws ReductionRows.host_price from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReductionRows
open private CompressedRows.receiver CompressedRows.regroup from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CompressedRows
open private Reduce.Cycles.cycle_host_rounds Reduce.Cycles.cycle_degree_schedule from
  BinaryJoltQed.Piop.Reduce.Cycles.Proofs.PathError
open private nodeError_one from BinaryJoltQed.Piop.Ledger.Proofs.Statements
open Verifier.Stages.Reduce.Cycles (degree)

section Closing

variable {a : Admitted} {view : TableView a B} {sh : BatchShape a}

/-- The integer and crossing tensors share a single coefficient draw with the native
claims. The number of columns and the number of tensors do not affect the node errors. -/
private theorem reduction_prices (view : TableView a B) (sh : BatchShape a)
    {q : OracleProtocolSpec} (u : Choreo.UniformChallenges q)
    (w : Choreo.UniformChallenges (FreeM.append (reduceCyclesProtocolSpec view sh) fun _ => q))
    (ns : List Ledger.Epoch1.Node) :
    atNode w (RowBlocks.nativeRow :: RowBlocks.batchRow ::
        (PublicRows.roundNodes .reduction a.logT (degree a) ++ ns)) =
      errors (reduceCyclesRoundError view sh) (atNode u ns) := by
  let shape := nativeShape view sh
  let ss := familyShapes view sh
  let n := shape.claimCount + ss.length
  let rows := ReductionRows.rest n a.logT (degree a)
  let host := hostProtocolSpec shape ss
  let tail := FreeM.append host fun _ => OracleProtocolSpec.done
  have pos : 0 < n := by
    change 0 < 4 + checkedCount view sh + ss.length
    omega
  have draws := ReductionRows.host_draws shape ss n a.logT (degree a) rfl pos
    (Reduce.Cycles.cycle_host_rounds view sh)
  have full : BinaryDraws tail rows := by
    have h := draws.append BinaryDraws.done
    rw [List.append_nil] at h
    exact h
  let sampler := (inferInstance : Choreo.HasUniformChallenges tail).uniform
  let next : Choreo.UniformChallenges (FreeM.append tail fun _ => q) := sampler.append fun _ => u
  have start := (CompressedRows.receiver (not_subsingleton (MemberCoefficients sh)) next w
    RowBlocks.nativeRow (rows.map Prod.snd ++ ns)).2
  have one : RowBlocks.nativeRow.price.error = (Fintype.card F128 : ℝ≥0∞)⁻¹ := nodeError_one
  rw [one] at start
  have nodes : rows.map Prod.snd =
      RowBlocks.batchRow :: PublicRows.roundNodes .reduction a.logT (degree a) := by
    simp [rows, ReductionRows.rest, RowBlocks.batchRow, PublicRows.roundRows, List.map_map]
  have cut : RowBlocks.batchRow :: (PublicRows.roundNodes .reduction a.logT (degree a) ++ ns) =
      rows.map Prod.snd ++ ns := by rw [nodes, List.cons_append]
  rw [cut]
  have paid := draws.price_done
  rw [ReductionRows.host_price shape ss n _ _ (Reduce.Cycles.cycle_host_rounds view sh)
    (Reduce.Cycles.cycle_degree_schedule view sh)] at paid
  have split := PathBudget.atNode_prepend_binary u next full ns
  unfold rows at split
  rw [paid] at split
  have joined := congrArg (fun e => errors (p := coefficientProtocolSpec sh)
    (q := FreeM.append tail fun _ => q) (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) e) split
  refine start.trans (joined.trans ?_)
  exact CompressedRows.regroup (X := MemberCoefficients sh) (p := tail)
    (Fintype.card F128 : ℝ≥0∞)⁻¹
    (errors (q := OracleProtocolSpec.done) (hostRbrError shape ss) (fun _ => 0)) (atNode u ns)

/-- Returning after the last check adds no challenge, whether the check consumed the
auxiliary oracle or returned the original table. -/
private theorem discard_at {C : OracleBundle} {q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges q] (batch : Script B C Unit q) (d : B.Data) (state : Prop)
    (rows : List PublicRows.Row) (draws : BinaryDraws q rows)
    (first : Checked batch d state (fun _ _ => True) (BinaryDraws.price rows)) :
    let final := Batches.step batch (PhaseMap.hosted .openColumns 2) (fun _ => .finish)
    let wire := FreeM.append q fun _ => OracleProtocolSpec.done
    let runs : final.Follows wire := ⟨OracleProtocolSpec.done, rfl, fun _ => rfl⟩
    Checked (final.run wire runs) d state (fun _ _ => True)
      (atNode (Choreo.HasUniformChallenges.uniform (p := wire)) (rows.map Prod.snd)) := by
  intro final wire runs
  refine checked_split_at_batch (b := OracleProtocolSpec.done) batch (PhaseMap.hosted .openColumns 2)
    (fun _ => .finish) (fun _ => rfl) runs d (rows.map Prod.snd) [] ?_ first ?_
  · intro w
    simpa only [List.append_nil] using PathBudget.atNode_prepend_binary
      (Choreo.HasUniformChallenges.uniform (p := OracleProtocolSpec.done)) w draws []
  · exact fun _ _ => ⟨.done fun hn _ => hn trivial⟩

/-- The same list of column nodes prices either final opening. The certificate also
keeps the opening facts, including the pending auxiliary partials. -/
private theorem closing (sh : BatchShape a) (opening : LastOpening view)
    (agree : match opening with
      | .original access => access.Agrees
      | .both access _ _ => access.Agrees) :
    ∃ (q : OracleProtocolSpec) (u : Choreo.HasUniformChallenges q)
      (runs : ∀ out, (LastOpening.run sh out opening).Follows q),
      ∀ out d, @Checked B .empty Unit q u
        ((LastOpening.run sh out opening).run q (runs out)) d
        ((out, d) ∈ outputLanguage view sh ∧ opening.Holds d) (fun _ _ => True)
        (atNode u.uniform ((OpeningRows.window view (familyDeferred view sh)).map Prod.snd)) := by
  let deferred := familyDeferred view sh
  let rows := OpeningRows.window view deferred
  have draws := OpeningRows.window_draws view deferred
  cases opening with
  | original access =>
    refine ⟨FreeM.append (openingProtocolSpec view deferred) fun _ => OracleProtocolSpec.done,
      inferInstance, fun _ => ⟨OracleProtocolSpec.done, rfl, fun _ => rfl⟩, ?_⟩
    intro out d
    apply discard_at (configuredOpening view sh access out) d _ rows draws
    unfold rows
    rw [OpeningRows.window_price]
    have sound := configured_opening_round_by_round_sound view sh access agree
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    exact Checked.of_sound (s := configuredOpening view sh access) (a := out) (d := d)
      (post := fun _ _ => True) sound (fun h => ⟨h, agree⟩) (fun _ _ => Set.mem_univ _)
  | both access claim aux =>
    refine ⟨FreeM.append (withAuxiliaryProtocolSpec view deferred) fun _ => OracleProtocolSpec.done,
      inferInstance, fun _ => ⟨OracleProtocolSpec.done, rfl, fun _ => rfl⟩, ?_⟩
    intro out d
    have full := draws.append BinaryDraws.done
    rw [List.append_nil] at full
    apply discard_at (openingWithAuxiliary view sh access id aux (claim, out)) d _ rows full
    have price := draws.price_done
    rw [OpeningRows.window_price] at price
    unfold rows
    rw [price]
    have sound := opening_with_auxiliary_round_by_round_sound view sh access id aux agree
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    exact Checked.of_sound (s := openingWithAuxiliary view sh access id aux)
      (a := (claim, out)) (d := d) (post := fun _ _ => True)
      sound (fun h => ⟨h.1, agree, h.2⟩) (fun _ _ => Set.mem_univ _)

/-- The joint reduction authenticates all native claims, both added columns and every
family tensor on the supplied commitment. The opening budget starts after the cycle rounds. -/
private theorem reduction_checked (i : ConfiguredInput view sh) (d : B.Data)
    (opening : LastOpening view)
    (agree : match opening with
      | .original access => access.Agrees
      | .both access _ _ => access.Agrees)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (runs : (Batches.applyBatch (reduceCycles view sh) i (PhaseMap.hosted .reduceCycles 2)
      (fun out => LastOpening.run sh out opening)).Follows wire) :
    let ns := (OpeningRows.window view (familyDeferred view sh)).map Prod.snd
    let nodes := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction a.logT (degree a) ++ ns)
    let batches := Batches.applyBatch (reduceCycles view sh) i (PhaseMap.hosted .reduceCycles 2)
      (fun out => LastOpening.run sh out opening)
    Checked (batches.run wire runs) d (InputClaimsHold view sh i d ∧ opening.Holds d)
      (fun _ _ => True) (atNode u.uniform nodes) := by
  intro ns nodes batches
  obtain ⟨q, uq, follow, last⟩ := closing sh opening agree
  let _ : Choreo.HasUniformChallenges q := uq
  have sound := reduceCycles_round_by_round_sound view sh
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  have first := CrossingRegistration.carry_checked
    (Checked.of_sound (s := reduceCycles view sh) (a := i) (d := d)
      (state := InputClaimsHold view sh i d)
      (post := fun out data => (out, data) ∈ outputLanguage view sh)
      sound (fun h => h) (fun _ h => h)) (opening.Holds d)
  refine checked_split_at_batch (reduceCycles view sh i) (PhaseMap.hosted .reduceCycles 2)
    (fun out => LastOpening.run sh out opening) follow runs d nodes ns
    (fun w => reduction_prices view sh uq.uniform w ns) first (fun tr _ => ?_)
  have kept := Configured.reduceCycles_keeps_data i d tr
  exact (last _ _).weaken (fun h => ⟨h.1, kept ▸ h.2⟩) (fun _ _ ok => ok)

end Closing

open Reduce.Ports.Epoch1 (crossingShapes placedRows)
open private Configured.digit_bc from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Digits
open private Memory.Bytecode.folds_at from BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured
open private RecordValueChecked.unpack from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RecordValueChecked

/-- Every cell of the committed table is the field embedding of a bit. -/
theorem committed_cells_binary (v : BridgeView B) (d : B.Data) :
    ∀ i j, (committedTable v).cells d i j = 0 ∨ (committedTable v).cells d i j = 1 := by
  intro i j
  simp only [committedTable]
  split <;> simp

open private Configured.bridge_columns_sound from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Bytecode

/-- The advice tensor claims and the final column opening both hold on the data.
The final reduction keeps these advice and opening claims. Later composition derives the
one-hot pointers and the parity coverage from them. -/
def AdviceOpening (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data) : Prop :=
  Reduce.Ports.PortClaimsHold (committedTable v) d
      (front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable v))) ∧
    access.opening.Holds d

section Returned

variable (m : MJoin v) (s : IntegerSource m p)
    (y : CycleResult m.toJoinHost s.checked.links p)
    (claims : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
      (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records))

open Memory in
/-- Recover the configured address from the five folds and the bytecode subset of
the canonical mirror checks on the same sheets as the M record. -/
private theorem address_checked (address : Bytecode.ConfiguredOutput v.admitted v.bytecode
    (bytecodeOccupancy p.frame)) (d : B.Data)
    (points : address.points = (s.checked.bytecode y claims).base.points)
    (evidence : PacketClaims.Canonical (committedTable v)
      (s.checked.nativeInput y claims address) d) :
    (address, s.checked.trace d) ∈ Bytecode.configuredOutputLanguage v.admitted v.bytecode
      (bytecodeOccupancy p.frame) := by
  have rows : (fun j => sheetZero ((committedTable v).traceRow d j)) =
      fieldTable (s.checked.trace d) :=
    RecordValueChecked.same_trace s.checked y d (committed_cells_binary v d)
  have folds : foldOf (s.checked.nativeInput y claims address) =
      Bytecode.configuredFoldsAt v.admitted v.bytecode (bytecodeOccupancy p.frame)
        address.points address.coefficients address.aBc := by
    rw [Memory.Bytecode.folds_at]
    funext group
    cases group <;> simp only [foldOf, CycleSource.nativeInput, bytecodeFolds,
      Vector.getElem_ofFn] <;> rfl
  obtain ⟨canonical, mirrors⟩ := evidence
  rw [rows] at canonical mirrors
  constructor
  · let pts := (s.checked.bytecode y claims).base.points
    have addr : address.addressClaim =
        Protocol.EvalContext.mleAt (pointOf (Vector.ofFn address.aBc))
          (Protocol.Tables.bytecodeAddressClaim v.admitted.widths (fieldTable (s.checked.trace d))
            (foldOf (s.checked.nativeInput y claims address))
            (Protocol.Tables.bytecodeCycleWeight (pointOf (Vector.ofFn pts.r₃))
              (pointOf (Vector.ofFn pts.r₄)) (pointOf (Vector.ofFn pts.r₅)))) := canonical.1
    simp only [RecordValueChecked.unpack, folds] at addr
    change address.addressClaim = Bytecode.configuredAddressClaimAt v.admitted v.bytecode
      (bytecodeOccupancy p.frame) address.points address.coefficients address.aBc (s.checked.trace d)
    rw [Bytecode.configured_address_claim_eq_opening, points]
    rw [points] at addr
    exact addr
  · intro chunk covered
    have residual := mirrors chunk covered.2
    rw [Configured.digit_bc _ chunk covered.1] at residual
    simp only [CycleSource.nativeInput, RecordValueChecked.unpack] at residual
    unfold Bytecode.mirrorResidualAt
    rw [points]
    exact residual

/-- On the reserved wire at least the padding read is present. The family opening is
thus deferred exactly when the committed table grows. Project the integer claims and
the port packet separately, retaining the canonical claims for the earlier batches. -/
theorem final_reduction_checked {c : PointerCertificateView v}
    (prepared : RecordPreparation v c (Integer.Bridge.readPlan v).length)
    (front : IntegerLayout p) (access : FrontAccess front)
    (out : s.checked.BytecodeResult [integerRecord m y.after prepared]) (d : B.Data)
    (points : out.address.points = (s.checked.bytecode y claims).base.points)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire] :
    let view := committedTable v
    let record := s.checked.nativeInput y claims out.address
    let packet := s.checked.packet y claims out.ports.draws out.ports.point out.ports.fields
    let rows := placedRows p.frame (p.bit d)
    let pointer := integerTensors m y.after prepared
      (shapes := crossingShapes (.ofPlaced p.frame)) out.hosted
    let advice := front.front.endpoints.advice.map (front.physical.adviceClaim view)
    let extra : IntegerClaims view := ⟨integerColumn m y.after prepared, pointer ++ advice⟩
    let added := s.checked.addedColumns y (fun _ => extra.bridge)
    let tail := s.checked.finish y claims out.address (fun _ => extra) out.ports.draws
      out.ports.point out.ports.fields access.opening
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let nodes := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    ∀ runs : tail.Follows wire, Checked (tail.run wire runs) d
      (((out.address, s.checked.trace d) ∈ Memory.Bytecode.configuredOutputLanguage
          v.admitted v.bytecode (bytecodeOccupancy p.frame) ∧
        out.hosted.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
          (integerRecord m y.after prepared).member.outputs d
            (tailPoint v.logRecords out.hosted.1) ∧
        PacketClaims.Blocks packet rows) ∧
        PacketClaims.Canonical view record d ∧
        PacketClaims.Added view added d (m.toJoinHost.cyclePoint y.after.output) ∧
        PacketClaims.Delta packet rows ∧
        (∀ claim ∈ extra.bridge, termsSum (view.traceRow d)
          (addedClaimTerms record ![claim] ![1]) = claim.value) ∧
        AdviceOpening front access d)
      (fun _ _ => True) (atNode u.uniform nodes) := by
  intro view record packet rows pointer advice extra added tail ns nodes runs
  let first := if _ : p.frame.placement.integer.isSome then extra.tensors else []
  let families := first ++ packet.tensors p
  let sh := reductionShape v.admitted added.length families.length
  let input := PacketClaims.reductionInput view record added families
  have on := integer_present m s
  have initial : first = pointer ++ advice := by simp only [first, dite_eq_left on, extra]
  have pos : families.length ≠ 0 := by
    simp only [families, initial, List.length_append, pointer, integerTensors, List.length_ofFn]
    change c.mirrorCount + 1 + advice.length + (packet.tensors p).length ≠ 0
    omega
  have deferred : familyDeferred view sh = view.grows := by
    simp [familyDeferred, sh, reductionShape, pos]
  have cert := reduction_checked (wire := wire) input d access.opening (by
    by_cases h : front.front.stage.levels.nonterminalCount = 0
    · rw [FrontAccess.opening, dite_eq_left h]
      exact access.agrees
    · rw [FrontAccess.opening, dite_eq_right h]
      exact access.agrees) runs
  change Checked (tail.run wire runs) d (InputClaimsHold view sh input d ∧ access.opening.Holds d)
    (fun _ _ => True)
    (atNode u.uniform (RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++
        (OpeningRows.window view (familyDeferred view sh)).map Prod.snd))) at cert
  rw [deferred] at cert
  refine cert.weaken ?_ (fun _ _ h => h)
  rintro ⟨holds, opened⟩
  obtain ⟨canon, columns, tensors⟩ :=
    PacketClaims.list_projects view record added families d rfl holds
  have port := (PacketClaims.packet_projects p packet d first (committed_cells_binary v d) tensors).2
  have read := prepared_tensors m y.after prepared (shapes := crossingShapes (.ofPlaced p.frame))
    out.hosted d (fun t h => tensors t (List.mem_append_left _ (by
      rw [initial]
      exact List.mem_append_left _ h)))
  have point : pointOf record.r₃ = m.toJoinHost.cyclePoint y.after.output := by
    funext j
    change (Vector.ofFn (m.toJoinHost.cyclePoint y.after.output))[j] = _
    simp
  refine ⟨⟨address_checked m s y claims out.address d points canon, read, port.1⟩,
    canon, (congrArg (PacketClaims.Added view added d) point).mp columns, port.2, ?_,
    ⟨fun t h => tensors t (List.mem_append_left _ (by
      rw [initial]
      exact List.mem_append_right _ h)), opened⟩⟩
  intro claim member
  apply Configured.bridge_columns_sound v record d claim
  apply columns
  simp only [added, CycleSource.addedColumns, dite_eq_left on]
  exact List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr member))

end Returned

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
