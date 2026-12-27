import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.EpochReadChecked
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Mirror
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.BadCycle

/-!
# Address digits on the reserved cycle path

Only the bytecode and RAM chunks are used in the scan. For either kind of
chunk a failed mirror has a witness in the cycle variables alone. The
bytecode batch and the read rounds supply its restricted digit identity.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberDigits

open Interactive Interaction PFunctor FreeM Verifier Verifier.Transcript Router.Cycles
open Protocol EvalContext Reduce.Cycles Memory MvPolynomial Integer.Bridge
open Router.Slots (Checked posChunk posChunk_width posSlot posMirrorResidual)
open Ledger Ledger.Epoch1
open Memory.Bytecode.HostComposition (errors)
open private Configured.witness_digit Configured.ram_digit Configured.pos_digit from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Mirror
open private sliceVanishes_nil sliceVanishes_full degreeOf_fixedMirror eval_fixedMirror from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Mirrors
open private RecordValueChecked.unpack from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RecordValueChecked
open private CycleSlice.run_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleSlice
open private BadCycle.carry from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle


section DigitTest

variable {a : Admitted}

/-- A zero digit polynomial forbids two nonzero stored positions on the same row. -/
private theorem hot_of_zero (bits : BitTable a)
    (c : Fin (Layout.constraintChunks a.widths).length) (j : Fin (2 ^ a.logT))
    (zero : OneHotMirror.batchedResidual (mirrorFamily a.widths (fieldTable bits) c) = 0) :
    Tables.OneHot (bits j) (Layout.constraintChunks a.widths)[c.val].1
      (Layout.constraintChunks a.widths)[c.val].2 := by
  obtain ⟨v, hv⟩ := (OneHotMirror.batchedResidual_eq_zero_iff _).mp zero
    (finFunctionFinEquiv.symm j)
  have entry (w : Fin (2 ^ (Layout.constraintChunks a.widths)[c.val].2)) :
      Tables.mirrorChunk a.widths (fieldTable bits) c w j =
        if w = finFunctionFinEquiv v then 1 else 0 := by
    simpa [mirrorFamily, OneHotMirror.indicator, Equiv.symm_apply_eq] using
      congrFun hv (finFunctionFinEquiv.symm w)
  have key : ∀ k, 1 ≤ k → (h : k < 2 ^ (Layout.constraintChunks a.widths)[c.val].2) →
      Layout.readColumn (bits j) ((Layout.constraintChunks a.widths)[c.val].1 + k - 1) =
        true → (⟨k, h⟩ : Fin _) = finFunctionFinEquiv v := by
    intro k hk h hr
    have e := entry ⟨k, h⟩
    have col := Tables.column_ofBool (R := F128) bits j
      ((Layout.constraintChunks a.widths)[c.val].1 + k - 1)
    unfold Tables.mirrorChunk Tables.restoredEntry at e
    by_contra ne
    simp only [show k ≠ 0 by omega, ne, ↓reduceIte] at e
    have one : Tables.column (fieldTable bits) j
        ((Layout.constraintChunks a.widths)[c.val].1 + k - 1) = 1 := by
      rw [hr] at col
      exact col
    exact one_ne_zero (one.symm.trans e)
  intro k l hk hk' hl hl' first second
  exact congrArg Fin.val ((key k hk hk' first).trans (key l hl hl' second).symm)

/-- The witness does not depend on the link vector. Its degree there is zero. -/
private theorem failed (phase : Option LinkPhase) (bits : BitTable a)
    (bad : ¬ ∀ j, ∀ k ∈ Layout.bytecodeChunks a.widths ++ Layout.ramChunks a.widths,
      Tables.OneHot (bits j) k.1 k.2) :
    ∃ q : ConfiguredResidual phase a.logT, q ≠ 0 ∧ (∀ i, q.degreeOf (.inr i) ≤ 2) ∧
      (∀ j, q.degreeOf (.inl j) = 0) ∧
      ∀ x r z, Configured.RouterMirrors bits x r → eval (Sum.elim z r) q = 0 := by
  obtain ⟨j, h⟩ := not_forall.mp bad
  obtain ⟨k, h⟩ := not_forall.mp h
  obtain ⟨mem, notHot⟩ := not_imp.mp h
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp mem
  have limit : n < a.widths.bytecode.length + a.widths.ram.length := by
    simpa [Layout.bytecodeChunks, Layout.ramChunks] using hn
  let c : Fin (Layout.constraintChunks a.widths).length := ⟨n, by
    rw [Layout.constraintChunks, List.length_append]
    exact hn.trans_le (Nat.le_add_right _ _)⟩
  have fail : OneHotMirror.batchedResidual (mirrorFamily a.widths (fieldTable bits) c) ≠ 0 := by
    intro hz
    have digit := hot_of_zero bits c j hz
    simp only [c, Layout.constraintChunks, List.getElem_append_left hn] at digit
    exact notHot digit
  have hw : digitWidth a.widths c ≠ 1 :=
    fun h => fail (Router.Cycles.oneBitMirrorResidual_vanishes a bits c h)
  obtain ⟨p, hp, hd, vanish⟩ := Configured.witness_digit _ fail
  refine ⟨rename Sum.inr p, fun hz => hp (rename_eq_zero_of_injective Sum.inr_injective hz),
    fun i => Router.Slots.degree_rename_le Sum.inr_injective p hd _, ?_, ?_⟩
  · intro j
    by_contra h
    obtain ⟨_, _, he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
    cases he
  · intro x r z ok
    rw [eval_rename, Sum.elim_comp_inr]
    apply vanish
    have cond := ok.1 c limit hw
    rw [ite_self, sliceVanishes_nil _ _ (degreeOf_fixedMirror _ _)] at cond
    exact cond

variable {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (src : CycleSource host p)

/-- The reported RAM address and cycle point coincide with the native
packet's two points. Bytecode has already tested its own digits. -/
private theorem final_mirrors (y : CycleResult host src.links p) (d : o.bundle.Data)
    (cl : MemoryClaims (geometry := portGeometry p.frame) src.native v
      ((Crossings.fromRouter y.after).sources src.records))
    (addr : Bytecode.ConfiguredOutput a src.native (bytecodeOccupancy p.frame))
    (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (before : CheckedPorts.BeforeCoefficients src y cl d)
    (canonical : PacketClaims.Canonical v (src.nativeInput y cl addr) d) :
    let rd := Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan cl.read
    Configured.MirrorCarry (src.trace d) (src.slotPoint y) (host.cyclePoint y.after.output)
      (List.ofFn (Fin.append rd.aRam rd.r₄)) := by
  intro rd
  have rows : (fun j => sheetZero (v.traceRow d j)) = fieldTable (src.trace d) :=
    RecordValueChecked.same_trace src y d binary
  have mirrors := canonical.2
  rw [rows] at mirrors
  constructor
  · intro c hi hw
    split
    next lo =>
      rw [sliceVanishes_nil _ _ (degreeOf_fixedMirror _ _)]
      have hz := before.1.2.2 c ⟨lo, hw⟩
      rw [Bytecode.mirrorResidualAtCycle, aeval_eq_bind₁] at hz
      exact hz
    next lo =>
      have ram := Configured.ram_digit (src.nativeInput y cl addr) c (le_of_not_gt lo) hi
      rw [List.ofFn_fin_append, sliceVanishes_full _ _ _ (digitPoint (src.nativeInput y cl addr) c)
        (fun j => by rw [List.length_append, List.length_ofFn]
                     exact (ram j).1.trans_le (Nat.le_add_right _ _))
        (fun j => by
          rw [(ram j).2, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_ofFn]; exact (ram j).1)]
          simp only [CycleSource.nativeInput]
          erw [RecordValueChecked.unpack rd.aRam]
          have lt : (a.widths.ram.take (c.val - a.widths.bytecode.length)).sum +
              j.val < (readConfig src.native).logKRam := (ram j).1
          simp [coord, lt, (ram j).1]
          rfl),
        eval_fixedMirror]
      have hz := mirrors c hw
      simp only [CycleSource.nativeInput, RecordValueChecked.unpack] at hz
      exact hz
  · intro digit
    have hz := mirrors (posChunk a.widths digit) (by
      unfold digitWidth
      rw [posChunk_width]
      decide)
    rw [Configured.pos_digit] at hz
    simp only [CycleSource.nativeInput, RecordValueChecked.unpack] at hz
    rw [posMirrorResidual, eval_rename]
    have point : Sum.elim (src.slotPoint y) (host.cyclePoint y.after.output) ∘
        Sum.elim Sum.inr (fun h => Sum.inl (posSlot digit
          (Fin.cast (posChunk_width a.widths digit) h))) =
        Sum.elim (host.cyclePoint y.after.output) (fun h => (src.slotPoint y) (posSlot digit
          (Fin.cast (posChunk_width a.widths digit) h))) := by
      funext i
      cases i <;> rfl
    rw [point]
    exact hz

/-- A failing address chunk is tested at the cycle coordinates, before
the address or crossing weights can influence the choice of residual. If some bytecode or RAM
chunk is not one-hot, the initial assertion is false. The output test is the router mirror
check at the slot and cycle points. The run passes it only after a bad challenge. Given the
transcript before it, each challenge is bad with probability at most its round error at its
node. -/
theorem bad_run (shape : ReplayShape)
    (stmt : host.Statement) (d : o.bundle.Data)
    (bad : ¬ ∀ j, ∀ k ∈ Layout.bytecodeChunks a.widths ++ Layout.ramChunks a.widths,
      Tables.OneHot (src.trace d j) k.1 k.2) :
    Checked (src.run stmt) d False
      (fun y e => Configured.RouterMirrors (src.trace e) (src.slotPoint y)
        (host.cyclePoint y.after.output))
      (CrossingRegistration.cycleWeightError src (nodeError (phaseLoss shape.linkGroups))) := by
  let s := src
  let h := host
  obtain ⟨q, ne, deg, zero, vanish⟩ := failed host.phase (src.trace d) bad
  have budget : (∑ j, q.degreeOf (.inl j)) ≤ phaseLoss shape.linkGroups := by
    simp [zero]
  have batch := CycleSlice.run_checked src q deg _ budget stmt d
  have zeroTest := Router.Slots.Checked.weaken batch (result := fun result _ =>
      let out := (keyBatch host src.links).joinOutput result
      eval (Sum.elim out.linked.links.draws out.point) q = 0) ne (fun _ _ ok => ok)
  unfold CycleSource.run
  refine Router.Slots.Checked.bind_evaluated
    (q := FreeM.append h.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (CrossingWeight.after_error h) (fun _ => 0))
    zeroTest ?_
  intro tr _
  let result := ((h.runWith s.checkedBatch stmt).eval d tr).2
  let out := (keyBatch h s.links).toBatch.result result.1
  have kept : result.2 = d := (s.runWith_shape stmt d tr).1
  let pending := eval (Sum.elim out.linked.links.draws out.point) q = 0
  refine Router.Slots.Checked.bind_evaluated (q := OracleProtocolSpec.done)
    (cost := fun _ => 0)
    (BadCycle.carry (h.afterBatch out) result.2 pending (CrossingWeight.after_error h)) ?_
  intro u passed
  let post := ((h.afterBatch out).eval result.2 u).2
  have datum : post.2 = d := (CrossingWeight.after_facts out result.2 u passed).2.1.trans kept
  have witness (y : CycleResult h s.links p)
      (mirrors : Configured.RouterMirrors (s.trace post.2) (s.slotPoint y)
        (h.cyclePoint y.after.output)) (same : y.result = result.1) : pending := by
    rw [datum, y.same, (s.output_points _).2.1, same] at mirrors
    exact vanish _ _ _ mirrors
  exact ⟨.done fun failed accepted => failed (witness _ accepted.2 rfl)⟩

open PathBudget (atNode)

/-- The read rounds restrict the RAM digits of the cycle mirror test. The
value return keeps the address on which those tests must be supplied. -/
private theorem memory_mirrors (y : CycleResult host src.links p) (d : o.bundle.Data)
    {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire]
    (next : MemoryClaims (geometry := portGeometry p.frame) src.native
      v ((Crossings.fromRouter y.after).sources src.records) → Batches o.bundle)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (src.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec a.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan a.logKRam a.logT)
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (let r := Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan cl.read
       Configured.MirrorCarry (src.trace d) (src.slotPoint y) (host.cyclePoint y.after.output)
         (List.ofFn (Fin.append r.aRam r.r₄)))
      (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((src.withMemory y (fun cl _ => next cl)).run wire h) d
      (Configured.RouterMirrors (src.trace d) (src.slotPoint y) (host.cyclePoint y.after.output))
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  let g := portGeometry p.frame
  let plan := (Epoch1.readPlan g).toPortPlan
  let sources := (Crossings.fromRouter y.after).sources src.records
  let reads := y.reads src.native
  let target := slotTarget g y.fields
  let hooks := readHooks (geometry := g) src.native sources
  let read := Memory.Read.Epoch1.readProtocol (readConfig src.native) o.bundle src.trace
    (Epoch1.readPlan g) hooks (reads.toInput, target)
  let view := valueView (geometry := g) src.native v sources reads
  let value := fun r : Memory.Read.ConfiguredOutput (readConfig src.native) plan =>
    Memory.Value.recordProtocol _ view (Memory.Read.ConfiguredOutput.native plan r)
  let claim := fun (r : Memory.Read.ConfiguredOutput (readConfig src.native) plan)
      (z : Memory.Read.ReadOutput (readConfig src.native) ×
        Memory.Value.ValueClaims (valueTables (geometry := g) src.native v sources)) =>
    (⟨reads, target, slotTarget_present g y.fields, r, z.2⟩ :
      MemoryClaims (geometry := g) src.native v sources)
  let rest := fun r => Batches.step (value r) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim r z))
  let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec a.logT
    (Memory.Read.writerCount plan)) fun _ => q
  have follows : ∀ r, (rest r).Follows mid := fun r =>
    ⟨q, rfl, fun z => runs (claim r z)⟩
  let um : Choreo.HasUniformChallenges mid := inferInstance
  let c := readConfig src.native
  let rp := Epoch1.readPlan g
  let P := Configured.MirrorCarry (src.trace d) (src.slotPoint y) (host.cyclePoint y.after.output)
  have first := EpochReadChecked.checked_restriction c o.bundle src.trace rp hooks
    reads.toInput target d (Configured.mirror_carry (src.trace d) (src.slotPoint y)
      (host.cyclePoint y.after.output))
  refine checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3)
    rest follows h d _ (vs.map Prod.snd ++ ns)
    (fun w => by
      have cost := (rdraws.prepend um.uniform w (vs.map Prod.snd ++ ns)).2
      rw [readPrice] at cost
      exact cost) first ?_
  intro tr rd _
  have kept : rd.2.2 = d := BadCycle.read_data c o.bundle src.trace rp hooks
    (reads.toInput, target) d tr
  let r := Read.ConfiguredOutput.native plan rd.2.1
  let test := P (List.ofFn (Fin.append r.aRam r.r₄))
  refine checked_split_at_batch (b := q) (value rd.2.1) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim rd.2.1 z)) (fun z => runs (claim rd.2.1 z))
    (follows rd.2.1) rd.2.2 _ ns (fun w => PathBudget.atNode_prepend_binary uq.uniform w vdraws ns)
    (BadCycle.carry (value rd.2.1) rd.2.2 test (BinaryDraws.price vs)) ?_
  intro t vals _
  have same : vals.2.2 = d := by
    dsimp only [vals, value, r]
    exact (RecordValueChecked.kept _ view _ rd.2.2 t).2.trans kept
  rw [same]
  exact later _

end DigitTest

open Hosted CrossingRegistration
open Reduce.Ports.Epoch1 (Geometry crossingShapes portProtocolSpec)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)
open private IntegerHost.finishMoves IntegerHost.integer_finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerSchedule

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (m : MJoin v) (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)

/-- The record preparation and the two memory batches pass along the
address mirrors extracted at the bytecode root. -/
theorem digit_suffix (c : PointerCertificateView v)
    (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    (rs vs : List PublicRows.Row)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (readPrice : BinaryDraws.price (s := Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (runs : (withInteger m s c front access y).Follows wire) :
    let g := Geometry.ofPlaced p.frame
    let view := committedTable v
    let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
    let rows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape v.admitted) (recordShape v c :: crossingShapes g))
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    Checked ((withInteger m s c front access y).run wire runs) d
      (Configured.RouterMirrors (s.checked.trace d) (s.checked.slotPoint y)
        (m.toJoinHost.cyclePoint y.after.output)) (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        (rs.map Prod.snd ++ (vs.map Prod.snd ++ (rows.map Prod.snd ++ last))))) := by
  intro g view width rows ns last
  let reads := Integer.Bridge.readPlan v
  let x := m.toJoinHost.cyclePoint y.after.output
  let input := m.mInput y.after.output y.after.outcome
  let plan := (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
  let finish := IntegerHost.finishMoves (tableWindows v.bytecode view (portGeometry p.frame))
    p.frame (registeredWindows v reads front.front.endpoints) access.opening.hasAuxiliary
  let joint := (Moves.batch (OracleProtocolSpec.challenge s.checked.AddressCoefficients
    (FreeM.append (portProtocolSpec g (addressShape v.admitted) [recordShape v c])
      fun _ => OracleProtocolSpec.done))).followedBy finish
  let mem := (Moves.batch (Memory.Read.configuredProtocolSpec plan v.admitted.logKRam
    v.admitted.logT)).followedBy ((Moves.batch (Memory.Value.valueEvaluationProtocolSpec
      v.admitted.logT (Memory.Read.writerCount plan))).followedBy joint)
  let _ : Choreo.HasUniformChallenges joint.spec := ⟨joint.uniform⟩
  let _ : Choreo.HasUniformChallenges mem.spec := ⟨mem.uniform⟩
  let next := fun (prep : RecordPreparation v c reads.length)
      (cl : MemoryClaims (geometry := portGeometry p.frame) v.bytecode view
        ((Crossings.fromRouter y.after).sources s.checked.records)) =>
    s.checked.withBytecode y cl [integerRecord m y.after prep] fun out =>
      let pointer := integerTensors m y.after prep (shapes := crossingShapes g) out.hosted
      let advice := front.front.endpoints.advice.map (front.physical.adviceClaim view)
      s.checked.finish y cl out.address (fun _ => ⟨integerColumn m y.after prep, pointer ++ advice⟩)
        out.ports.draws out.ports.point out.ports.fields access.opening
  have follows : ∀ prep cl, (next prep cl).Follows joint.spec := fun prep cl =>
    ⟨finish.spec, rfl, IntegerHost.integer_finish m s c front access y prep cl⟩
  let rest := fun z : RecordPreparationInput v.sourceCount reads.length ×
      RecordPreparation v c reads.length =>
    s.checked.withMemory y (fun cl _ => next z.2 cl)
  have runsMem : ∀ z, (rest z).Follows mem.spec := by
    intro z
    exact Batches.follows_step rfl fun _ => Batches.follows_step rfl fun _ => follows z.2 _
  let later := rs.map Prod.snd ++ (vs.map Prod.snd ++ (rows.map Prod.snd ++ last))
  refine checked_split_at_batch (b := mem.spec) (prepareSharedRecords v c x reads.length input)
    (recordPhaseId v c reads.length) rest runsMem runs d _ later
    (fun w => preparation_price_split c reads.length mem.uniform w later)
    (BadCycle.carry (prepareSharedRecords v c x reads.length input) d
      (Configured.RouterMirrors (s.checked.trace d) (s.checked.slotPoint y)
        (m.toJoinHost.cyclePoint y.after.output)) (sharedRecordRbrError v c reads.length)) ?_
  rintro ⟨contribution, draws, ⟨⟩⟩ result _
  let prep := result.2.1.2
  refine memory_mirrors s.checked y d (q := joint.spec) (next prep) (follows prep)
    (runsMem result.2.1) rs vs (rows.map Prod.snd ++ last) rdraws vdraws readPrice ?_
  intro cl
  refine Checked.weaken (bytecode_preparation_checked m s y cl prep front access d (wire := joint.spec)
    (follows prep cl)) ?_ (fun _ _ ok => ok)
  rintro ⟨⟨_, _, before, _, out, _, canonical, _⟩, _⟩
  exact final_mirrors s.checked y d cl out.address (committed_cells_binary v d) before canonical

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberDigits
