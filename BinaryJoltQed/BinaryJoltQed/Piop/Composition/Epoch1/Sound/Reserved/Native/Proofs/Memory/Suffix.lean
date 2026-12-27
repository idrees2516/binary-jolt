import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.ReadStep
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly.Cycle
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.BaseRestriction

/-!
# Tests of the reserved suffix after the cycle batch

After the cycle batch, the reserved wire prepares the M records, reads RAM, checks the read
values, and runs bytecode and the final opening. The bytecode batch tests its input claims and
the canonical claims of its return. The memory batches between them turn these two facts into a
test of some statement. This module names that step and derives three instances of it.

## Main definitions

* `BatchesTest`: the read and value batches test a statement, given a bytecode tail that tests
  its input claims and the canonical claims.

## Main results

* `read_test`: on valid pointers and base words, the memory batches test any consequence of the
  read claims and the bytecode input claims.
* `late_test`: the memory batches test the late equations of the cycle return.
* `bases_test`: the memory batches test every base point of the placed rows.
* `suffix_tests`: if the memory batches test a statement, then so does the whole suffix.
* `suffix_at_reader`: the same at the rows of the reader's replay.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemorySuffix

open Interactive Interaction PFunctor FreeM Hosted Verifier Verifier.Transcript
open Integer.Bridge CrossingRegistration ReservedExtraction
open Router.Slots (Checked)
open Reduce.Ports (occupiedFamilies)
open Reduce.Ports.Epoch1 (Geometry placedRows crossingShapes portProtocolSpec)
open Verifier.Stages.Reduce.Cycles (degree)
open Commitment (reader)
open Ledger Ledger.Epoch1
open PathBudget (atNode)
open MemoryRead (Retained)
open private IntegerHost.finishMoves IntegerHost.integer_finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerSchedule
open private BadCycle.carry from BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle

local notation "replay" => CrossingRegistration.AdmittedShape.replay

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (m : MJoin v) (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)
    (d : B.Data)

/-- **The memory batches test a statement.** Let the bytecode tail test its input claims and
the canonical claims of some return. Then the read and value batches before it test `goal`.

The read and value rows, with their draws and prices, are arbitrary. The read price is that of
the configured read rounds, and the value price is that of the value rounds.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def BatchesTest (goal : Prop) : Prop :=
  ∀ {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire]
    (next : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
      (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records) → Batches B)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (s.checked.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node),
    MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs →
    BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        v.admitted.logKRam v.admitted.logT →
    BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs →
    BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan) →
    (∀ cl, Checked ((next cl).run q (runs cl)) d
      (CheckedPorts.BeforeCoefficients s.checked y cl d ∧ Retained s y d cl)
      (fun _ _ => True) (atNode uq.uniform ns)) →
    Checked ((s.checked.withMemory y (fun cl _ => next cl)).run wire h) d goal
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns)))

/-- **The memory batches test a consequence of the read claims.** This is `read_step` as a
`BatchesTest`. The read and bytecode claims imply `goal` through `recover`. That derivation
needs valid cycle pointers (`valid`), every base point (`good`) and read separation on an
occupied plan (`separated`). -/
theorem read_test (valid : BadCycle.Valid p d)
    (good : ∀ address, BasePoint p.frame (p.bit d) address)
    (separated : occupiedFamilies (portGeometry p.frame) ≠ [] → MemoryRead.Separated s y d)
    (goal : Prop)
    (recover : ∀ cl, CheckedPorts.BeforeCoefficients s.checked y cl d →
      MemoryRead.ReadTruth s y d → goal) :
    BatchesTest m s y d goal :=
  fun next runs h rs vs ns rdraws rprice vdraws vprice later =>
    MemoryRead.read_step s y d valid good separated goal recover next runs h rs vs ns rdraws
      rprice vdraws vprice later

/-- **The memory batches test the late equations.** The read and value batches carry the
statement. The bytecode input claims contain the late equations at every late vector. -/
theorem late_test : BatchesTest m s y d (BadCycle.LateFor s.checked y d) :=
  fun next runs h rs vs ns rdraws _ vdraws _ later =>
    memory_batches_carry m s y d _ next runs h rs vs ns rdraws vdraws
      (fun cl => (later cl).weaken (fun both => ⟨cl, both.1.2⟩) (fun _ _ ok => ok))

/-- **The memory batches test every base point.** The read rounds restrict the base test to
the read address. The value batch carries that restriction. The late equations of the bytecode
input claims give the base test at the read address.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem bases_test : BatchesTest m s y d (∀ address, BasePoint p.frame (p.bit d) address) := by
  intro q wire uq u next runs h rs vs ns rdraws rprice vdraws _ later
  let g := portGeometry p.frame
  let plan := (Epoch1.readPlan g).toPortPlan
  let sources := (Crossings.fromRouter y.after).sources s.checked.records
  let reads := y.reads v.bytecode
  let target := slotTarget g y.fields
  let hooks := readHooks (geometry := g) v.bytecode sources
  let read := Memory.Read.Epoch1.readProtocol (readConfig v.bytecode) B s.checked.trace
    (Epoch1.readPlan g) hooks (reads.toInput, target)
  let view := valueView (geometry := g) v.bytecode (committedTable v) sources reads
  let value := fun r : Memory.Read.ConfiguredOutput (readConfig v.bytecode) plan =>
    Memory.Value.recordProtocol _ view (Memory.Read.ConfiguredOutput.native plan r)
  let claim := fun (r : Memory.Read.ConfiguredOutput (readConfig v.bytecode) plan)
      (z : Memory.Read.ReadOutput (readConfig v.bytecode) ×
        Memory.Value.ValueClaims
          (valueTables (geometry := g) v.bytecode (committedTable v) sources)) =>
    (⟨reads, target, slotTarget_present g y.fields, r, z.2⟩ :
      MemoryClaims (geometry := g) v.bytecode (committedTable v) sources)
  let rest := fun r => Batches.step (value r) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim r z))
  let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
    (Memory.Read.writerCount plan)) fun _ => q
  have follows : ∀ r, (rest r).Follows mid := fun r => ⟨q, rfl, fun z => runs (claim r z)⟩
  let um : Choreo.HasUniformChallenges mid := inferInstance
  let bits := p.bit d
  let atRead := fun r : Memory.Read.ConfiguredOutput (readConfig v.bytecode) plan =>
    BaseRestriction p.frame bits (List.ofFn (Fin.append
      (Memory.Read.ConfiguredOutput.native plan r).aRam
      (Memory.Read.ConfiguredOutput.native plan r).r₄))
  have first : Checked read d (∀ address, BasePoint p.frame bits address)
      (fun r _ => atRead r) (Memory.Read.configuredRoundError plan v.admitted.logKRam
        v.admitted.logT) :=
    (EpochReadChecked.checked_restriction (readConfig v.bytecode) B s.checked.trace
      (Epoch1.readPlan g) hooks reads.toInput target d
      (BaseRestriction.carries p.frame bits)).weaken
      (BaseRestriction.initial (frame := p.frame) (bits := bits)).mp (fun _ _ ok => ok)
  refine checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3) rest follows h d
    (mid := fun r _ => atRead r) _ (vs.map Prod.snd ++ ns)
    (fun w => (rdraws.prepend um.uniform w _).2.trans (by rw [rprice]; rfl)) first ?_
  intro tr rd _
  have kept : rd.2.2 = d := EpochReadChecked.read_stable (readConfig v.bytecode) B
    s.checked.trace (Epoch1.readPlan g) hooks reads.toInput target d tr
  have carry : Checked (value rd.2.1) rd.2.2 (atRead rd.2.1) (fun _ _ => atRead rd.2.1)
      (BinaryDraws.price vs) :=
    BadCycle.carry (value rd.2.1) rd.2.2 (atRead rd.2.1) (BinaryDraws.price vs)
  refine checked_split_at_batch (b := q) (value rd.2.1) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim rd.2.1 z)) (fun z => runs (claim rd.2.1 z))
    (follows rd.2.1) rd.2.2 (mid := fun _ _ => atRead rd.2.1) _ ns
    (fun w => PathBudget.atNode_prepend_binary uq.uniform w vdraws ns) carry ?_
  intro t vals _
  have k := (Memory.Value.record_evaluation_keeps_record _ _ view
    (Memory.Read.ConfiguredOutput.native plan rd.2.1) rd.2.2 t).2.2.1
  have same : vals.2.2 = d := by
    dsimp only [vals, value] at k ⊢
    exact k.trans kept
  rw [same]
  refine (later (claim rd.2.1 vals.2.1)).weaken ?_ (fun _ _ ok => ok)
  rintro ⟨before, _⟩
  exact BaseRestriction.of_late (admitted := v.admitted) (oracles := cycleOracles v)
    (host := m.toJoinHost) (links := s.checked.links) (view := committedTable v)
    (placement := p) (native := v.bytecode) (data := bits) y
    s.checked.records (claim rd.2.1 vals.2.1) before.2

/-- **The suffix after the cycle batch tests what the memory batches test.** Record preparation
keeps the statement. The bytecode batch and the final opening test its input claims and the
canonical claims at the actual host return. The price is that of `memory_suffix_checked`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem suffix_tests (goal : Prop) (batches : BatchesTest m s y d goal)
    (c : PointerCertificateView v) (front : IntegerLayout p) (access : FrontAccess front)
    (rs vs : List PublicRows.Row)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (rprice : BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        v.admitted.logKRam v.admitted.logT)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (vprice : BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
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
    Checked ((withInteger m s c front access y).run wire runs) d goal (fun _ _ => True)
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
      s.checked.finish y cl out.address
        (fun _ => ⟨integerColumn m y.after prep, pointer ++ advice⟩)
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
  have first : Checked (prepareSharedRecords v c x reads.length input) d goal
      (fun _ _ => goal) (sharedRecordRbrError v c reads.length) :=
    ⟨HostProofs.staticTree fun _ accepted => accepted.2⟩
  refine checked_split_at_batch (b := mem.spec) (prepareSharedRecords v c x reads.length input)
    (recordPhaseId v c reads.length) rest runsMem runs d _ later
    (fun w => preparation_price_split c reads.length mem.uniform w later) first ?_
  rintro ⟨contribution, draws, ⟨⟩⟩ result _
  let prep := result.2.1.2
  refine batches (q := joint.spec) (next prep) (follows prep) (runsMem result.2.1) rs vs
    (rows.map Prod.snd ++ last) rdraws rprice vdraws vprice ?_
  intro cl
  have binary : (fun j => Reduce.Cycles.sheetZero ((committedTable v).traceRow d j)) =
      fieldTable (s.checked.trace d) :=
    RecordValueChecked.same_trace s.checked y d (committed_cells_binary v d)
  refine (bytecode_preparation_checked m s y cl prep front access d (wire := joint.spec)
    (follows prep cl)).weaken ?_ (fun _ _ ok => ok)
  rintro ⟨⟨_, _, before, _, out, _, canonical, _⟩, _⟩
  have claims := canonical.1
  rw [binary] at claims
  exact ⟨before, out.address, claims⟩

variable {s' : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s') (a : AdmittedShape.Auxiliary)
    {front : IntegerLayout p}

include i a in
/-- **The suffix tests what the memory batches test, at the reader's rows.** This is
`suffix_tests` with the rows of the reader's replay, as in `router_suffix_at_reader`. Record
preparation and the memory batches run after the cycle batch. The suffix still tests the same
`goal`, now at the replay prices. If `goal` fails, the verifier accepts
with at most the round errors of the listed rows. -/
theorem suffix_at_reader (fit : BridgeShape p) (frame : p.frame = i.frame)
    (admitted : v.admitted = (reader i).admitted) (goal : Prop)
    (batches : BatchesTest m s y d goal) (c : PointerCertificateView v)
    (access : FrontAccess front) {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m s c front access y).Follows wire) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m s c front access y).run wire h) d goal (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((PublicRows.rows r.readEvents).map Prod.snd ++
          ((PublicRows.rows r.valueEvents).map Prod.snd ++ (host.map Prod.snd ++ rest))))) := by
  intro r view host rest
  have rd : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
      (PublicRows.rows r.readEvents) := by
    rw [frame, admitted]
    exact MemoryBudget.read_draws i a
  have rp : BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
      (PublicRows.rows r.readEvents) = Memory.Read.configuredRoundError
        (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam
          v.admitted.logT := by
    rw [frame, admitted]
    have price := MemoryBudget.read_price i a []
    rw [List.append_nil] at price
    exact price
  have val : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
      (PublicRows.rows r.valueEvents) := by
    rw [frame, admitted]
    exact MemoryBudget.value_draws i a
  have vp : BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
      (PublicRows.rows r.valueEvents) = Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan) := by
    rw [frame, admitted]
    have price := MemoryBudget.value_price i a []
    rw [List.append_nil] at price
    exact price
  have width : 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame) =
      BytecodeRows.width i := by
    rw [BytecodeRows.width, Memory.Bytecode.addedDraws, Memory.Bytecode.addedDraws,
      fit.configuration, frame, (reader i).config]
    rfl
  have time : v.admitted.logT = r.logT :=
    (congrArg Admitted.logT admitted).trans (TailShape.readerDimensions i).1
  have deg : degree v.admitted = r.reduceDegree :=
    congrArg Verifier.Stages.Reduce.Cycles.degreeFor
      ((congrArg Admitted.widths admitted).trans (TailShape.readerDimensions i).2.2.1)
  have shape : addressShape v.admitted = BytecodeRows.native i :=
    congrArg addressShape admitted
  have cert := suffix_tests m s y d goal batches c front access _ _ rd rp val vp (wire := wire) h
  dsimp only at cert
  rw [width, shape, column_opening_window i frame, time, deg, frame] at cert
  exact cert

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemorySuffix
