import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleSlice
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VectorPrice

/-!
# Invalid crossing cycle digits on the reserved wire

A failing family fixes a nonzero polynomial before the key draws. It
uses the same cycle coordinates as the reserved native opening. Only the
late member equations are needed after this cut. The memory reports can therefore
be arbitrary on this branch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberBadCycle

open scoped ENNReal
open Interactive Interaction PFunctor FreeM Verifier Verifier.Transcript
open Integer.Bridge Router.Cycles Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Reduce.Cycles (TableView)
open Reduce.Ports (StraddleFamily CheckedPointer occupiedFamilies)
open Reduce.Ports.Epoch1 (placedRows selector)
open Memory.Bytecode.HostComposition (errors)
open CrossingRegistration (cycleWeightError)
open BadCycle (LateFor)
open MvPolynomial (eval)
open private CycleSource.link_fields from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PendingMembers
open private MatchingLoss.crossing_loss from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MatchingLoss
open private CycleSlice.run_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleSlice
open private BadCycle.carry from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle

section Failure

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle}
    {p : Placement v} {host : JoinHost a o} (src : CycleSource host p) {shape : ReplayShape}

include src in
/-- The link loss covers the extra coefficient of the key pair, even with one reserved rank.
For every occupied family, the record dimension plus one is at most `phaseLoss
shape.linkGroups`. -/
theorem key_degree_le_loss (dims : CycleDimensions host shape)
    (family : StraddleFamily) (mem : family ∈ occupiedFamilies (portGeometry p.frame)) :
    (portGeometry p.frame).recordBits family + 1 ≤ phaseLoss shape.linkGroups := by
  let g := portGeometry p.frame
  change g.recordBits family + 1 ≤ phaseLoss shape.linkGroups
  have present : g.occupied family = true := (List.mem_filter.mp mem).2
  cases family with
  | load =>
    have dim : shape.load = (crossingLinks g).load :=
      dims.load.symm.trans (congrArg Join.Families.load src.families)
    apply MatchingLoss.crossing_loss (tag := .load)
    rw [ReplayShape.crossings, dim]
    apply List.mem_append_left
    simp [crossingLinks, present]
  | store =>
    have dim : shape.store = (crossingLinks g).store :=
      dims.store.symm.trans (congrArg Join.Families.store src.families)
    apply MatchingLoss.crossing_loss (tag := .store)
    rw [ReplayShape.crossings, dim]
    apply List.mem_append_right
    simp [crossingLinks, present]

/-- Select a failing family before any link coefficient is drawn. -/
private theorem cycle_residual_of_failure
    (dims : CycleDimensions host shape) (data : o.bundle.Data)
    (bad : ¬ ∀ family ∈ occupiedFamilies (portGeometry p.frame), ∀ g,
      CheckedPointer (bits := p.frame.logT) (placedRows p.frame (p.bit data) family g).cycleAux
        (selector (.ofPlaced p.frame) family g)) :
    ∃ q : ConfiguredResidual host.phase a.logT, q ≠ 0 ∧
      (∀ i, q.degreeOf (.inr i) ≤ 2) ∧
      (∑ j, q.degreeOf (.inl j)) ≤ phaseLoss shape.linkGroups ∧
      ∀ (y : CycleResult host src.links p)
        (claims : MemoryClaims (geometry := portGeometry p.frame) src.native v
          ((Crossings.fromRouter y.after).sources src.records)),
        CycleSlice.AllLate (y.ports src.records claims) (placedRows p.frame (p.bit data)) →
        let out := (keyBatch host src.links).joinOutput y.result
        eval (Sum.elim out.linked.links.draws out.point) q = 0 := by
  obtain ⟨family, h⟩ := not_forall.mp bad
  obtain ⟨occ, fail⟩ := not_imp.mp h
  have fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame)
    src.families
  obtain ⟨q, ne, deg, total, van⟩ := cycle_residual (G := .ofPlaced p.frame)
    (placedRows p.frame (p.bit data)) family occ fit.phase p.trace fail
  refine ⟨q, ne, deg, total.trans ((Nat.le_succ _).trans
    (key_degree_le_loss src dims family occ)), ?_⟩
  intro y claims allLate out
  have slice := late_cycle_slice _ _ family occ allLate
  obtain ⟨_, point, _⟩ := CycleSource.link_fields src y claims family
    (List.mem_filter.mp occ).2
  have cycle : (y.ports src.records claims).shared.link = out.point ∘ Fin.cast p.trace := by
    change host.cyclePoint y.after.output ∘ Fin.cast p.trace = _
    rw [y.same]
    exact congrArg (fun x => x ∘ Fin.cast p.trace) (src.output_points out).2.1
  apply van
  rw [point, cycle] at slice
  exact slice

/-- The checked cycle core restricts the selected polynomial. -/
private theorem checked_cycle_failure
    (dims : CycleDimensions host shape) (x : host.Statement) (data : o.bundle.Data)
    (bad : ¬ ∀ family ∈ occupiedFamilies (portGeometry p.frame), ∀ g,
      CheckedPointer (bits := p.frame.logT) (placedRows p.frame (p.bit data) family g).cycleAux
        (selector (.ofPlaced p.frame) family g)) :
    Checked (host.runWith src.checkedBatch x) data False
      (fun result _ => ∃ (y : CycleResult host src.links p),
        y.result = result ∧
        ∃ claims : MemoryClaims (geometry := portGeometry p.frame) src.native v
          ((Crossings.fromRouter y.after).sources src.records),
          CycleSlice.AllLate (y.ports src.records claims) (placedRows p.frame (p.bit data)))
      (host.runRoundError (nodeError (phaseLoss shape.linkGroups)) src.checkedBatch) := by
  obtain ⟨q, ne, deg, budget, van⟩ := cycle_residual_of_failure src dims data bad
  refine (CycleSlice.run_checked src q deg _ budget x data).weaken ne ?_
  rintro result _ ⟨y, rfl, claims, allLate⟩
  exact van y claims allLate

/-- Invalid cycle pointers give a false initial assertion. The cycle batch and the crossing
weights accept with late equations that hold (`LateFor`) only after a bad challenge. Given the
transcript before it, each challenge is bad with probability at most its round error at its
node. The remaining
crossing vector preserves the late equations on the same datum. -/
theorem bad_cycle_run (dims : CycleDimensions host shape) (stmt : host.Statement)
    (d : o.bundle.Data) (bad : ¬ BadCycle.Valid p d) :
    Checked (src.run stmt) d False (LateFor src)
      (cycleWeightError src (nodeError (phaseLoss shape.linkGroups))) := by
  let s := src
  let h := host
  have batch := checked_cycle_failure src dims stmt d bad
  unfold CycleSource.run
  refine Router.Slots.Checked.bind_evaluated
    (q := FreeM.append h.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (CrossingWeight.after_error h) (fun _ => 0))
    batch ?_
  intro tr _
  let result := ((h.runWith s.checkedBatch stmt).eval d tr).2
  let out := (keyBatch h s.links).toBatch.result result.1
  have kept : result.2 = d := (s.runWith_shape stmt d tr).1
  let pending := ∃ y : CycleResult h s.links p, y.result = result.1 ∧ LateFor s y d
  refine Router.Slots.Checked.bind_evaluated (q := OracleProtocolSpec.done)
    (cost := fun _ => 0)
    (BadCycle.carry (h.afterBatch out) result.2 pending (CrossingWeight.after_error h)) ?_
  intro u passed
  let post := ((h.afterBatch out).eval result.2 u).2
  have datum : post.2 = d := (CrossingWeight.after_facts out result.2 u passed).2.1.trans kept
  have witness (y : CycleResult h s.links p) (late : LateFor s y post.2)
      (same : y.result = result.1) : pending :=
    ⟨y, same, (congrArg (LateFor s y) datum).mp late⟩
  exact ⟨.done fun failed accepted => failed (witness _ accepted.2 rfl)⟩

end Failure

open Hosted CrossingRegistration
open Reduce.Ports.Epoch1 (Geometry crossingShapes portProtocolSpec)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)
open private IntegerHost.finishMoves IntegerHost.integer_finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerSchedule

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (m : MJoin v) (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)

/-- The record preparation and the two memory batches pass along the
late equations extracted at the bytecode root. -/
theorem late_suffix (c : PointerCertificateView v)
    (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    (rs vs : List PublicRows.Row)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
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
      (LateFor s.checked y d) (fun _ _ => True)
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
      (LateFor s.checked y d) (sharedRecordRbrError v c reads.length)) ?_
  rintro ⟨contribution, draws, ⟨⟩⟩ result _
  let prep := result.2.1.2
  refine memory_batches_carry m s y (q := joint.spec) d _ (next prep) (follows prep)
    (runsMem result.2.1) rs vs (rows.map Prod.snd ++ last) rdraws vdraws ?_
  intro cl
  exact (bytecode_preparation_checked m s y cl prep front access d (wire := joint.spec)
    (follows prep cl)).weaken (fun h => ⟨cl, h.1.2.2.1.2⟩) (fun _ _ h => h)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberBadCycle
