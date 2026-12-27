import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Conjunction
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.JoinRows
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VectorPrice

/-!
# The cycle continuation of the reserved slot exchange

The slot report fixes the statement of the checked key batch. Its cycle rounds test
the two polynomial identities before the reported record contribution is prepared.
The cost after that cut is independent of the preceding slot and cycle messages.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked)
open Reduce.Ports.Epoch1 (Geometry crossingShapes)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)

include frame in
/-- Only the height of the commitment enters the column-opening window. -/
theorem column_opening_window :
    let view := committedTable v
    let original := ReductionRows.view i
    OpeningRows.window view view.grows = OpeningRows.window original original.grows := by
  intro view original
  have height : view.logCommittedSheets = original.logCommittedSheets :=
    p.sheets.trans (congrArg (fun h => h.placement.logSheets) frame)
  have growth : view.grows = original.grows :=
    congrArg (fun n => decide (0 < n)) height
  rw [OpeningRows.window, OpeningRows.window, growth, Openings.columnRounds, height]
  rfl

include frame admitted fit in
/-- **A memory suffix certificate moves to the reader's rows.** Take any assertion `S`. A
memory suffix certificate for `S` at the committed table's rows also holds at the rows of the
reader's replay. The transport holds even when
rebinding changes the source values and the reported endpoint claims.

The premise `cert` gives the certificate for any read and value draw rows with the read price.
The premises `frame`, `admitted` and `fit` identify the table's dimensions, bytecode width and
opening window with the reader's. -/
theorem suffix_rows_at_reader (m : MJoin v) (source : IntegerSource m p)
    (y : CycleResult m.toJoinHost source.checked.links p) (c : PointerCertificateView v)
    (access : FrontAccess front) (d : B.Data)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m source c front access y).Follows wire) (S : Prop)
    (cert : ∀ rs vs, MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
        (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs →
      BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
        (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
        Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
          v.admitted.logKRam v.admitted.logT →
      BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs →
      let g := Geometry.ofPlaced p.frame
      let view := committedTable v
      let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
      let host := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
        BytecodeRows.hostRows (addressShape v.admitted) (recordShape v c :: crossingShapes g))
      let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
        (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++
          (OpeningRows.window view view.grows).map Prod.snd)
      Checked ((withInteger m source c front access y).run wire h) d S (fun _ _ => True)
        (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
          (rs.map Prod.snd ++ (vs.map Prod.snd ++ (host.map Prod.snd ++ last)))))) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m source c front access y).run wire h) d S (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest))))) := by
  intro r view host rest
  have rd : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
      (rows r.readEvents) := by
    rw [frame, admitted]
    exact MemoryBudget.read_draws i a
  have rp : BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
      (rows r.readEvents) = Memory.Read.configuredRoundError
        (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT := by
    rw [frame, admitted]
    have price := MemoryBudget.read_price i a []
    rw [List.append_nil] at price
    exact price
  have val : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
      (rows r.valueEvents) := by
    rw [frame, admitted]
    exact MemoryBudget.value_draws i a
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
  have moved := cert _ _ rd rp val
  dsimp only at moved
  rw [width, shape, column_opening_window i frame, time, deg, frame] at moved
  exact moved

include frame admitted fit in
/-- The projected memory rows match the registered host even when rebinding changes
the source values and the reported endpoint claims. -/
private theorem suffix_at_reader (m : MJoin v) (source : IntegerSource m p)
    (y : CycleResult m.toJoinHost source.checked.links p) (c : PointerCertificateView v)
    (access : FrontAccess front) (d : B.Data)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m source c front access y).Follows wire) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m source c front access y).run wire h) d
      (m.residualsAt c y.after.output d ∧ AdviceOpening front access d) (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest))))) :=
  suffix_rows_at_reader i a front fit frame admitted m source y c access d h _
    fun rs vs rd _ val => memory_suffix_checked m source y c front access d rs vs rd val h

/-- Attach the cycle polynomial test to the evaluated suffix, with the crossing
weights charged before the first draw in that suffix. -/
private theorem join_step (m : MJoin v) (source : IntegerSource m p)
    (c : PointerCertificateView v) (access : FrontAccess front)
    (stmt : m.toJoinHost.Statement) (d : B.Data) (r : ReplayShape)
    (dims : CycleDimensions m.toJoinHost r)
    {wire q : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    [uq : Choreo.HasUniformChallenges q]
    (run : (IntegerSource.script m source c front access stmt).Follows wire)
    (runs : ∀ y, (withInteger m source c front access y).Follows q)
    (ns : List Ledger.Epoch1.Node)
    (last : ∀ y e, Checked ((withInteger m source c front access y).run q (runs y)) e
      (m.residualsAt c y.after.output e ∧ AdviceOpening front access e) (fun _ _ => True)
      (atNode uq.uniform ns)) :
    Checked ((IntegerSource.script m source c front access stmt).run wire run) d
      ((v.pointer.OneHot v.live d ∧ ParityCoverage v d) ∧ AdviceOpening front access d)
      (fun _ _ => True)
      (atNode u.uniform ((checkedCycleEvents r).flatMap Event.nodes ++ ns)) := by
  have first := checked_with_fixed (AdviceOpening front access d)
    (cycle_residuals_checked m source.checked c stmt d (nodeError (phaseLoss r.linkGroups)))
  rw [source.checked.cycle_weight_error_eq dims] at first
  rw [← cycleRows_nodes]
  refine checked_split_at_batch (b := q) (source.checked.run stmt) source.checked.checkedPhases
    (withInteger m source c front access) runs run d _ ns
    (fun w => PathBudget.atNode_prepend_binary uq.uniform w (source.checked.run_prices dims) ns)
    first (fun tr _ => ?_)
  have same := CrossingRegistration.cycle_run_keeps_data source.checked stmt d tr
  exact (last _ _).weaken (fun h => ⟨h.1, same ▸ h.2⟩) (fun _ _ ok => ok)

include frame admitted in
/-- The callback receives the actual indexed output of the grouped slot reader.
Its initial assertion no longer depends on any sampled cycle coordinate. -/
theorem slot_callback_checked (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (cov : Coverage v) (c : PointerCertificateView v) (access : FrontAccess front)
    (seed d : B.Data) (xs : Selections p.frame)
    (out : CoveredCycles.Result front pointer route cov xs)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints))) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d
      ((v.pointer.OneHot v.live d ∧ ParityCoverage v d) ∧ AdviceOpening front access d)
      (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s).drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs)
      rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  refine join_step front m src c access out d r dims
    (wire := (CoveredCycles.localTail front).spec) (q := q.spec)
    (CoveredCycles.follows front fit pointer route cov c access seed xs out)
    (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs) _ ?_
  exact fun y e => suffix_at_reader i a front fit frame admitted m src y c access e
    (wire := q.spec) (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs y)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
