import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.BadCycle
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Digits
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Live
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Load
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.KeyMismatch
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Ram
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Read
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Resume

/-!
# The reserved slot callback at the reader's prices

A malformed cycle pointer is tested before interpreting the RAM fields.
On the valid branch the record, extra column, late port members and native
reports all come from the same final reduction. The independent store delta
remains available to the grouped exchange.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberWindow

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked)
open Reduce.Ports.Epoch1 (Geometry crossingShapes)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)
open Router.Slots.Virtual (VirtualOutput)
open ActualGather (Decoded Triple)
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)

include frame admitted fit in
/-- Transfer the read and value prices separately. The other suffix rows
depend only on the dimensions of the admitted instance. -/
private theorem priced (m : MJoin v) (source : IntegerSource m p)
    (y : CycleResult m.toJoinHost source.checked.links p) (c : PointerCertificateView v)
    (access : FrontAccess front) (d : B.Data) (state : Prop)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m source c front access y).Follows wire)
    (proveAt :
      ∀ rs vs : List PublicRows.Row,
      MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs →
      BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs →
      BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT →
      BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan) →
    let g := Geometry.ofPlaced p.frame
    let view := committedTable v
    let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
    let addrRows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape v.admitted) (recordShape v c :: crossingShapes g))
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    Checked ((withInteger m source c front access y).run wire h) d
      state (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        (rs.map Prod.snd ++ (vs.map Prod.snd ++ (addrRows.map Prod.snd ++ last)))))) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m source c front access y).run wire h) d
      state (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest))))) := by
  intro r view host rest
  have rd : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)
      (rows r.readEvents) := by
    rw [frame, admitted]
    exact MemoryBudget.read_draws i a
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
  have cert := proveAt _ _ rd val (by
    rw [frame, admitted]
    have price := MemoryBudget.read_price i a []
    rw [List.append_nil] at price
    exact price) (by
    rw [frame, admitted]
    have price := MemoryBudget.value_price i a []
    rw [List.append_nil] at price
    exact price)
  dsimp only at cert
  rw [width, shape, column_opening_window i frame, time, deg, frame] at cert
  exact cert

include frame admitted in
/-- **The slot callback checks the virtual output and a caller's claim.** Up to round errors,
an accepting run gives both. The slot output lies in the virtual output language, and `prior`
holds. The caller derives `prior` from store openings. It needs one for every decoded store
whose crossings match the joined registration. When the frame reserves loads but no stores,
the run tests mismatched keys at a corrected opening. -/
theorem callback_recovers_output (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (cov : Coverage v) (c : PointerCertificateView v) (access : FrontAccess front)
    (seed d : B.Data) (xs : Selections p.frame)
    (pack : VirtualOutput ⟨v.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (slot : VirtualOutput ⟨v.logT⟩ (families p.frame).exitShape) (prior : Prop)
    (agree : PointersAgree v d pointer) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d)
    (live : ∀ f j, j < (p.frame.census f).live →
      route f j = ((Placed.table p d f).row j).cycle)
    (store : (∀ (u : Decoded p .store) (coeff : Triple),
      (CoveredCycles.joined front fit pointer route cov xs).registered.crossings =
        (register u.first (Placed.fixed p u.prog u.route) (u.selections coeff)).crossings →
      StoreOpening p d u.x u.sent) → prior)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints))) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs (cast pack slot)) d
      ((slot, d) ∈ Router.Slots.Virtual.outputLanguage (CoveredCycles.routing p)
        (CoveredCycles.gathers front pointer route cov xs) (families p.frame).exitShape ∧ prior)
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
  let runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  by_cases digits : ∀ j, ∀ k ∈ Protocol.Layout.bytecodeChunks v.admitted.widths ++
      Protocol.Layout.ramChunks v.admitted.widths,
      Protocol.Tables.OneHot (src.checked.trace d j) k.1 k.2
  case neg =>
    let stmt := cast pack slot
    have first := MemberDigits.bad_run src.checked r stmt d digits
    rw [src.checked.cycle_weight_error_eq dims] at first
    rw [← cycleRows_nodes]
    refine Checked.weaken (checked_split_at_batch (b := q.spec) (wire := (CoveredCycles.localTail front).spec)
      (src.checked.run stmt) src.checked.checkedPhases (withInteger m src c front access)
      runs (CoveredCycles.follows front fit pointer route cov c access seed xs stmt) d _ _
      (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) _)
      first ?_) False.elim (fun _ _ ok => ok)
    intro tr out _
    have same : out.2.2 = d := CrossingRegistration.cycle_data src.checked stmt d tr
    rw [same]
    refine priced i a front fit frame admitted m src out.2.1 c access d _ (wire := q.spec)
      (runs out.2.1) ?_
    intro rs vs rd val readPrice _
    exact MemberDigits.digit_suffix m src out.2.1 c front access d rs vs rd val readPrice
      (wire := q.spec) (runs out.2.1)
  by_cases valid : BadCycle.Valid p d
  · by_cases keys : p.frame.ranks .store = 0 → (p.frame.census .load).live ≠ 0 →
        ∀ z, src.checked.KeyMatching (cast pack slot) d z
    · refine MemberResume.resume front fit pointer route cov xs c access seed d prior pack slot
        r _ dims ?_
      intro tr out y _ wire input _ scale
      refine priced i a front fit frame admitted m src y c access d _ (wire := q.spec) (runs y) ?_
      intro rs vs rd val readPrice valuePrice
      refine MemberRead.checked_suffix m src y c front access d rs vs rd val readPrice valuePrice
        _ valid ?_ (wire := q.spec) (runs y)
      intro view source x prep cl addr ranks point before added _ canonical delta advice evidence prepared
      obtain ⟨routed, placed⟩ := MemberRam.routed front fit pointer route cov xs d live
      have read := MemberRead.recover source y d evidence (fun st lv =>
        MemberLoad.disjoint src.checked (cast pack slot) d (keys st lv)
          (fun j k hk => digits j k (List.mem_append_left _ hk)) y st)
      refine ⟨⟨?_, ?_⟩, store ?_⟩
      · exact MemberLive.live front fit pointer route cov xs c d agree hot parity y cl
          (fun _ => integerColumn m y.after prep) addr.address routed ranks point before added
          canonical advice prepared read
      · exact MemberRam.port_claim front fit pointer route cov xs d pack slot y placed wire input
          scale ranks digits read.portReads
      · intro u coeff registered
        exact store_opening_of_delta source y cl addr.ports d u coeff registered (committed_cells_binary v d) delta
    · have noStore : p.frame.ranks .store = 0 :=
        Classical.byContradiction fun st => keys fun st' => (st st').elim
      have someLoad : (p.frame.census .load).live ≠ 0 := fun lv => keys fun _ lv' => (lv' lv).elim
      have mismatch : ¬ ∀ z, src.checked.KeyMatching (cast pack slot) d z :=
        fun all => keys fun _ _ => all
      have plan : Epoch1.readPlan (portGeometry p.frame) ≠ [] := by
        intro empty
        have ranks : p.frame.ranks .load ≠ 0 := fun zero => someLoad (Nat.eq_zero_of_le_zero
          ((p.frame.census_live_le_ranks .load).trans (le_of_eq zero)))
        have mem : Straddle.Family.load ∈ Reduce.Ports.occupiedFamilies (portGeometry p.frame) := by
          simp [Reduce.Ports.occupiedFamilies, portGeometry, ranks]
        rw [Epoch1.readPlan, List.map_eq_nil_iff] at empty
        rw [empty] at mem
        exact List.not_mem_nil mem
      obtain ⟨scale, fixed⟩ := KeyMismatch.fixed_scale front fit pointer route cov xs
      refine KeyMismatch.resume front fit pointer route cov xs c access seed d _ pack slot r _
        (scale (cast pack slot) d) dims mismatch ?_
      intro tr y wire
      refine priced i a front fit frame admitted m src y c access d _ (wire := q.spec) (runs y) ?_
      intro rs vs rd val readPrice valuePrice
      refine MemberRead.checked_suffix m src y c front access d rs vs rd val readPrice valuePrice
        _ valid ?_ (wire := q.spec) (runs y)
      intro view source x prep cl addr ranks point before added _ canonical _ advice evidence prepared
      obtain ⟨routed, _⟩ := MemberRam.routed front fit pointer route cov xs d live
      exact KeyMismatch.corrected_post front fit pointer route cov xs c d agree hot parity _ y cl
        (fun _ => integerColumn m y.after prep) addr.address routed ranks point before added
        canonical advice prepared (MemberRead.input_of_occupied source y d evidence plan)
        (by have e := fixed y d; rw [wire] at e; exact e)
  · let stmt := cast pack slot
    have first := MemberBadCycle.bad_cycle_run src.checked dims stmt d valid
    rw [src.checked.cycle_weight_error_eq dims] at first
    rw [← cycleRows_nodes]
    refine Checked.weaken (checked_split_at_batch (b := q.spec) (wire := (CoveredCycles.localTail front).spec)
      (src.checked.run stmt) src.checked.checkedPhases (withInteger m src c front access)
      runs (CoveredCycles.follows front fit pointer route cov c access seed xs stmt) d _ _
      (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) _)
      first ?_) False.elim (fun _ _ ok => ok)
    intro tr out _
    have same : out.2.2 = d := CrossingRegistration.cycle_data src.checked stmt d tr
    rw [same]
    refine priced i a front fit frame admitted m src out.2.1 c access d _ (wire := q.spec)
      (runs out.2.1) ?_
    intro rs vs rd val _ _
    exact MemberBadCycle.late_suffix m src out.2.1 c front access d rs vs rd val
      (wire := q.spec) (runs out.2.1)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberWindow
