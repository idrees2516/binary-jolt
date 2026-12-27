import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Batches
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Tables
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ResumedStore

/-!
# Memory identities with reserved crossing tables

The output and protection residuals depend only on the committed writes. Fix one
polynomial before registration and restrict it through the shared slot rounds and
the cycle batch. The key links separate the virtual reads from native increments.
The carry check on each live rank leaves room for both words of the access.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations.MemoryProof

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript MvPolynomial
open Spec.Epoch1 (Instance Shape PlacedHeader)
open Commitment (Bundle reader)
open CrossingRegistration
open CrossingRegistration.AdmittedShape (Auxiliary)
open CrossingRegistration.ResumeCycles (localTail)
open Router.Slots (Checked Errors restrictSlots bitSlot)
open Memory.Bytecode.HostComposition (errors)
open Straddle (Family)
open Obligations

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {s : Shape} {a : Admitted}

section Slots

open Router.Slots.Virtual (RoutedGather)
open ActualGather (Triple exitOf)
open FinalGather (History)
open BudgetSlots (closingRate closingPrice earlierRate earlierPrice)
open Commitment (closingUniform closingReply decodedReply afterClosing)
open private NativeSlotReturn.checked_align from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn

variable {B : OracleBundle} {w : OracleProtocolSpec}

variable {view : Reduce.Cycles.TableView a B} (p : Placement view)
    (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) {f : Family}
    (q : MvPolynomial (Fin 17 ⊕ Fin a.logT) F128) (deg : ∀ j, q.degreeOf j ≤ 2)
    (i : Instance s) (aux : Auxiliary) (same : p.frame = i.frame)

variable [Choreo.HasUniformChallenges w] (cost : Errors w)
    (stop : Script B .empty Unit OracleProtocolSpec.done)
    (next : Selections p.frame → ActualGather.Result p → Script B .empty Unit w)
    (later : ∀ xs v, Checked (next xs v) d (restrictSlots q v.claims.slotPoint = 0)
      (fun _ _ => True) cost)

include deg aux same later in
/-- A decoded closing response binds the slot result to its own selected cycle host. -/
private theorem closing (c : Commitment.Closing p) (h : History p.frame f) :
    Checked (closingReply p n c h stop next) d (q = 0) (fun _ _ => True)
      (closingPrice p.frame f cost) := by
  have message (x : Point p.frame f) (msg : Message f) (answer : Option (Straddle.ValueFields F128))
      (ok : decode f msg = answer) :
      letI := closingUniform (exitOf p) w answer
      Checked (afterClosing p n c h stop next x msg answer ok) d (q = 0) (fun _ _ => True)
        (closingRate f (exitOf p) cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d _ stop _
    | some sent =>
      let u := decodedReply p n c h x msg sent ok
      refine Checked.bind_evaluated (s := u.grouped) (q := w)
        (k := fun y => next (u.selections (ActualGather.triple y.1)) y.2) (cost := cost)
        (grouped_slot_checked aux i u same d q fun j => deg (.inl j)) ?_
      rintro ⟨z, t⟩ _
      have eq := u.slot_eval d z t
      rw [eq.1, eq.2.1]
      exact later _ _
  let _ := @Choreo.HasUniformChallenges.message (Message f)
    (fun msg => Commitment.closingChild (exitOf p) w (decode f msg)) fun msg =>
      closingUniform (exitOf p) w (decode f msg)
  unfold closingReply Commitment.reply
  refine Checked.draw (fun _ => q = 0) (fun bad => by simp [bad]) ?_
  exact fun x => ⟨.messageKeep fun msg => Classical.choice (message x msg _ rfl)⟩

/-- A preceding load draws its own triple before the closing store. -/
private theorem earlier (child : Sample p.frame .load → Script B .empty Unit w)
    (run : ∀ sample, Checked (child sample) d (q = 0) (fun _ _ => True) cost) :
    Checked (Commitment.tripleReply p n .load stop child) d (q = 0)
      (fun _ _ => True) (earlierPrice p.frame cost) := by
  have message (x : Point p.frame .load) (msg : Message .load)
      (answer : Option (Straddle.ValueFields F128)) (ok : decode .load msg = answer) :
      letI := afterUniform w answer
      Checked (afterMessage stop child x msg answer ok) d (q = 0) (fun _ _ => True)
        (earlierRate cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d _ stop _
    | some sent =>
      exact Checked.draw (k := fun z : Triple => child ⟨x, msg, sent, ok, z⟩)
        (err := BudgetSlots.drawRate Triple (Ledger.nodeError 1) cost)
        (fun _ => q = 0) (fun bad => by simp [bad]) (fun z => run ⟨x, msg, sent, ok, z⟩)
  let _ := @Choreo.HasUniformChallenges.message (Message .load)
    (fun msg => afterSpec w (decode .load msg)) fun msg => afterUniform w (decode .load msg)
  unfold Commitment.tripleReply Commitment.reply
  refine Checked.draw (fun _ => q = 0) (fun bad => by simp [bad]) ?_
  exact fun x => ⟨.messageKeep fun msg => Classical.choice (message x msg _ rfl)⟩

/-- Casting the occupied result to its indexed type preserves the slot point. -/
private theorem slot_cast (gs : List (RoutedGather B)) (active : gs ≠ [])
    (e : ActualGather.Result p = SlotResult a p.frame gs) (v : ActualGather.Result p) :
    (inputOf a p.frame gs (cast e v)).slotPoint = v.claims.slotPoint := by
  cases gs with
  | nil => exact (active rfl).elim
  | cons => rfl

include deg aux same in
/-- Route the restriction through whichever family closes the exchange. -/
private theorem exchange (c : Commitment.Closing p)
    (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (k : ∀ xs : Selections p.frame,
      SlotResult a p.frame (GroupedSlots.Gs p n c xs) → Script B .empty Unit w)
    (capacity : ∃ family, p.frame.ranks family ≠ 0)
    (step : ∀ xs v, Checked (k xs v) d
      (restrictSlots q (inputOf a p.frame (GroupedSlots.Gs p n c xs) v).slotPoint = 0)
      (fun _ _ => True) cost) :
    Checked (GroupedSlots.run p n c active stop k) d (q = 0) (fun _ _ => True)
      (BudgetSlots.wirePrice p.frame cost) := by
  have resume (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0) (xs v) :
      Checked (GroupedSlots.resume p n c occ k xs v) d (restrictSlots q v.claims.slotPoint = 0)
        (fun _ _ => True) cost := by
    have cert := step xs (cast (GroupedSlots.result_eq p n c occ xs) v)
    rw [slot_cast p _ (GroupedSlots.nonempty p n c occ xs) _ v] at cert
    exact cert
  unfold GroupedSlots.run BudgetSlots.wirePrice
  by_cases l : p.frame.ranks .load = 0
  · by_cases st : p.frame.ranks .store = 0
    · obtain ⟨family, nonzero⟩ := capacity
      cases family <;> contradiction
    rw [dite_eq_left l, dite_eq_right st, dite_eq_left l, dite_eq_right st]
    exact NativeSlotReturn.checked_align (GroupedSlots.wire_store p.frame w l st) _ d _ _
      (closing p n d q deg i aux same cost stop _ (resume (.inr st)) c (.storeOnly l st))
  by_cases st : p.frame.ranks .store = 0
  · rw [dite_eq_right l, dite_eq_left st, dite_eq_right l, dite_eq_left st]
    exact NativeSlotReturn.checked_align (GroupedSlots.wire_load p.frame w l st) _ d _ _
      (closing p n d q deg i aux same cost stop _ (resume (.inl l)) c (.loadOnly l st))
  rw [dite_eq_right l, dite_eq_right st, dite_eq_right l, dite_eq_right st]
  refine NativeSlotReturn.checked_align (GroupedSlots.wire_both p.frame w l st) _ d _ _ (earlier p n d q
    (closingPrice p.frame .store cost) stop
    (fun sample => closingReply p n c (.both l st sample) stop
      (GroupedSlots.resume p n c (.inl l) k)) ?_)
  exact fun sample => closing p n d q deg i aux same cost stop _ (resume (.inl l)) c
    (.both l st sample)

end Slots

open Memory
open Composition.Configured.BaseResiduals (AtPoint Initial)
open Reduce.Ports (occupiedFamilies)
open Constraints.Run (ListsProgram laneRow)
open Constraints.Run.Epoch1 (laneBase LaneRowsHold CrossingRow crossingPort recordIncrement
  OutputsAgree ProtectionHolds selectedRowsOfFrame)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Straddle (TableKeyLinkAt linkCycleOf)
open SheetExtraction (selectedRows)

section Sheets

variable (i : Instance s) (d : i.frame.Sheets)

/-- Transport the trace, key links and program listing together to the reader dimensions. -/
private theorem inputs (chunks : ChunksHold i d) (lanes : LanesHold i d)
    (slots : SlotCycleHolds i d) :
    let r := reader i
    let B := (ResumeCycles.oracles i).trace d
    let tables := i.frame.decodeTable d
    let rows := (tables .load).live ++ (tables .store).live
    let cfg := r.program.configuration
    let w := r.admitted.widths
    let keys := fun n : ℕ =>
      let j : Fin (2 ^ r.admitted.logT) := Fin.ofNat _ n
      (linkCycleOf cfg (laneRow cfg B w r.program.pub j)
        (laneBase rows B w r.program.pub j) (Protocol.laneParts B w j)).key
    ListsProgram cfg i.source r.admitted.lowestAddress.toBitVec r.program.pub ∧
    Protocol.ChunksOneHot w (Read.readFieldTable B) ∧
    LaneRowsHold cfg w (Read.readFieldTable B) rows r.program.pub r.admitted.lowestAddress.toBitVec ∧
    ∀ f α b u, TableKeyLinkAt r.admitted.logT (tables f) keys α b u := by
  intro r B tables rows cfg w keys
  obtain ⟨pub, low, _, _, valid⟩ := selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  rw [low] at valid
  unfold LanesHold at lanes
  simp only [low] at lanes
  have move (t : ℕ) (u : Protocol.Layout.ChunkWidths)
      (P : PublicRows (logKRam u) (logKBytecode u)) (c : Bytecode.Configuration) (addr : Rv64i.Word)
      (ht : t = s.logT) (hu : u = i.frame.widths) (hp : HEq P (selectedRows i))
      (hc : c = s.configuration) (ha : addr = i.base.lowestAddress.toBitVec) :
      let bits := fun (j : Fin (2 ^ t)) => d ⟨0, Nat.two_pow_pos _⟩
        (Fin.cast (congrArg (2 ^ ·) ht) j)
      let key := fun n : ℕ =>
        let j : Fin (2 ^ t) := Fin.ofNat _ n
        (linkCycleOf c (laneRow c bits u P j) (laneBase rows bits u P j)
          (Protocol.laneParts bits u j)).key
      ListsProgram c i.source addr P ∧
      Protocol.ChunksOneHot u (fun j k => (ofBool (bits j k) : F128)) ∧
      LaneRowsHold c u (fun j k => (ofBool (bits j k) : F128)) rows P addr ∧
      ∀ f α b v, TableKeyLinkAt t (tables f) key α b v := by
    subst t u c addr
    obtain rfl := eq_of_heq hp
    exact ⟨valid.lists, chunks, lanes, slots.1⟩
  exact move _ _ r.program.pub _ _ r.time.symm r.widths.symm (r.pub.trans pub.symm)
    r.config (congrArg UInt64.toBitVec r.low)

/-- At one cycle all live records name the same base word, even with repeated records. -/
private theorem linked (chunks : ChunksHold i d) (lanes : LanesHold i d)
    (slots : SlotCycleHolds i d)
    (bound : ∀ f, ∀ g < (i.frame.decodeTable d f).census.live,
      ((i.frame.decodeTable d f).row g).baseWord + 1 < 2 ^ (reader i).admitted.logKRam) :
    let r := reader i
    let tables := i.frame.decodeTable d
    let rows := (tables .load).live ++ (tables .store).live
    ∀ j : Fin (2 ^ r.admitted.logT), ∃ base, ∀ row ∈ rows, row.2.cycle = j.val →
      row.2.baseWord = base := by
  intro r tables rows j
  let B := (ResumeCycles.oracles i).trace d
  let w := r.admitted.widths
  let cfg := r.program.configuration
  let keys := fun n : ℕ =>
    let k : Fin (2 ^ r.admitted.logT) := Fin.ofNat _ n
    (linkCycleOf cfg (laneRow cfg B w r.program.pub k)
      (laneBase rows B w r.program.pub k) (Protocol.laneParts B w k)).key
  refine ⟨(Protocol.laneParts B w j).ramIndex.toNat, ?_⟩
  intro row mem time
  obtain ⟨f, live⟩ : ∃ f, row ∈ (tables f).live :=
    (List.mem_append.mp mem).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
  obtain ⟨g, hg, found⟩ := List.mem_filterMap.mp live
  obtain ⟨⟨flag, _⟩, tile, rfl⟩ := Option.map_eq_some_iff.mp found
  have valid : (tables f).Valid := ⟨i.frame.census_live_le_ranks f, i.frame.ranks_le_pow f⟩
  have inside : g < (tables f).census.live := List.mem_range.mp hg
  have key := (Straddle.tableKey_agrees r.admitted.logT (tables f) valid keys
    ((inputs i d chunks lanes slots).2.2.2 f) g inside).2 (f.pair flag)
      (by simp [Straddle.Table.pairAt, tile])
  change ((tables f).row g).cycle = j.val at time
  rw [time] at key
  have index : Fin.ofNat (2 ^ r.admitted.logT) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold keys at key
  rw [index] at key
  have exp : r.admitted.logKRam ≤ 61 := by
    have := r.admitted.dims.ram.2
    show logKRam r.admitted.widths ≤ 61
    omega
  have window : 2 ^ r.admitted.logKRam ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) exp
  exact (Straddle.keyAgreement_of_keyAgrees (family := f) (List.get_mem _ flag)
    ((Protocol.laneParts_ramIndex_lt B w j).trans_le window)
    ((Nat.lt_of_succ_lt (bound f g inside)).trans_le window) key).baseWord

end Sheets

section History

open Memory.Read.Epoch1 (allWrites portWrites_recordHooks)
open Ports.Epoch1 (portWrite CommittedRecord)
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records
open private Read.twoPart_empty Read.twoPart_add_scaled from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Meaning

/-- Only the store writer contributes to the aggregate update. Its records are
the committed projections used in the decoded RAM history. -/
private theorem increments {o : Router.Cycles.ConfiguredOracles a}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}
    (plan : Native o p) (d : o.bundle.Data) :
    let g := portGeometry p.frame
    let src : MemorySources o.bundle := ⟨plan.source.records, fun _ => (0, 0)⟩
    ∀ (k : Fin (2 ^ a.logKRam)) (bit : Fin 64) (j : Fin (2 ^ a.logT)),
      Read.portWrites (readConfig plan.program)
      (readHooks (geometry := g) plan.program src) d k bit j =
      recordIncrement a.widths (plan.rows d) k bit j := by
  intro g src k bit j
  have writers : allWrites (fun (_ : Fin (Read.writerCount (readPlan g).toPortPlan))
      data => src.records .store data) d = plan.source.records .store d := by
    apply CrossingRegistration.writer_list g (plan.source.records .store d)
    intro absent
    have noRanks : p.frame.ranks .store = 0 := by simpa [g, portGeometry] using absent
    have empty := p.frame.census_live_le_ranks .store
    rw [noRanks] at empty
    apply List.eq_nil_of_length_eq_zero
    rw [plan.source.records_eq d, Reduce.Ports.Epoch1.live_length]
    exact Nat.eq_zero_of_le_zero empty
  have writes (l w : ℕ) : portWrite ((plan.rows d).map crossingPort) l w =
      portWrite (plan.source.records .store d) l w := by
    rw [Native.rows, List.map_append]
    refine CrossingRegistration.ignore_loads _ _ _ _ ?_
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rank, _, found⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp found
    have loads : ∀ pair ∈ Family.load.pairs, pair.kind.isStore = false := by decide
    rw [crossingPort, CommittedRecord.writeAt_ofCrossing]
    simp [loads (Family.load.pair flag) (List.get_mem _ _)]
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  refine (portWrites_recordHooks (config := readConfig plan.program) (oracle := o.bundle)
    CharTwo.add_self_eq_zero (readPlan g) (fun l data => src.reads (readerFamily g l) data)
    (fun _ data => src.records .store data) d k bit j).trans ?_
  rw [writers, Constraints.Run.Epoch1.recordIncrement_eq, Constraints.Run.Epoch1.recordDelta, writes]
  rfl

/-- A word outside the linked pair isolates the native protection residual. -/
private theorem untouched (a : Admitted) (rows : List CrossingRow) (j : Fin (2 ^ a.logT))
    (base : ℕ) (link : ∀ row ∈ rows, row.2.cycle = j.val → row.2.baseWord = base) :
    ∃ k : Fin (2 ^ a.logKRam), ∀ bit : Fin 64,
      recordIncrement (R := F128) a.widths rows k bit j = 0 := by
  have room : 2 < 2 ^ a.logKRam :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) a.dims.ram.1)
  let k : Fin (2 ^ a.logKRam) := if base = 0 then ⟨2, room⟩ else ⟨0, Nat.two_pow_pos _⟩
  have outside : ¬ (base ≤ k.val ∧ k.val < base + 2) := by
    unfold k
    split <;> simp only <;> omega
  refine ⟨k, fun bit => ?_⟩
  unfold recordIncrement
  apply List.sum_eq_zero
  intro value member
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
  obtain ⟨mem, cycle⟩ := List.mem_filter.mp hr
  simp [crossingPort, CommittedRecord.writeAt_ofCrossing, link r mem (of_decide_eq_true cycle),
    outside, ofBool]

/-- Separate the two protection equations and sum all writes into the final RAM. -/
private theorem initial {B : OracleBundle} {ports : Read.PortPlan}
    (n : Bytecode.NativeConfiguration a) (b : BitTable a) (rs : List CrossingRow)
    (hooks : Read.PortHooks (readConfig n) B ports) (data : B.Data)
    (writes : ∀ k bit j, Read.portWrites (readConfig n) hooks data k bit j =
      recordIncrement a.widths rs k bit j)
    (link : ∀ j : Fin (2 ^ a.logT), ∃ base, ∀ row ∈ rs, row.2.cycle = j.val → row.2.baseWord = base)
    (h : Initial n hooks b data) :
    OutputsAgree a.widths (fieldTable b) rs n.pub ∧
      ProtectionHolds a.widths (fieldTable b) rs n.pub a.protectedWords := by
  have protect := h.2.2.1
  simp only [Read.ConfiguredProtectionVanishesAfter, Read.combinedProtectionResidual,
    Read.portWriteResidual, Read.twoPart_add_scaled, Read.twoPart_empty] at protect
  have native (bit : Fin 64) (j : Fin (2 ^ a.logT)) :
      Read.protectedResidual (readConfig n) b bit j = 0 := by
    obtain ⟨base, points⟩ := link j
    obtain ⟨k, empty⟩ := untouched a rs j base points
    have zero := (writes k bit j).trans (empty bit)
    have eq := protect k bit j
    rw [zero, mul_zero, add_zero] at eq
    exact eq
  have agree := (Read.configuredOutputs_vanish_initially_iff _ B _ _ _ _).mp h.2.2.2
  refine ⟨?_, native, ?_⟩
  · intro k bit
    have out := agree k bit
    have history : Read.portRamFinal (readConfig n) hooks b data k bit =
        Constraints.Run.Epoch1.ramFinal a.widths (fieldTable b) rs n.pub k bit :=
      congrArg (fun z => Protocol.Tables.ramFinal a.widths (fieldTable b) n.pub k bit + z)
        (Finset.sum_congr rfl fun j _ => writes k bit j)
    rw [history] at out
    exact out
  · intro k bit j
    have eq := protect k bit j
    rw [native bit j, zero_add] at eq
    exact (congrArg (Protocol.Tables.protectedMask a.protectedWords k * ·)
      (writes k bit j).symm).trans eq

end History

open private NativeSlotReturn.finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private CrossingRegistration.read_input from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private CrossingRegistration.checked_step from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter
open private FitCycles.selection from BinaryJoltQed.Piop.Composition.Proofs.Reduction.FitCycles

section Read

variable {f : PlacedHeader} {ht : f.logT = a.logT} {hr : f.logKRam = a.logKRam}
    {hw : f.widths = a.widths}
    (p : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (y : CycleResult p.host p.source.links (Original.placement f a ht hr hw))
    (d : f.Sheets)

/-- The two residuals are independent of the virtual read weights. -/
private theorem same_writes {B : OracleBundle} {ports : Read.PortPlan} (c : Read.ReadConfig)
    (actual fixed : Read.PortHooks c B ports) (b : Read.ReadBits c) (data : B.Data)
    (x : Fin 6 → F128) (z : Fin c.logT → F128) (same : actual.writeTable = fixed.writeTable)
    (carried : Read.ConfiguredProtectionVanishesAfter c actual b data x z ∧
      Read.ConfiguredOutputsVanishAfter c actual b data x) :
    Read.ConfiguredProtectionVanishesAfter c fixed b data x z ∧
      Read.ConfiguredOutputsVanishAfter c fixed b data x := by
  unfold Read.ConfiguredProtectionVanishesAfter Read.ConfiguredOutputsVanishAfter
    Read.combinedProtectionResidual Read.portWriteResidual Read.portOutputResidual
    Read.portRamFinal Read.portWrites at carried ⊢
  rwa [same] at carried

/-- Endpoint weights occur only in the virtual read share of the record hooks. -/
private theorem record_writes {B : OracleBundle} (n : Bytecode.NativeConfiguration a)
    (g : Reduce.Ports.PortGeometry) (src : MemorySources B) :
    (readHooks (geometry := g) n src).writeTable =
      (readHooks (geometry := g) n (⟨src.records, fun _ => (0, 0)⟩ : MemorySources B)).writeTable := by
  simp only [readHooks, Read.Epoch1.recordHooks, Read.Epoch1.hooks]

/-- The carried residuals read only the write table of the hooks. The endpoint
weights may therefore be fixed before any family supplies a response. -/
private theorem at_point
    (occ : occupiedFamilies (portGeometry f) ≠ [])
    (separated : MemoryCarry.Separated p y d)
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (bases : ∀ x, BasePoint f ((Original.placement f a ht hr hw).bit d) x) :
    let src : MemorySources (Original.bundle f) := ⟨p.source.records, fun _ => (0, 0)⟩
    let hooks := readHooks (geometry := portGeometry f) p.program src
    MemoryCarry.Protects p y d (AtPoint p.program hooks ((Original.oracles f a ht).trace d) d
      (p.source.slotPoint y ∘ bitSlot) (p.host.cyclePoint y.after.output)) := by
  intro src hooks
  let goal := AtPoint p.program hooks ((Original.oracles f a ht).trace d) d
    (p.source.slotPoint y ∘ bitSlot) (p.host.cyclePoint y.after.output)
  have recover : ∀ m, CheckedPorts.BeforeCoefficients p.source y m d →
      MemoryCarry.ReadTruth p y d → goal := by
    intro m before truth
    let g := portGeometry f
    let ports := (readPlan g).toPortPlan
    let sources := (Crossings.fromRouter y.after).sources p.source.records
    let actual := readHooks (geometry := g) p.program sources
    let reads := (y.reads p.program).toInput
    let target := slotTarget g y.fields
    have input := CrossingRegistration.read_input (readConfig p.program) (Original.bundle f)
      p.source.trace reads target ports actual d truth
    have carried := ((Read.configuredInputHolds_iff_carried (readConfig p.program)
      (Original.bundle f) p.source.trace ports actual reads (fun _ => target.getD 0) d).mp input).2
    have bc := Composition.Configured.BaseResiduals.bytecode (n := p.program)
      (o := bytecodeOccupancy f) (x := p.source.bytecode y m) (b := p.source.trace d) before.1
    unfold goal
    rw [← Original.trace_eq f a ht hr hw p.source d]
    exact ⟨bc.1, bc.2, same_writes (readConfig p.program) actual hooks (p.source.trace d) d
      reads.p reads.r₃ (record_writes p.program g sources) carried⟩
  have bridge : MemoryCarry.AtReturns p y d True True goal :=
    fun _ _ _ _ _ _ _ _ before _ _ => ⟨trivial, recover _ before⟩
  have cert := MemoryCarry.read_step p y d occ separated valid bases
    (NativeSlotReturn.finish p y d) bridge
  intro h
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec := ⟨(MemoryCarry.moves p).uniform⟩
  exact Checked.weaken (cert h) And.right (fun _ _ ok => ok)

end Read

variable (off : s.placement.integer = none) (aux : Auxiliary) (i : Instance s)
    (d : (Bundle s).Data) (capacity : HasCrossingCapacity i)
    (chunks : ChunksHold i d.2) (slots : SlotCycleHolds i d.2) (lanes : LanesHold i d.2)

section Polynomial

variable (seed : Selections i.frame)
    (q : MvPolynomial (Fin 17 ⊕ Fin (reader i).admitted.logT) F128) (deg : ∀ j, q.degreeOf j ≤ 2)
    (value :
      let p := ResumeCycles.plan off i (RunSlots.routeAt i d.2) seed
      let src : MemorySources (Original.bundle i.frame) := ⟨p.source.records, fun _ => (0, 0)⟩
      let hooks := readHooks (geometry := portGeometry i.frame) (reader i).program src
      (∀ x, BasePoint i.frame ((ResumeCycles.placement i).bit d.2) x) →
      ∀ x z, AtPoint (reader i).program hooks ((ResumeCycles.oracles i).trace d.2) d.2
        (x ∘ bitSlot) z → eval (Sum.elim x z) q = 0)

include capacity chunks lanes slots deg value in
/-- A bad cycle pointer or a failed base test gives a rejection on the same
schedule. Otherwise the read carries the evaluation at the two router points. -/
private theorem resume (xs : Selections i.frame)
    (out : ResumeCycles.Result off i (RunSlots.routeAt i d.2) xs) :
    let route := RunSlots.routeAt i d.2
    let p := ResumeCycles.plan off i route xs
    let stmt := ResumeCycles.statement off i route xs out
    let tail := localTail i
    @Checked (Original.bundle i.frame) .empty Unit tail.spec ⟨tail.uniform⟩
      (ResumeCycles.run off i route xs out) d.2
      (restrictSlots q (p.host.native.view stmt).slotPoint = 0)
      (fun _ _ => True) (CompressedBudget.cycleRate i aux) := by
  intro route p stmt tail
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec := ⟨(MemoryCarry.moves p).uniform⟩
  by_cases valid : BadCycle.Valid (ResumeCycles.placement i) d.2
  case neg =>
    have paid := (CompressedBudget.cycles i aux off tail.uniform).2.1.symm.trans
      (CompressedBudget.projection i aux off p tail.uniform).2
    rw [paid]
    have bad := bad_cycle_staged_original p stmt d.2 valid (OpeningRows.memoryRows i aux)
      (OpeningRows.aligned i aux off route xs)
    exact Checked.weaken (p := tail.spec) bad False.elim (fun _ _ ok => ok)
  let rest := withoutInteger p.source p.absent (Original.access i.frame (reader i).admitted)
  let loss := Ledger.phaseLoss (AdmittedShape.replay i aux).linkGroups
  have first := NativeObligations.cycle_batch_restricts p.source stmt d.2 loss q deg
  refine CrossingRegistration.checked_step (q := (MemoryCarry.moves p).spec) (schedule := tail.spec)
    (p.source.run stmt) p.source.checkedPhases rest (MemoryCarry.follows p)
    (ResumeCycles.follows off i route xs out) d.2
    (err := cycleWeightError p.source (Ledger.nodeError loss))
    (MemoryCarry.cost p) (CompressedBudget.cycleRate i aux)
    (fun _ => CompressedBudget.staged i aux off route xs) first ?_
  intro tr result _
  have kept : result.2.2 = d.2 := CrossingRegistration.cycle_data p.source stmt d.2 tr
  rw [kept]
  let y := result.2.1
  by_cases bases : ∀ x, BasePoint i.frame ((ResumeCycles.placement i).bit d.2) x
  case neg =>
    have failed := GuardBases.checked_bases p.source y p.absent d.2
    exact Checked.weaken failed (fun all => (bases all).elim) (fun _ _ ok => ok)
  have occ : occupiedFamilies (portGeometry i.frame) ≠ [] := by
    obtain ⟨family, reserved⟩ := capacity
    have mem : family ∈ occupiedFamilies (portGeometry i.frame) :=
      List.mem_filter.mpr ⟨by cases family <;> simp, bne_iff_ne.mpr reserved⟩
    exact List.ne_nil_of_mem mem
  obtain ⟨listed, hot, rows, keys⟩ := inputs i d.2 chunks lanes slots
  have support := MemoryCarry.support_of_keys p d.2 listed occ hot rows (fun f _ _ => keys f)
  have checked := at_point p y d.2 occ (support.2 y) valid bases (MemoryCarry.follows p y)
  exact Checked.weaken checked (value bases _ _) (fun _ _ ok => ok)

include capacity chunks lanes slots deg value in
/-- The chosen polynomial is fixed on the original sheets throughout the exchange. -/
private theorem polynomial : LocalChecked off aux i d (q = 0) := by
  apply localChecked_of_exchange
  refine fun tr _ => ?_
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let route := RunSlots.routeAt i d.2
  let input := OuterBind.forward i ((IndexedOuter.run off i).eval d tr).2.1
  let placement := ResumeCycles.placement i
  let c := RunSlots.closing off i route input
  refine exchange (w := (localTail i).spec) placement (reader i).program d.2 q deg i aux rfl
    (CompressedBudget.cycleRate i aux) (ResumeCycles.stop i) c
    (GroupedSlots.active_of_absent placement c (congrArg Option.isSome off))
    (ResumeCycles.run off i route) capacity ?_
  intro xs out
  have child := resume off aux i d capacity chunks slots lanes seed q deg value xs out
  have point := congrArg (fun v : Router.Cycles.Input (reader i).admitted =>
    restrictSlots q v.slotPoint) (ResumeCycles.input_eq off i route xs out)
  exact Checked.weaken child (fun h => point.symm.trans h) (fun _ _ ok => ok)

end Polynomial

include capacity in
/-- All reserved shapes use the same support argument. The base bound comes
from the masked carry equation before the protection residual is separated. -/
private theorem block : MemoryBlock off aux i d := by
  intro _ hot _ key lane
  obtain ⟨lo⟩ := FitCycles.selection i.frame .load
  obtain ⟨st⟩ := FitCycles.selection i.frame .store
  let seed : Selections i.frame := ⟨lo, st⟩
  let r := reader i
  let p := ResumeCycles.plan off i (RunSlots.routeAt i d.2) seed
  let B := (ResumeCycles.oracles i).trace d.2
  let src : MemorySources (Original.bundle i.frame) := ⟨p.source.records, fun _ => (0, 0)⟩
  let hooks := readHooks (geometry := portGeometry i.frame) r.program src
  by_cases bases : ∀ x, BasePoint i.frame ((ResumeCycles.placement i).bit d.2) x
  case neg =>
    refine LocalChecked.mono off aux i d ?_ (polynomial off aux i d capacity hot key lane seed 1
      (fun _ => by simp) (fun all => (bases all).elim))
    exact fun zero => (one_ne_zero zero).elim
  have bound (f : Family) (g : ℕ) (live : g < (i.frame.decodeTable d.2 f).census.live) :
      ((i.frame.decodeTable d.2 f).row g).baseWord + 1 < 2 ^ r.admitted.logKRam := by
    have h := (bases 0).two_word_bound (f := f) g live
    change (i.frame.decodeRow ((ResumeCycles.placement i).witness d.2) f g).baseWord + 1 <
      2 ^ i.frame.logKRam at h
    rw [Original.witness_eq i.frame r.admitted r.time r.ram r.widths d.2, r.ram] at h
    exact h
  obtain ⟨q, deg, zero, value⟩ := Composition.Configured.BaseResiduals.test r.program hooks B d.2
  refine LocalChecked.mono off aux i d ?_ (polynomial off aux i d capacity hot key lane seed q
    (fun j => (deg j).trans one_le_two) (fun _ => value))
  intro vanish
  have writes := increments p d.2
  rw [Original.native_rows p d.2] at writes
  let tables := i.frame.decodeTable d.2
  let rows := (tables .load).live ++ (tables .store).live
  have io := initial r.program B rows hooks d.2 writes (linked i d.2 hot lane key bound)
    (zero.mp vanish)
  rw [r.protection] at io
  have move (t : ℕ) (w : Protocol.Layout.ChunkWidths)
      (P : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq P (selectedRows i)) :
      let bits := fun (j : Fin (2 ^ t)) c =>
        (ofBool (d.2 ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j) c) : F128)
      OutputsAgree w bits rows P ∧ ProtectionHolds w bits rows P i.base.protectedWords →
      (∀ f, ∀ g < (tables f).census.live, ((tables f).row g).baseWord + 1 < 2 ^ logKRam w) →
      MemoryHolds i d.2 := by
    subst t w
    obtain rfl := eq_of_heq hp
    exact fun h b => ⟨h.1, h.2, b⟩
  have pub : HEq (selectedRows i) i.base.pub :=
    cast_heq (congrArg₂ PublicRows i.selectedLayout.2.2.1.symm i.selectedLayout.2.2.2.symm) _
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm) io bound

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations.MemoryProof
