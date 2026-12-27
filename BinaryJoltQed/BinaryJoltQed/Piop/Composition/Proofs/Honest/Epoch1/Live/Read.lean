import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.CycleReturns
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Store
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.VacantReadInput
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedBind
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-!
# The honest memory read with active crossing records

The memory read batch starts from the four native read claims of the cycle opening
and the bridge target of the slot return. It then draws the protection coefficient
$\gamma_p$, together with the writer address and the fold when the plan needs them.
The configured input `MachineTail.InputAt` is what the batch needs to accept for
every draw. This module splits that input into three honest facts.

* The read claims: the register and RAM claims equal the tables at $(p, r_3)$. Port
  reads see no native increment. The folded virtual reads equal the bridge target.
* The protection draw: the combined protection residual is zero at every word. So
  $\gamma_p$ multiplies zero, and the read passes for every protection coefficient.
* The public outputs: the final RAM with the port writes agrees with the public output.

## Main results

* `reads`, `protection`, `outputs`: the three facts above.
* `inputAt`: the configured input of the memory read batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.LiveRead

open Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed)
open CrossingRegistration
open Memory.Read
open MachineTail (hooksAt FourOpenings InputAt)
open UnreservedVerifier (Route)

variable {s : Shape} (off : s.placement.integer = none) (i : Instance s) (route : Route)
    (xs : Selections i.frame) (out : ResumeCycles.Result off i route xs) (d : (Bundle s).Data)

section Execution

open Commitment (reader)
open Constraints.Run (ProtectionHolds OutputsAgree store_digit read_inc)
open Constraints.Run.Epoch1 (CrossingRow crossingPort selectedRowsOfFrame)
open Protocol.Layout (ChunkWidths)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Rv64i (StraddleRecord)
open private Machine.Run.Replay.outputs from BinaryJoltQed.Machine.Run.Proofs.Complete
open private Machine.Run.AlignedEncoding.cycle Machine.Run.AlignedEncoding.hot
  Machine.Run.AlignedEncoding.outputs from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Base.EncodingReplay
open private CrossingRegistration.packed_hot from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedReads
open private Constraints.Run.Epoch1.crossingPort_writeAt from
  BinaryJoltQed.Piop.Ports.Proofs.Run.Scan

/-- Projection preserves the sum of increments, including repeated writes at one cycle. -/
private theorem increments {T : ℕ} (w : ChunkWidths) (rs : List StraddleRecord)
    (history : List CrossingRow)
    (perm : history.Perm (rs.map fun x =>
      (x.pair, Straddle.project (if x.kind.isStore then .store else .load) x)))
    (k : Fin (2 ^ logKRam w)) (i : Fin 64) (j : Fin T) :
    Constraints.Run.Epoch1.recordIncrement (R := F128) w history k i j =
      Constraints.Run.recordIncrement w rs k i j := by
  let place := fun x : StraddleRecord =>
    (x.pair, Straddle.project (if x.kind.isStore then .store else .load) x)
  have write (x : StraddleRecord) : (crossingPort (place x)).writeAt k.val = x.delta k := by
    refine Constraints.Run.Epoch1.crossingPort_writeAt (place x) x rfl rfl ?_ k
    intro store
    change x.kind.isStore = true at store
    simp [place, store, Straddle.project]
  change history.Perm (rs.map place) at perm
  unfold Constraints.Run.Epoch1.recordIncrement Constraints.Run.recordIncrement
  refine (((perm.filter (fun row => decide (row.2.cycle = j.val))).map
    (fun row => (ofBool (((crossingPort row).writeAt k.val).getLsbD i.val) : F128))).sum_eq).trans ?_
  rw [List.filter_map, List.map_map]
  have time (x : StraddleRecord) : (place x).2.cycle = x.cycle := rfl
  simp only [Function.comp_def, time, write, StraddleRecord.recordsAt, ← Bool.beq_eq_decide_eq]

/-- At a crossing cycle the native store gate or the increment vanishes. -/
private theorem exclusive {t : ℕ} {w : ChunkWidths} {pub : PublicRows (logKRam w) (logKBytecode w)}
    {cfg : Bytecode.Configuration} {prog : Rv64i.Program} {win : Rv64i.Window (2 ^ logKRam w)}
    {panic : Bool} {final : Rv64i.State (2 ^ logKRam w)}
    {B : Fin (2 ^ t) → Fin 256 → Bool} {rs : List StraddleRecord}
    (prem : Constraints.Run.HonestPremises (logT := t) cfg w pub prog win panic final)
    (j : Fin (2 ^ t))
    (cycle : ∃ σ τ op bc base parts k,
      Machine.Run.Replay.Cycle cfg w pub prog win B rs j σ τ op bc base parts k)
    (x : StraddleRecord) (mem : x ∈ rs) (time : x.cycle = j.val) (bit : Fin 64) :
    let b := fun l c => (ofBool (B l c) : F128)
    Protocol.Tables.store w b pub j * Protocol.Tables.incTable b bit j = 0 := by
  obtain ⟨_, _, _, bc, _, parts, k, c⟩ := cycle
  have hot := Run.committedRow_oneHot w prem.admissible k.val parts
  obtain ⟨_, read⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := ZMod 2) w B j
    (fun d hd => by rw [c.row]; exact hot d (by simp [Protocol.Layout.constraintChunks, hd]))
  have addr : Protocol.Layout.bytecodeIndex w (B j) = k.val := by
    rw [c.row, Run.bytecodeIndex_committedRow w prem.admissible _ _ k.isLt]
  have fetch (f : Fin (2 ^ logKBytecode w) → ZMod 2) :
      Protocol.Tables.fetch w (Protocol.boolTable B) f j = f k :=
    (read f).trans (congrArg f (Fin.ext addr))
  have present : x ∈ StraddleRecord.recordsAt rs j.val :=
    List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr time⟩
  dsimp only
  rw [Protocol.Tables.embed_eq_mapTable, Protocol.Tables.store_map, Protocol.Tables.incTable_map,
    Protocol.Tables.store, fetch, c.stored.store, store_digit, read_inc c.row]
  rcases c.exclusive with empty | load | idle
  · simp [empty] at present
  · simp [load, ofBool]
  · simp [idle, Protocol.Tables.wordBit, ofBool]

/-- Replay on sheet zero, reindexed to the admitted trace and the decoded history. -/
private theorem reader_facts (committed : Committed i d) :
    let r := reader i
    let B := MachineRows.nativeTrace i d
    let b := MachineRows.bits i d
    let history := MachineRows.history i d
    Machine.Run.Hot r.admitted.widths B ∧
    Constraints.Run.Epoch1.ProtectionHolds r.admitted.widths b history r.program.pub
      r.admitted.protectedWords ∧
    Constraints.Run.Epoch1.OutputsAgree r.admitted.widths b history r.program.pub ∧
    ∀ j : Fin (2 ^ r.admitted.logT), ∀ row ∈ history, row.2.cycle = j.val → ∀ bit,
      Protocol.Tables.store r.admitted.widths b r.program.pub j *
        Protocol.Tables.incTable b bit j = 0 := by
  intro r B b history
  obtain ⟨tab, rs, ms, enc, _, _, _, proj, bundle, _⟩ := committed.encoding
  obtain ⟨_, prem⟩ := committed.execution.finalState
  have normal := MachineProof.noExpansion (cfg := s.configuration) i.scope
  let raw := fun j c => (ofBool (tab j c) : F128)
  have replay : Machine.Run.Hot i.frame.widths tab ∧
      ProtectionHolds i.frame.widths raw rs (rows i) i.base.protectedWords ∧
      OutputsAgree i.frame.widths raw rs (rows i) ∧
      ∀ j : Fin (2 ^ s.logT), ∃ σ τ op bc base parts k,
        Machine.Run.Replay.Cycle s.configuration i.frame.widths (rows i) i.source (window i)
          tab rs j σ τ op bc base parts k := by
    cases enabled : s.configuration.zicclsm with
    | true =>
      have lines : s.configuration.ZicclsmLines := ⟨enabled, normal⟩
      exact ⟨Machine.Run.Replay.hot lines prem enc.toHonestEncoding,
        Machine.Run.Replay.protection lines prem enc.toHonestEncoding F128 _
          committed.execution.keeps,
        Machine.Run.Replay.outputs lines prem enc.toHonestEncoding F128,
        Machine.Run.Replay.cycle lines prem enc.toHonestEncoding⟩
    | false =>
      have lines : s.configuration.BaseLines ∧ i.source.Aligned :=
        ⟨⟨enabled, normal⟩, committed.execution.valid.programAligned⟩
      exact ⟨Machine.Run.AlignedEncoding.hot lines prem enc.toHonestEncoding,
        Machine.Run.AlignedEncoding.protection lines prem enc.toHonestEncoding F128 _
          committed.execution.keeps,
        Machine.Run.AlignedEncoding.outputs lines prem enc.toHonestEncoding F128,
        Machine.Run.AlignedEncoding.cycle lines prem enc.toHonestEncoding⟩
  let facts := fun (t : ℕ) (w : ChunkWidths) (pub : PublicRows (logKRam w) (logKBytecode w))
      (table : Fin (2 ^ t) → Fin 256 → Bool) =>
    let bits := fun j c => (ofBool (table j c) : F128)
    Machine.Run.Hot w table ∧
    Constraints.Run.Epoch1.ProtectionHolds w bits history pub i.base.protectedWords ∧
    Constraints.Run.Epoch1.OutputsAgree w bits history pub ∧
    ∀ j : Fin (2 ^ t), ∀ row ∈ history, row.2.cycle = j.val → ∀ bit,
      Protocol.Tables.store w bits pub j * Protocol.Tables.incTable bits bit j = 0
  have perm : history.Perm (rs.map fun x =>
      (x.pair, Straddle.project (if x.kind.isStore then .store else .load) x)) := bundle.2.history
  have packed : facts s.logT i.frame.widths (rows i) (d.2 ⟨0, Nat.two_pow_pos _⟩) := by
    have same : Constraints.Run.NativeAgree i.frame.widths (d.2 ⟨0, Nat.two_pow_pos _⟩) tab :=
      proj.native
    have reads := same.reads F128
    have inc := increments (T := 2 ^ s.logT) i.frame.widths rs history perm
    refine ⟨CrossingRegistration.packed_hot same replay.1, ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold Protocol.ProtectedStoresKeep Protocol.Tables.store
      rw [reads.ramEq, reads.incEq, reads.fetchEq]
      exact replay.2.1.1
    · intro k z j
      rw [inc]
      exact replay.2.1.2 k z j
    · unfold Constraints.Run.Epoch1.OutputsAgree Constraints.Run.Epoch1.ramFinal
        Protocol.Tables.ramFinal Protocol.Tables.store
      simp only [reads.ramEq, reads.incEq, reads.fetchEq, inc]
      exact replay.2.2.1
    · intro j row mem time bit
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
      unfold Protocol.Tables.store
      rw [reads.fetchEq, reads.incEq]
      exact exclusive prem j (replay.2.2.2 j) x hx time bit
  obtain ⟨pub, _⟩ := selectedRowsOfFrame i.frame i.base i.source i.sourceProgram
    rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have move (t : ℕ) (w : ChunkWidths) (p : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq p (rows i)) :
      facts t w p (fun j => d.2 ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j)) := by
    subst t w
    obtain rfl := eq_of_heq hp
    exact packed
  have trace : B = (Original.oracles i.frame r.admitted r.time).trace d.2 :=
    (r.physical d.2).2.2.2.1
  rw [r.protection]
  change facts r.admitted.logT r.admitted.widths r.program.pub B
  rw [trace]
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm)

end Execution

section Access

open Interactive Verifier Router.Cycles
open Router.Slots.Virtual
open Reduce.Ports (occupiedFamilies PortGeometry)
open Reduce.Ports.Epoch1 (liveRecords_bounds)
open VirtualOperands (ExitShape routedSum)
open Memory.Read.Epoch1
open Ports.Epoch1 (portWrite CommittedRecord)
open Constraints.Run.Epoch1 (crossingPort scanWord)
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list
  CrossingRegistration.reader_mem CrossingRegistration.scan_matches CrossingRegistration.ram_sum
  CrossingRegistration.slot_projection CrossingRegistration.slot_alpha CrossingRegistration.occupied_exit
  from BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private CrossingRegistration.occupied_gathers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedBind
open private CrossingRegistration.field_at from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.TransportedMemory
open private Native.honest_parts Native.prefix_present from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeJoin
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records
open private read_residuals from BinaryJoltQed.Piop.Composition.Proofs.Honest.ReadInput

variable {a : Admitted} {o : ConfiguredOracles a} {view : Reduce.Cycles.TableView a o.bundle}
    {p : Placement view} (plan : Native o p) (y : CycleResult plan.host plan.source.links p)
    (data : o.bundle.Data)

/-- The writer list consists of the store table. Load records add zero to the history. -/
private theorem writes (k : Fin (2 ^ a.logKRam)) (i : Fin 64) (j : Fin (2 ^ a.logT)) :
    portWrites (readConfig plan.program) (hooksAt plan y) data k i j =
      Constraints.Run.Epoch1.recordIncrement (R := F128) a.widths (plan.rows data) k i j := by
  let s := (Crossings.fromRouter y.after).sources plan.source.records
  let g := portGeometry p.frame
  have writers : allWrites (fun (_ : Fin (writerCount (readPlan g).toPortPlan))
      input => s.records .store input) data = plan.source.records .store data := by
    rw [allWrites]
    apply CrossingRegistration.writer_list g (plan.source.records .store data)
    intro absent
    have noRanks : p.frame.ranks .store = 0 := by
      simpa [g, portGeometry] using absent
    have empty := p.frame.census_live_le_ranks .store
    rw [noRanks] at empty
    apply List.eq_nil_of_length_eq_zero
    rw [plan.source.records_eq data, Reduce.Ports.Epoch1.live_length]
    exact Nat.eq_zero_of_le_zero empty
  have update (l w : ℕ) :
      portWrite ((plan.rows data).map crossingPort) l w =
        portWrite (plan.source.records .store data) l w := by
    rw [Native.rows, List.map_append]
    refine CrossingRegistration.ignore_loads _ _ _ _ ?_
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rank, _, found⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp found
    have loads : ∀ pair ∈ Straddle.Family.load.pairs, pair.kind.isStore = false := by decide
    rw [crossingPort, CommittedRecord.writeAt_ofCrossing]
    simp [loads (Straddle.Family.load.pair flag) (List.get_mem _ _)]
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  refine (portWrites_recordHooks (config := readConfig plan.program) (oracle := o.bundle)
    CharTwo.add_self_eq_zero (readPlan g) (fun l input => s.reads (readerFamily g l) input)
    (fun _ input => s.records .store input) data k i j).trans ?_
  rw [writers, Constraints.Run.Epoch1.recordIncrement_eq, Constraints.Run.Epoch1.recordDelta, update]
  rfl

/-- The read hook of the live records is the read share of the family's records. -/
private theorem hook_share
    (accessor : Fin (accessorCount (readPlan (portGeometry p.frame)).toPortPlan))
    (k : Fin (2 ^ (readConfig plan.program).logKRam))
    (j : Fin (2 ^ (readConfig plan.program).logT)) :
    (hooksAt plan y).virtualRead accessor data k j =
      readShare (plan.source.records (readerFamily (portGeometry p.frame) accessor) data)
        (((Crossings.fromRouter y.after).sources plan.source.records).reads
          (readerFamily (portGeometry p.frame) accessor) data).memoryWeight k.val j.val := by
  simp only [hooksAt, readHooks, Memory.Read.Epoch1.recordHooks, Memory.Read.Epoch1.hooks,
    MemorySources.reads, Crossings.sources, Memory.Read.Epoch1.crossingReads]

private theorem separated
    (gate : ∀ j : Fin (2 ^ a.logT), ∀ row ∈ plan.rows data, row.2.cycle = j.val → ∀ bit,
      Protocol.Tables.store a.widths (fieldTable (plan.trace data)) plan.program.pub j *
        Protocol.Tables.incTable (fieldTable (plan.trace data)) bit j = 0) :
    PortReadsDisjoint (readConfig plan.program) (hooksAt plan y) (plan.trace data) data := by
  let g := portGeometry p.frame
  intro draws accessor k bit j
  rw [readTable_toPortPlan (readPlan g), mul_assoc, hook_share plan y data accessor k j]
  let f := readerFamily g accessor
  refine mul_eq_zero_of_right _ (CrossingRegistration.share_separated _ _ k.val j.val _ ?_)
  intro r hr time
  change r ∈ (plan.tables data f).table.live.map crossingPort at hr
  obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hr
  refine gate j row ?_ time bit
  unfold Native.rows
  have both (family : Straddle.Family) (h : row ∈ (plan.tables data family).table.live) :
      row ∈ (plan.tables data .load).table.live ++ (plan.tables data .store).table.live := by
    cases family with
    | load => exact List.mem_append_left _ h
    | store => exact List.mem_append_right _ h
  exact both f mem

/-- An occupied slot exit carries its single routed memory sum in field zero. -/
private theorem target_field {exit : ExitShape} (g : PortGeometry)
    (single : memoryExitShape g = ExitShape.slots 0 true) (shape : exit = memoryExitShape g)
    (fields : Fin (memoryExitShape g).fieldCount → F128) (port : Fin exit.fieldCount → F128)
    (same : ∀ i, fields i = port (Fin.cast (congrArg ExitShape.fieldCount shape.symm) i))
    (parts : List (VirtualOperands.Route × F128))
    (sent : port = fun i => (VirtualOperands.honestExit exit parts).fields.getD i.val 0) :
    (slotTarget g fields).getD 0 = routedSum parts .memory := by
  subst exit
  have eq : fields = port := funext same
  rw [eq, sent]
  unfold slotTarget
  rw [single]
  rfl

private theorem target
    (placed : ∀ c ∈ plan.host.registered.crossings, c.ramSources = Placed.ram p plan.program)
    (honest : (plan.host.slots y.after.output.linked.statement, data) ∈
      configuredHonestOutputLanguage plan.source.routing plan.host.exit plan.host.registered.gathers)
    (split : plan.host.registered.splits (plan.host.slots y.after.output.linked.statement) = true)
    (index : Fin (memoryReads (readPlan (portGeometry p.frame)).toPortPlan)) :
    let g := portGeometry p.frame
    let src := (Crossings.fromRouter y.after).sources plan.source.records
    let ram := scanWord (plan.trace data) a.widths (plan.rows data) plan.program.pub
    (slotTarget g y.fields).getD 0 = virtualTarget ram (y.reads plan.program).toInput.p
      (List.ofFn fun i => src.reads (readerFamily g i) data) := by
  intro g src ram
  have occupied : occupiedFamilies g ≠ [] := by
    intro empty
    change Fin (memoryReads (readPlan g).toPortPlan) at index
    rw [readPlan, empty, List.map_nil] at index
    exact Fin.elim0 index
  have present : plan.host.registered.crossings ≠ [] := by
    have order : plan.host.registered.crossings.map (·.family) = occupiedFamilies g := plan.layout.1
    exact fun nil => occupied (by rw [← order, nil, List.map_nil])
  obtain ⟨v, pre⟩ := Native.prefix_present (exit := plan.host.exit) plan.host.registered.gathers
    (plan.host.slots y.after.output.linked.statement) (CrossingRegistration.occupied_gathers plan occupied)
  have sent := ((Native.honest_parts (exit := plan.host.exit) plan.source.routing
    plan.host.registered.gathers _ data honest).2 v pre).2.2
  have actual : plan.host.registered.split v.pending v.portExit =
      some (plan.host.joined y.after.output.linked.statement) := by
    unfold Join.Registered.splits at split
    rw [pre] at split
    obtain ⟨joined, hj⟩ := Option.isSome_iff_exists.mp
      (show (plan.host.registered.ofOutput v).isSome = true from split)
    change plan.host.registered.ofOutput v = some (plan.host.joined _)
    rw [Integer.Bridge.JoinHost.joined, Join.Registered.joinedOf, pre]
    simp [hj]
  have projection := (CrossingRegistration.slot_projection _ _ _ pre).2
  have slots : plan.host.native.batch.outputSlotPoint (plan.host.nativeOut y.after.output) =
      v.claims.slotPoint :=
    congrArg (fun s : Router.Slots.Output ⟨a.logT⟩ => s.claims.slotPoint) projection
  have point : plan.host.bitPoint y.after.output = v.prefixPoint := by
    rw [Integer.Bridge.JoinHost.bitPoint, slots]
    funext b
    exact dite_eq_left (show b.val < 17 from lt_trans b.isLt (by decide : 6 < 17))
  have bit : (y.reads plan.program).toInput.p = v.prefixPoint :=
    congrArg (fun r : Fin 17 → F128 => fun b : Fin 6 => r (Router.Slots.bitSlot b)) slots
  have scale := CrossingRegistration.slot_alpha plan _ v present actual
  have shape : plan.host.exit = memoryExitShape g :=
    (congrArg Join.Families.exitShape y.families).trans (cycleFamilies_exit _ _)
  rw [bit]
  refine Eq.trans (target_field g (CrossingRegistration.occupied_exit g occupied).2 shape
    y.fields v.port ?_ (gatherParts a.logT plan.host.registered.gathers v.alpha v.prefixPoint data)
    sent) (CrossingRegistration.ram_sum plan y data placed _ _ point scale)
  intro i
  dsimp only [CycleResult.fields, Function.comp_apply]
  rewrite [CrossingRegistration.field_at, pre]
  rfl

private theorem folded
    (hot : Machine.Run.Hot a.widths (plan.trace data))
    (dec : CrossingWeight.Decode plan.source data)
    (placed : ∀ c ∈ plan.host.registered.crossings, c.ramSources = Placed.ram p plan.program)
    (honest : (plan.host.slots y.after.output.linked.statement, data) ∈
      configuredHonestOutputLanguage plan.source.routing plan.host.exit plan.host.registered.gathers)
    (split : plan.host.registered.splits (plan.host.slots y.after.output.linked.statement) = true) :
    FoldedReadsHold (readConfig plan.program) (hooksAt plan y) (plan.trace data) data
      (y.reads plan.program).toInput.p (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0) := by
  let g := portGeometry p.frame
  let src := (Crossings.fromRouter y.after).sources plan.source.records
  let reads := fun i (input : o.bundle.Data) => src.reads (readerFamily g i) input
  let writers := fun (_ : Fin (writerCount (readPlan g).toPortPlan))
    (input : o.bundle.Data) => src.records .store input
  have bounds : ∀ i, ∀ r ∈ (reads i data).records,
      r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam) := by
    intro i
    let f := readerFamily g i
    have fm : f ∈ occupiedFamilies g := CrossingRegistration.reader_mem g i
    have occ : g.occupied f = true := (List.mem_filter.mp fm).2
    change ∀ r ∈ plan.source.records f data, r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam)
    rw [plan.source.records_eq, ← p.trace, ← p.ram]
    exact liveRecords_bounds (.ofPlaced p.frame) f
      (Reduce.Ports.Epoch1.placedRows p.frame (p.bit data)) (plan.source.tables data f).table.row
      (y.fits f occ) (dec f fm)
  apply (foldedReadsHold_iff_virtualReadsHold (readPlan g) (hooksAt plan y) (plan.trace data)
    data (y.reads plan.program).toInput.p _).mpr
  exact virtualReadsHold_recordHooks (config := readConfig plan.program) (oracle := o.bundle)
    (readPlan g) reads writers (plan.trace data) data
    (scanWord (plan.trace data) a.widths (plan.rows data) plan.program.pub) _
    (CrossingRegistration.scan_matches plan data src rfl
      (fun j c hc => hot j c (List.mem_append_left _ hc)))
    (fun i r hr => (bounds i r hr).1) (fun i r hr => (bounds i r hr).2)
    _ (target plan y data placed honest split)

private theorem residuals
    (protect : Constraints.Run.Epoch1.ProtectionHolds a.widths (fieldTable (plan.trace data))
      (plan.rows data) plan.program.pub a.protectedWords)
    (output : Constraints.Run.Epoch1.OutputsAgree a.widths (fieldTable (plan.trace data))
      (plan.rows data) plan.program.pub)
    (x : Fin 6 → F128) (r : Fin a.logT → F128) :
    let c := readConfig plan.program
    let h := hooksAt plan y
    (∀ k, combinedProtectionResidual c h (plan.trace data) data x r k = 0) ∧
    (∀ k, portOutputResidual c h (plan.trace data) data x k = 0) := by
  intro c h
  have inc (k : Fin (2 ^ c.logKRam)) (z : Fin 64) (j : Fin (2 ^ c.logT)) :
      portWrites c h data k z j =
        Constraints.Run.Epoch1.recordIncrement a.widths (plan.rows data) k z j :=
    writes plan y data k z j
  refine read_residuals c h (plan.trace data) data x r protect.1 ?_ ?_
  · intro k z j
    rw [inc]
    exact protect.2 k z j
  · intro k z
    simp only [portRamFinal, inc]
    exact output k z

end Access

open private CrossingRegistration.ram_history from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private IdleReadInput.native_values from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.VacantReadInput
open private CrossingRegistration.Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes

/-- **The honest read claims hold at the returned point.** Take any supported cycle
return. Its register and RAM read claims equal the committed tables at $(p, r_3)$. Port
reads see no native increment. The folded virtual reads of the crossing families equal
the bridge target that the slot return sent.

In Lean, `CycleReturns.Returned` says that `y` is the result of the cycle batch on this
play. `FourOpenings` says that its four native cells are the honest openings. The
conclusion is `ConfiguredReadsHold` with memory claim `slotTarget` of the slot fields.

The premise `committed` supplies the honest execution and its crossing records. The
premise `ready` supplies the honest slot return, whose fields give the bridge target.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` -/
theorem reads (committed : Committed i d) (ready : SlotPrefix.Ready off i route d xs out) :
    let plan := ResumeCycles.plan off i route xs
    let stmt := ResumeCycles.statement off i route xs out
    let g := portGeometry i.frame
    ∀ tr y, CycleReturns.Returned plan stmt d.2 tr y → FourOpenings plan y d.2 →
      ConfiguredReadsHold (readConfig plan.program) plan.source.trace (hooksAt plan y)
        (y.reads plan.program).toInput (fun _ => (slotTarget g y.fields).getD 0) d.2 := by
  intro plan stmt g tr y returned four
  obtain ⟨link, _⟩ := CycleReturns.openings plan stmt d.2 tr y returned
  obtain ⟨hot, _, _, gate⟩ := reader_facts i d committed
  obtain ⟨rs1, rs2, rd, old⟩ := IdleReadInput.native_values plan y d.2 four
  have ram : portRamRead (readConfig plan.program) (hooksAt plan y) (plan.trace d.2) d.2 =
      Constraints.Run.Epoch1.ramRead (Commitment.reader i).admitted.widths
        (fieldTable (plan.trace d.2)) (plan.rows d.2) plan.program.pub :=
    CrossingRegistration.ram_history plan d.2
      ((Crossings.fromRouter y.after).sources plan.source.records) rfl
  refine ⟨rs1, rs2, rd, ?_, separated plan y d.2 gate,
    folded plan y d.2 hot (LiveStore.decode off i route xs d committed) ?_ ?_ ?_⟩
  · exact old.trans (congrArg (twoPartValue (y.reads plan.program).toInput.p
      (y.reads plan.program).toInput.r₃) ram.symm)
  · intro c mem
    let src := ResumeCycles.sources i route
    change c ∈ (xs.load.entry src).toList ++ (xs.store.entry src).toList at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, rfl⟩ := CrossingRegistration.Placed.entry_sample xs.load src mem
      rfl
    · obtain ⟨_, _, rfl⟩ := CrossingRegistration.Placed.entry_sample xs.store src mem
      rfl
  · rewrite [link, ResumeCycles.keeps off i route xs out]
    exact ready.handoff.returned.honest
  · rw [link]
    exact ready.split

/-- **Honest protection draw.** At every word and every point $(p, r_3)$, the combined
protection residual is zero. Neither a native store nor a crossing store changes a
protected word. The protection coefficient $\gamma_p$ therefore multiplies zero, and the
honest memory read passes for every value of $\gamma_p$.

In Lean, `combinedProtectionResidual` adds the native protected residual and the
port-write residual at word `k`. The statement holds for every cycle result `y`, since
the port writes come from the committed store records alone.

The premise `committed` supplies the honest execution, its protected words and its
store records.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem protection (committed : Committed i d)
    (y : CycleResult (ResumeCycles.plan off i route xs).host
      (ResumeCycles.plan off i route xs).source.links (ResumeCycles.placement i)) :
    let plan := ResumeCycles.plan off i route xs
    ∀ p r k, combinedProtectionResidual (readConfig plan.program) (hooksAt plan y)
      (plan.source.trace d.2) d.2 p r k = 0 := by
  intro plan p r
  obtain ⟨_, keep, output, _⟩ := reader_facts i d committed
  exact (residuals plan y d.2 keep output p r).1

/-- **The public outputs hold with the crossing stores.** The final RAM includes the port
writes of active crossing stores. At every word and bit point, it agrees with the public
output under the I/O mask.

In Lean, `portOutputResidual` is the output residual over the RAM history with the port
writes. As in `protection`, the statement holds for every cycle result `y`.

The premise `committed` supplies the honest execution and its public outputs.
`crates/binary-jolt-verifier/src/claims/ram/output_check.rs::RamOutputCheckSymbolic::output_expression` -/
theorem outputs (committed : Committed i d)
    (y : CycleResult (ResumeCycles.plan off i route xs).host
      (ResumeCycles.plan off i route xs).source.links (ResumeCycles.placement i)) :
    let plan := ResumeCycles.plan off i route xs
    ∀ p k, portOutputResidual (readConfig plan.program) (hooksAt plan y)
      (plan.source.trace d.2) d.2 p k = 0 := by
  intro plan p
  obtain ⟨_, keep, output, _⟩ := reader_facts i d committed
  exact (residuals plan y d.2 keep output p (fun _ => 0)).2

/-- **The configured input of the memory read holds.** For every supported cycle return
with honest native openings, the memory read batch receives a true input. With
`ReadSupport.complete_withMemory` the batch then accepts for every draw.

In Lean, `InputAt` is membership of the read claims in `configuredInputLanguage`.
`ReadSupport.configured_iff` turns it into `ConfiguredInputHolds`, whose three parts
are `reads`, `protection` and `outputs`.

The premises `committed` and `ready` are those of `reads`. -/
theorem inputAt (committed : Committed i d) (ready : SlotPrefix.Ready off i route d xs out) :
    let plan := ResumeCycles.plan off i route xs
    let stmt := ResumeCycles.statement off i route xs out
    ∀ tr y, CycleReturns.Returned plan stmt d.2 tr y → FourOpenings plan y d.2 →
      InputAt plan y d.2 := by
  intro plan stmt tr y returned four
  let g := portGeometry i.frame
  exact (ReadSupport.configured_iff (readConfig plan.program) _ plan.source.trace
    (y.reads plan.program).toInput (slotTarget g y.fields) (readPlan g).toPortPlan
    (hooksAt plan y) d.2).mpr
    { toConfiguredReadsHold := reads off i route xs out d committed ready tr y returned four
      protectedWrites := protection off i route xs d committed y _ _
      outputs := outputs off i route xs d committed y _ }

end BinaryJoltQed.Piop.Composition.Epoch1.LiveRead
