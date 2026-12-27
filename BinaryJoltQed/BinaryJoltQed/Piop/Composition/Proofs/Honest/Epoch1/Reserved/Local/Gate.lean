import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Rows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-!
# Disjointness of crossing reads and the native increment

On every live row the reconstructed record agrees with the lowered instruction
and both address digits. A split store therefore has zero native increment.
This is a pointwise statement, independent of the port draws and read weights.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalGate

open Interactive Verifier Verifier.Transcript
open Protocol (ChunksOneHot EntryPc)
open Protocol.Tables (OneHot PublicRows logKRam logKBytecode)
open Constraints.Run (ListsProgram)
open Constraints.Run.Epoch1 (CrossingRow StraddleRecordsHold laneWitness reconstruct records)
open Router.Cycles (ConfiguredOracles)
open Integer.Bridge (JoinHost)
open Reduce.Cycles (TableView)
open Reduce.Ports (occupiedFamilies)
open Memory.Read (PortReadsDisjoint readFieldTable)
open Memory.Read.Epoch1 (readShare readTable_toPortPlan)
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration CrossingRegistration.IntegerHost
open private CrossingRegistration.native_gate CrossingRegistration.reservation_enabled from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation
open private CrossingRegistration.reader_mem from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private LocalRows.projected LocalRows.transported from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Rows

section Selection

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- The selected bytecode lists the source program at the reader's base address. -/
private theorem listed (committed : Committed i d) {a : Admitted}
    (n : Memory.Bytecode.NativeConfiguration a) (admitted : a = (reader i).admitted)
    (program : HEq n (reader i).program) :
    ListsProgram n.configuration i.source a.lowestAddress.toBitVec n.pub ∧
      n.configuration.InScope = true := by
  subst a
  rw [eq_of_heq program, (reader i).config, (reader i).low]
  obtain ⟨pub, low, _⟩ := Constraints.Run.Epoch1.selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have address : (window i).lowestAddress = i.base.lowestAddress.toBitVec := low
  have move (w : Protocol.Layout.ChunkWidths) (p : PublicRows (logKRam w) (logKBytecode w))
      (hw : w = i.frame.widths) (hp : HEq p (rows i)) :
      ListsProgram s.configuration i.source i.base.lowestAddress.toBitVec p := by
    subst w
    rw [eq_of_heq hp, ← address]
    exact committed.execution.valid.lists
  exact ⟨move _ _ (reader i).widths.symm ((reader i).pub.trans pub.symm), i.scope⟩

/-- The lane equations hold on the actual Boolean sheet and the placed history. -/
private theorem facts (k : PackedInput.Input i)
    (x : (SparseReport.selected k.u k.v k.a).bundle.Data)
    (committed : Committed i d) (joint : PublicVerifier.JointAt k x d.2) :
    let b := k.host.bridge
    let a := b.admitted
    let n := b.bytecode
    let sheet := Placed.trace k.host.placed x
    let history := Placed.rows k.host.placed x
    EntryPc a.widths (fieldTable sheet) n.pub ∧ ChunksOneHot a.widths (fieldTable sheet) ∧
    ∀ j, Lane.Holds (laneWitness history sheet a.widths n.pub n.configuration
      a.lowestAddress.toBitVec j) := by
  intro b a n sheet history
  obtain ⟨trace, scan⟩ := LocalRows.projected i d k x joint
  obtain ⟨valid, _, updates, eqs⟩ := LocalRows.transported i d committed n sheet history
    k.selected.admitted k.selected.bytecode trace scan
  refine ⟨eqs.entryPc, eqs.chunksOneHot, ?_⟩
  obtain ⟨bits, embed, lanes⟩ := (Constraints.Run.Epoch1.laneRowsHold_iff sheet a.widths
    n.pub history valid updates n.configuration (fieldTable sheet) a.lowestAddress.toBitVec).mpr
    eqs.laneRows
  have same : bits = sheet := Constraints.Run.embedded_unique embed (fun _ _ => rfl)
  subst bits
  exact lanes

end Selection

variable {a : Admitted}

/-- The three address and kind equalities of the reconstructed record give
the hypotheses of the native store gate. -/
private theorem disjoint_at (n : Memory.Bytecode.NativeConfiguration a) (sheet : BitTable a)
    (rows : List CrossingRow) {prog : Rv64i.Program}
    (program : ListsProgram n.configuration prog a.lowestAddress.toBitVec n.pub)
    (lines : n.configuration.ZicclsmLines)
    (valid : StraddleRecordsHold n.configuration a.widths (fieldTable sheet) rows n.pub)
    (hot : ChunksOneHot a.widths (fieldTable sheet))
    (j : Fin (2 ^ a.logT)) (bit : Fin 64)
    (lane : Lane.Holds (laneWitness rows sheet a.widths n.pub n.configuration
      a.lowestAddress.toBitVec j))
    (row : CrossingRow) (mem : row ∈ rows) (time : row.2.cycle = j.val) :
    Protocol.Tables.store a.widths (readFieldTable sheet) n.pub j *
      Protocol.Tables.incTable (readFieldTable sheet) bit j = 0 := by
  obtain ⟨straddling, _, bits, embed, _, cycle⟩ := valid
  have same : bits = sheet := Constraints.Run.embedded_unique embed (fun _ _ => rfl)
  subst bits
  obtain ⟨r, hr, whenAt, kind, base, offset⟩ :
      ∃ r, reconstruct sheet a.widths n.pub rows row = some r ∧
        r.cycle = row.2.cycle ∧ r.kind = row.1.kind ∧
          r.baseWord = row.2.baseWord ∧ r.offset = row.1.offset := by
    rw [reconstruct, dite_eq_left (straddling row mem)]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have present : r ∈ records sheet a.widths n.pub rows :=
    List.mem_filterMap.mpr ⟨row, mem, hr⟩
  have agree := (cycle j).agrees r
    (List.mem_filter.mpr ⟨present, beq_iff_eq.mpr (whenAt.trans time)⟩)
  have chunks := Constraints.Run.hot_of_embed sheet a.widths (fun _ _ => rfl) hot
  refine CrossingRegistration.native_gate n sheet rows program lines j
    (fun c hc => chunks j c (by simp [Protocol.Layout.constraintChunks, hc])) lane
    (word := row.2.baseWord) ?_ (straddling row mem) bit
  exact ⟨agree.kind.trans (congrArg some kind), base.symm.trans agree.baseWord,
    offset.symm.trans agree.offset⟩

/-- A live row of one family's table is one of the placed crossing rows. -/
private theorem table_row {o : ConfiguredOracles a} {v : TableView a o.bundle} {p : Placement v}
    (d : o.bundle.Data) (family : Straddle.Family) {row : CrossingRow}
    (h : row ∈ (Placed.table p d family).live) : row ∈ Placed.rows p d := by
  cases family
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-- An occupied reader family enables the Zicclsm lines of the source configuration. -/
private theorem source_lines {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (source : CycleSource host p)
    (scope : source.native.configuration.InScope = true) {f : Straddle.Family}
    (mem : f ∈ occupiedFamilies (portGeometry p.frame)) :
    source.native.configuration.ZicclsmLines := by
  refine ⟨?_, Router.Slots.Routing.no_expansion _ scope⟩
  rw [source.configuration]
  exact CrossingRegistration.reservation_enabled p.frame f mem

/-- Every record of a live family table lies at a cycle where the store increment vanishes. -/
private theorem family_support {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (source : CycleSource host p)
    (d : o.bundle.Data) {prog : Rv64i.Program}
    (program : ListsProgram source.native.configuration prog a.lowestAddress.toBitVec
      source.native.pub) (lines : source.native.configuration.ZicclsmLines)
    (valid : StraddleRecordsHold source.native.configuration a.widths (fieldTable (source.trace d))
      (Placed.rows p d) source.native.pub)
    (hot : ChunksOneHot a.widths (fieldTable (source.trace d)))
    (lanes : ∀ j, Lane.Holds (laneWitness (Placed.rows p d) (source.trace d) a.widths
      source.native.pub source.native.configuration a.lowestAddress.toBitVec j))
    (f : Straddle.Family) (bit : Fin 64) (j : Fin (2 ^ a.logT)) :
    ∀ r ∈ (Placed.table p d f).live.map (fun e => Ports.Epoch1.ofCrossing e.1 e.2),
      r.cycle = j.val →
      Protocol.Tables.store a.widths (readFieldTable (source.trace d)) source.native.pub j *
        Protocol.Tables.incTable (readFieldTable (source.trace d)) bit j = 0 := by
  intro r hr time
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp hr
  exact disjoint_at source.native (source.trace d) (Placed.rows p d) program lines valid
    hot j bit (lanes j) row (table_row d f member) time

/-- The read hook of the reserved records is the read share of the family's records. -/
private theorem hook_share {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (source : CycleSource host p)
    (y : CycleResult host source.links p) (d : o.bundle.Data)
    (accessor : Fin (Memory.Read.accessorCount (readPlan (portGeometry p.frame)).toPortPlan))
    (k : Fin (2 ^ (readConfig source.native).logKRam))
    (j : Fin (2 ^ (readConfig source.native).logT)) :
    (readHooks (geometry := portGeometry p.frame) source.native
        ((Crossings.fromRouter y.after).sources source.records)).virtualRead accessor d k j =
      readShare (source.records (readerFamily (portGeometry p.frame) accessor) d)
        (((Crossings.fromRouter y.after).sources source.records).reads
          (readerFamily (portGeometry p.frame) accessor) d).memoryWeight k.val j.val := by
  simp only [readHooks, Memory.Read.Epoch1.recordHooks, Memory.Read.Epoch1.hooks,
    MemorySources.reads, Crossings.sources, Memory.Read.Epoch1.crossingReads]

/-- Every summand of a port read is supported on a live crossing cycle. -/
private theorem separate {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (source : CycleSource host p)
    (y : CycleResult host source.links p) (d : o.bundle.Data) {prog : Rv64i.Program}
    (program : ListsProgram source.native.configuration prog a.lowestAddress.toBitVec
      source.native.pub) (scope : source.native.configuration.InScope = true)
    (valid : StraddleRecordsHold source.native.configuration a.widths (fieldTable (source.trace d))
      (Placed.rows p d) source.native.pub)
    (hot : ChunksOneHot a.widths (fieldTable (source.trace d)))
    (lanes : ∀ j, Lane.Holds (laneWitness (Placed.rows p d) (source.trace d) a.widths
      source.native.pub source.native.configuration a.lowestAddress.toBitVec j)) :
    PortReadsDisjoint (readConfig source.native)
      (readHooks (geometry := portGeometry p.frame) source.native
        ((Crossings.fromRouter y.after).sources source.records)) (source.trace d) d := by
  let g := portGeometry p.frame
  intro draws accessor k bit j
  rw [readTable_toPortPlan (readPlan g), mul_assoc, hook_share source y d accessor k j]
  let f := readerFamily g accessor
  have lines := source_lines source scope (CrossingRegistration.reader_mem g accessor)
  refine mul_eq_zero_of_right _ (CrossingRegistration.share_separated _ _ k.val j.val _ ?_)
  intro r hr time
  change r ∈ (Placed.table p d f).live.map (fun e => Ports.Epoch1.ofCrossing e.1 e.2) at hr
  exact family_support source d program lines valid hot lanes f bit j r hr time

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalGate
