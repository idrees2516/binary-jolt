import BinaryJoltQed.Constraints.Run.Proofs.Statements.Epoch1
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.SlotPrefix

/-!
# Honest machine facts with active crossing records

The slot prefix needs three facts about the committed sheets. They are the outer
lane equations, one selected bytecode row per cycle, and the crossing record
equations over the decoded history. The idle case read them from an empty
history. Here the history holds the active load and store records in rank order.
Each fact is stated for every committed input of a shape without an M reservation.

## Main results

* `lanes`: the lane residual of the outer witness vanishes at every row and cycle.
* `bytecodeRow`: every cycle selects one bytecode row.
* `straddleRecords`: the decoded crossing history satisfies the epoch-1 record equations.
* `keyFacts`: the key comparison premise of the slot prefix, from the last two.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.LiveMachine

open Verifier.Transcript (F128)
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration

open Protocol.Layout (ChunkWidths)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Rv64i (StraddleRecord)
open Constraints.Run (NativeAgree MRecord)
open Constraints.Run.Epoch1 (ConstraintEquations honestRows honest_rows_reconstruct
  constraintEquations_iff_reconstructed constraintEquations_of_perm selectedRowsOfFrame
  scanWrite scanWord rdPreAt RowsStraddle DeltasMatch CrossingRow laneWitness
  crossingCorrection familyCount_eq routedWitness LaneRowsHold RoutedWitnessIdentity
  StraddleRecordsHold)
open private Commitment.lines_of_member from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Commitment
open private CrossingRegistration.packed_ram CrossingRegistration.family_partition from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedReads
open private Machine.Run.Replay.checks from BinaryJoltQed.Machine.Run.Proofs.Complete
open private Constraints.Run.Epoch1.portWrite_perm from
  BinaryJoltQed.Constraints.Run.Proofs.Statements.Epoch1

section Encoding

open Constraints.Run (HonestEncoding IntegerEncoder)
open Rv64i (Program Window State)

variable {cfg : Bytecode.Configuration} {widths : ChunkWidths}
    {pub : PublicRows (logKRam widths) (logKBytecode widths)} {prog : Program}
    {w : Window (2 ^ logKRam widths)} {encode : IntegerEncoder}
    {straddle : List StraddleRecord} {integer : List MRecord}

/-- **The committed parts of honest records stay honest.** Setting the source of every load
record to zero (`StraddleRecord.committed`) keeps an honest witness honest: a load's agreement,
family, result and update do not read its source. -/
private theorem honestEncoding_committed {σ₀ : State (2 ^ logKRam widths)} {T : ℕ}
    {table : Fin T → Fin 256 → Bool}
    (honest : HonestEncoding cfg encode widths pub prog w σ₀ T table straddle integer) :
    HonestEncoding cfg encode widths pub prog w σ₀ T table
      (straddle.map StraddleRecord.committed) integer := by
  have cycle (r : StraddleRecord) : r.committed.cycle = r.cycle := by
    unfold StraddleRecord.committed
    split <;> rfl
  refine ⟨?_, ?_, honest.integerInTrace⟩
  · intro j σ before
    obtain ⟨i, bc, base, parts, fetch, lower, ob, lane, int, row, m, records⟩ :=
      honest.cycles j σ before
    refine ⟨i, bc, base, parts, fetch, lower, ob, lane, int, row, m, ?_⟩
    have atCycle : StraddleRecord.recordsAt (straddle.map StraddleRecord.committed) j.val =
        (StraddleRecord.recordsAt straddle j.val).map StraddleRecord.committed := by
      simp only [StraddleRecord.recordsAt, List.filter_map, Function.comp_def, cycle]
    rw [atCycle]
    split at records
    · obtain ⟨r, only, family, agree⟩ := records
      rw [only]
      refine ⟨r.committed, rfl, ?_⟩
      unfold StraddleRecord.committed
      split
      · exact ⟨family, agree⟩
      · rename_i load
        exact ⟨family, agree.kind, agree.baseWord, agree.offset, agree.inside, agree.oldLow,
          agree.oldHigh, fun h => (load h).elim, agree.result⟩
    · simp only [records, List.map_nil]
  · intro record mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    rw [cycle]
    exact honest.straddleInTrace r hr

end Encoding

/-- The parity of the reconstructed records cancels the two routed family counts. -/
private theorem residual {t : ℕ} {cfg : Bytecode.Configuration} {w : ChunkWidths}
    {pub : PublicRows (logKRam w) (logKBytecode w)} {low : Rv64i.Word}
    {rt : Constraints.Run.ConfiguredRoutes cfg} {bits : Fin t → Fin 256 → F128}
    {rs : List CrossingRow} (lanes : LaneRowsHold cfg w bits rs pub low)
    (routing : RoutedWitnessIdentity cfg w bits rs pub low rt)
    (checked : StraddleRecordsHold cfg w bits rs pub) :
    ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (routedWitness w bits rs pub rt) row cycle = 0 := by
  obtain ⟨B, embed, holds⟩ := lanes
  obtain ⟨C, embed', identity⟩ := routing
  obtain ⟨valid, _, D, embed'', _, obligations⟩ := checked
  cases Constraints.Run.embedded_unique embed embed'
  cases Constraints.Run.embedded_unique embed embed''
  intro row j
  have parity : (StraddleRecord.recordsAt (Constraints.Run.Epoch1.records B w pub rs) j.val).length
      % 2 = (Constraints.Run.crossingBit cfg B w pub j).toNat := (obligations j).parity
  have zero : crossingCorrection (R := F128) cfg B w rs pub j = 0 := by
    unfold crossingCorrection
    split
    · rw [familyCount_eq B w pub rs valid, familyCount_eq B w pub rs valid, add_assoc,
        Constraints.Run.familyCount_sum, CharP.cast_eq_mod F128 2, parity]
      cases Constraints.Run.crossingBit cfg B w pub j <;> simp [ofBool, CharTwo.add_self_eq_zero]
    · rfl
  refine (Protocol.laneResidual_eq_residual _ (laneWitness rs B w pub cfg low j)
    j ?_ row).trans (holds j row)
  intro c hc
  rw [identity c hc j, zero, ite_self, add_zero]

variable {s : Shape} (off : s.placement.integer = none) (i : Instance s)
    (d : (Bundle s).Data)

/-- The packed RAM scan recovers the old words even in run order. Only an actual
record needs the Zicclsm replay and the bounds on the two addresses. -/
private theorem rebuild {tab : Fin (2 ^ s.logT) → Fin 256 → Bool}
    {rs : List StraddleRecord} {ms : List MRecord}
    {σ : Rv64i.State (2 ^ logKRam i.frame.widths)}
    (prem : Constraints.Run.HonestPremises (logT := s.logT) s.configuration i.frame.widths
      (rows i) i.source (window i) i.statement.panic σ)
    (enc : Constraints.Run.Epoch1.HonestEncoding s.configuration Integer.encodeIntegerFields
      i.frame.widths (rows i) i.source (window i) (Run.initialState (rows i)) (2 ^ s.logT) tab rs ms)
    (same : NativeAgree i.frame.widths (d.2 ⟨0, Nat.two_pow_pos _⟩) tab)
    (reads : Commitment.LiveReads (IndexedOuter.placement i) (reader i).program d rs) :
    let sheet := d.2 ⟨0, Nat.two_pow_pos _⟩
    RowsStraddle (honestRows rs) ∧ DeltasMatch sheet i.frame.widths (rows i) (honestRows rs) ∧
      Constraints.Run.Epoch1.records sheet i.frame.widths (rows i) (honestRows rs) =
        rs.map StraddleRecord.committed := by
  intro sheet
  apply honest_rows_reconstruct sheet i.frame.widths (rows i) rs
  intro x hx
  have lines := Commitment.lines_of_member (i := i) prem enc x hx
  let j : Fin (2 ^ s.logT) := ⟨x.cycle, enc.straddleInTrace x hx⟩
  have checks := (Machine.Run.Replay.checks lines prem enc.toHonestEncoding j).2.2
  have a := checks.agrees x (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr rfl⟩)
  have mem := CrossingRegistration.packed_ram (rows i) same
    (Machine.Run.Replay.hot lines prem enc.toHonestEncoding) rs
    (Placed.table (IndexedOuter.placement i) d) reads.permutation j
  have perm : (Placed.rows (IndexedOuter.placement i) d).Perm (honestRows rs) := reads.history
  have writes : scanWrite sheet i.frame.widths (honestRows rs) (rows i) =
      scanWrite sheet i.frame.widths (Placed.rows (IndexedOuter.placement i) d) (rows i) := by
    funext cycle k
    simp only [scanWrite, Ports.Epoch1.cycleWrite, Constraints.Run.Epoch1.portWrite_perm perm]
  unfold scanWord
  rw [writes]
  refine ⟨a.oldLow.trans (mem ⟨x.baseWord, Nat.lt_of_succ_lt a.inside⟩).symm,
    a.oldHigh.trans (mem ⟨x.baseWord + 1, a.inside⟩).symm, ?_⟩
  intro store
  rw [a.source store, rdPreAt, dite_eq_left j.isLt]
  change _ = (Protocol.laneBase (d.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (rows i) j).rdPreValue
  rw [(same.words (rows i) rs).1]
  rfl

include off

/-- Replay the committed parts, transfer to sheet zero, then reorder the projected rows. -/
private theorem replay (committed : Committed i d) :
    let bits := MachineRows.fields (d.2 ⟨0, Nat.two_pow_pos _⟩)
    let low := (window i).lowestAddress
    ConstraintEquations s.configuration i.frame.widths bits (MachineRows.history i d)
      (rows i) low (Router.Slots.canonicalRoutes s.configuration i.frame.widths low
        ((portGeometry i.frame).occupied .load)) i.statement.panic 0 (Run.columnRow bits 0) := by
  intro bits low
  obtain ⟨tab, rs, ms, enc, _, fits, _, proj, bundle, _⟩ := committed.encoding
  have noM : ms = [] := by
    cases ms with
    | nil => rfl
    | cons x xs =>
      have zero := (fits.1 x.op).trans
        (((IndexedOuter.unreserved off i).2.2.2 (Integer.Records.MOpcode.index x.op)).2)
      simp at zero
  subst ms
  obtain ⟨σ, prem⟩ := committed.execution.finalState
  let load := (portGeometry i.frame).occupied .load
  let rt := Router.Slots.canonicalRoutes s.configuration i.frame.widths low load
  have realize : Constraints.Run.RoutesRealize s.configuration i.frame.widths (rows i) low rt :=
    (Router.Slots.canonical_routes_realize_witness _ _ _ _ i.scope load).2
  have missing : rt.straddleLoad = false →
      Constraints.Run.crossingCount i.source (window i) (Run.initialState (rows i))
        (2 ^ s.logT) .load = 0 := by
    intro absent
    change (i.frame.ranks .load != 0) = false at absent
    have zero : i.frame.ranks .load = 0 := by simpa using absent
    have idle := bundle.2.idle .load
      (Nat.eq_zero_of_le_zero ((i.frame.census_live_le_ranks .load).trans_eq zero))
    have counts := Constraints.Run.honest_record_counts s.configuration Integer.encodeIntegerFields
      i.frame.widths (rows i) i.source (window i) (Run.initialState (rows i)) σ
      (2 ^ s.logT) tab rs [] prem.runs enc.toHonestEncoding
    rw [← counts.2.1 .load]
    have allStores := CrossingRegistration.family_partition rs
    rw [idle.2.1, List.nil_append] at allStores
    suffices (rs.filter fun r => r.family = .load) = [] from congrArg List.length this
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have listed : x.pair ∈ Straddle.Family.store.pairs :=
      of_decide_eq_true (List.mem_filter.mp (allStores.mem_iff.mpr hx)).2
    have store : x.family = .store := Constraints.Run.pairFamily_of_mem (fam := .store) listed
    simp [store]
  have normal := MachineProof.noExpansion (cfg := s.configuration) i.scope
  have honest := honestEncoding_committed enc.toHonestEncoding
  have eqs : Constraints.Run.ConstraintEquations s.configuration i.frame.widths
      (MachineRows.fields tab) (rs.map StraddleRecord.committed) (rows i) low rt
      i.statement.panic 0 (Run.columnRow (MachineRows.fields tab) 0) := by
    cases enabled : s.configuration.zicclsm with
    | true =>
      exact Machine.Run.Replay.equations ⟨enabled, normal⟩ prem honest F128 realize missing 0
    | false =>
      exact Machine.Run.AlignedEncoding.equations
        ⟨⟨enabled, normal⟩, committed.execution.valid.programAligned⟩ prem honest F128 realize 0
  let sheet := d.2 ⟨0, Nat.two_pow_pos _⟩
  have same : NativeAgree i.frame.widths sheet tab := proj.native
  obtain ⟨valid, updates, rebuilt⟩ := rebuild i d prem enc same bundle.2
  have bound : ∀ row ∈ honestRows rs, row.2.cycle < 2 ^ s.logT := by
    intro row mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact enc.straddleInTrace x hx
  have perm : (MachineRows.history i d).Perm (honestRows rs) := bundle.2.history
  apply ((constraintEquations_of_perm F128 s.configuration s.logT i.frame.widths bits
    _ _ (rows i) low rt i.statement.panic perm).1 0 (Run.columnRow bits 0)).mpr
  apply (constraintEquations_iff_reconstructed F128 s.configuration s.logT i.frame.widths
    bits sheet (honestRows rs) (rows i) low rt i.statement.panic 0 (Run.columnRow bits 0)
    (fun _ _ => rfl) valid bound updates).mpr
  rw [rebuilt]
  exact same.equations eqs

/-- Reindex the public rows and first sheet together at the admitted dimensions. -/
private theorem equations (committed : Committed i d) :
    let r := reader i
    ConstraintEquations r.program.configuration r.admitted.widths (MachineRows.bits i d)
      (MachineRows.history i d) r.program.pub r.admitted.lowestAddress.toBitVec
      (MachineRows.routes i) r.admitted.statement.panic 0 (Run.columnRow (MachineRows.bits i d) 0) := by
  intro r
  obtain ⟨pub, low, _⟩ := selectedRowsOfFrame i.frame i.base i.source i.sourceProgram
    rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have address : (window i).lowestAddress = i.base.lowestAddress.toBitVec := low
  have selected := replay off i d committed
  dsimp only at selected
  rw [address] at selected
  have move (t : ℕ) (w : ChunkWidths) (p : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq p (rows i)) :
      let bits := MachineRows.fields
        (fun j => d.2 ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j))
      ConstraintEquations s.configuration w bits (MachineRows.history i d) p
        i.base.lowestAddress.toBitVec (Router.Slots.canonicalRoutes s.configuration w
          i.base.lowestAddress.toBitVec ((portGeometry i.frame).occupied .load))
        i.statement.panic 0 (Run.columnRow bits 0) := by
    subst t w
    obtain rfl := eq_of_heq hp
    exact selected
  have trace : MachineRows.nativeTrace i d =
      (Original.oracles i.frame r.admitted r.time).trace d.2 := (r.physical d.2).2.2.2.1
  change ConstraintEquations r.program.configuration r.admitted.widths
    (MachineRows.fields (MachineRows.nativeTrace i d)) (MachineRows.history i d) r.program.pub
    r.admitted.lowestAddress.toBitVec (Router.Slots.canonicalRoutes r.program.configuration
      r.admitted.widths r.admitted.lowestAddress.toBitVec ((portGeometry i.frame).occupied .load))
    r.admitted.statement.panic 0 (Run.columnRow (MachineRows.fields (MachineRows.nativeTrace i d)) 0)
  rw [r.config, r.low, r.panic, trace]
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm)

/-- **The outer lane equations hold on committed sheets.** At every row and cycle, the
lane residual of the routed outer witness is zero. This includes cycles that start
an active crossing load or store.

In Lean, `IndexedOuter.witness i d` is the witness that the outer sumcheck reads before
either crossing reply is sent. `Protocol.Tables.laneResidual` is its lane constraint.

The premise `off` excludes an M table, whose rows would add integer records to the
witness. The premise `committed` says that the sheets encode an honest execution.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream` -/
theorem lanes (committed : Committed i d) :
    ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (IndexedOuter.witness i d) row cycle = 0 := by
  have eqs := equations off i d committed
  rw [MachineRows.witness_eq i d]
  exact residual eqs.laneRows eqs.routedWitness eqs.straddleRecords

/-- **Every cycle selects one bytecode row.** At each cycle of the committed trace, the
fetch columns pick exactly one row of the bytecode table.

In Lean, `MachineRows.bits i d` is the field table of sheet zero, and
`Protocol.BytecodeRowSelected` says that its fetch is a single table lookup per cycle.

The premise `off` excludes an M table. The premise `committed` supplies the honest
execution and its encoding on sheet zero.
`crates/binary-jolt-prover/src/plane.rs::CycleReader::bytecode_index`
`crates/binary-jolt-prover/src/plane/replay.rs::ReplayContext::fetched` -/
theorem bytecodeRow (committed : Committed i d) :
    Protocol.BytecodeRowSelected (reader i).admitted.widths (MachineRows.bits i d) := by
  exact (equations off i d committed).bytecodeRow

/-- **The active crossing history satisfies the record equations.** The sheets decode
rows for the active loads and stores in rank order. These rows pass the epoch-1 crossing
record checks against the native trace.

In Lean, `MachineRows.history i d` lists the decoded load rows, then the store rows.
`Constraints.Run.Epoch1.StraddleRecordsHold` states the record equations for that list
against the field table `MachineRows.bits i d`.

The premise `off` excludes an M table. The premise `committed` supplies the executed
records and the placement of each record at its rank.
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
theorem straddleRecords (committed : Committed i d) :
    Constraints.Run.Epoch1.StraddleRecordsHold (reader i).program.configuration
      (reader i).admitted.widths (MachineRows.bits i d) (MachineRows.history i d)
      (reader i).program.pub := by
  exact (equations off i d committed).straddleRecords

/-- **The key comparisons of the slot prefix have their machine premise.** Committed
sheets satisfy `SlotPrefix.KeyFacts` through its second alternative, with or without
active crossing records.

The premise `off` excludes an M table. The premise `committed` supplies the honest
execution. -/
theorem keyFacts (committed : Committed i d) : SlotPrefix.KeyFacts i d :=
  .inr ⟨bytecodeRow off i d committed, straddleRecords off i d committed⟩

end BinaryJoltQed.Piop.Composition.Epoch1.LiveMachine
