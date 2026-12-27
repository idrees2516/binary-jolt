import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Piop.Ports.Proofs.Run.Reconstruct
import BinaryJoltQed.Piop.Ports.Proofs.Run.Tables
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.SlotPrefix
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment

/-!
# Machine equations on the reserved sheets

The RAM scan uses the committed crossing history in family order. Reconstructing
its old words only needs the native columns and the crossing ranks. The replay
keeps all the integer records of the execution, including on aligned programs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalMachine

open Verifier.Transcript (F128)
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration

open Protocol.Layout (ChunkWidths)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Rv64i (StraddleRecord)
open Constraints.Run (NativeAgree MRecord ConstraintEquations)
open Constraints.Run.Epoch1 (selectedRowsOfFrame reconstruct_project reconstruct
  records scanWord rdPreAt RowsStraddle DeltasMatch CrossingRow laneWitness
  crossingCorrection familyCount_eq routedWitness LaneRowsHold RoutedWitnessIdentity
  StraddleRecordsHold)
open private Commitment.lines_of_member from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Commitment
open private CrossingRegistration.packed_ram CrossingRegistration.family_partition from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedReads
open private Machine.Run.Replay.checks from BinaryJoltQed.Machine.Run.Proofs.Complete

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

/-- Reordering the physical ranks preserves the single record, or empty list,
at every cycle of an honest execution. -/
private theorem reorder {σ₀ : State (2 ^ logKRam widths)} {T : ℕ}
    {table : Fin T → Fin 256 → Bool} {rs : List StraddleRecord}
    (honest : HonestEncoding cfg encode widths pub prog w σ₀ T table straddle integer)
    (perm : rs.Perm straddle) :
    HonestEncoding cfg encode widths pub prog w σ₀ T table rs integer := by
  refine ⟨?_, fun x hx => honest.straddleInTrace x (perm.mem_iff.mp hx), honest.integerInTrace⟩
  intro j σ before
  obtain ⟨i, bc, base, parts, fetch, lower, ob, lane, int, row, m, cross⟩ :=
    honest.cycles j σ before
  refine ⟨i, bc, base, parts, fetch, lower, ob, lane, int, row, m, ?_⟩
  have atCycle : (StraddleRecord.recordsAt rs j.val).Perm
      (StraddleRecord.recordsAt straddle j.val) := perm.filter _
  split at cross
  · obtain ⟨r, only, family, agree⟩ := cross
    rw [only] at atCycle
    refine ⟨r, ?_, family, agree⟩
    have one := atCycle.length_eq
    have mem := atCycle.mem_iff.mpr (List.mem_singleton_self r)
    revert one mem
    generalize StraddleRecord.recordsAt rs j.val = xs
    cases xs with
    | nil => simp
    | cons x xs =>
      intro len hx
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
      subst xs
      rw [List.mem_singleton.mp hx]
  · rw [cross] at atCycle
    exact List.eq_nil_of_length_eq_zero atCycle.length_eq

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

variable {s : Shape} (i : Instance s)
    (d : (Bundle s).Data)

/-- Reconstruct in the order used by the verifier. The two old words come from
the scan of that very history, so no sorting lemma for writes is needed. -/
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
    let history := MachineRows.history i d
    RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ s.logT) ∧
      DeltasMatch sheet i.frame.widths (rows i) history ∧
      (records sheet i.frame.widths (rows i) history).Perm (rs.map StraddleRecord.committed) := by
  intro sheet history
  let place := fun x : StraddleRecord =>
    (x.pair, Straddle.project (if x.kind.isStore then .store else .load) x)
  have perm : history.Perm (rs.map place) := reads.history
  let decode := reconstruct sheet i.frame.widths (rows i) history
  have rebuilt : ∀ x ∈ rs, decode (place x) = some x.committed := by
    intro x hx
    have lines := Commitment.lines_of_member (i := i) prem enc x hx
    let j : Fin (2 ^ s.logT) := ⟨x.cycle, enc.straddleInTrace x hx⟩
    have checks := (Machine.Run.Replay.checks lines prem enc.toHonestEncoding j).2.2
    have a := checks.agrees x (List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr rfl⟩)
    have mem := CrossingRegistration.packed_ram (rows i) same
      (Machine.Run.Replay.hot lines prem enc.toHonestEncoding) rs
      (Placed.table (IndexedOuter.placement i) d) reads.permutation j
    apply reconstruct_project sheet i.frame.widths (rows i) history
    · unfold scanWord
      exact a.oldLow.trans (mem ⟨x.baseWord, Nat.lt_of_succ_lt a.inside⟩).symm
    · unfold scanWord
      exact a.oldHigh.trans (mem ⟨x.baseWord + 1, a.inside⟩).symm
    · intro store
      rw [a.source store, rdPreAt, dite_eq_left j.isLt]
      change _ = (Protocol.laneBase (d.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (rows i) j).rdPreValue
      rw [(same.words (rows i) rs).1]
      rfl
  refine ⟨?_, ?_, ?_, (perm.filterMap decode).trans (List.Perm.of_eq ?_)⟩
  · intro row mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    exact x.straddling
  · intro row mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    exact enc.straddleInTrace x hx
  · intro row mem store record found
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem)
    change decode (place x) = some record at found
    rw [rebuilt x hx] at found
    cases found
    change x.kind.isStore = true at store
    simp [place, Straddle.project, StraddleRecord.committed, store]
  · suffices ∀ part : List StraddleRecord, (∀ x ∈ part, decode (place x) = some x.committed) →
        (part.map place).filterMap decode = part.map StraddleRecord.committed from this rs rebuilt
    intro part found
    induction part with
    | nil => rfl
    | cons x part ih =>
      simp only [List.map_cons]
      rw [List.filterMap_cons_some (found x (by simp)), ih fun y mem => found y (by simp [mem])]

/-- Replay on the reconstructed history and transfer to sheet zero. -/
private theorem replay (committed : Committed i d) :
    let bits := MachineRows.fields (d.2 ⟨0, Nat.two_pow_pos _⟩)
    let low := (window i).lowestAddress
    let history := MachineRows.history i d
    let sheet := d.2 ⟨0, Nat.two_pow_pos _⟩
    RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ s.logT) ∧
    DeltasMatch sheet i.frame.widths (rows i) history ∧
    ConstraintEquations s.configuration i.frame.widths bits
      (records sheet i.frame.widths (rows i) history) (rows i) low (Router.Slots.canonicalRoutes s.configuration i.frame.widths low
        ((portGeometry i.frame).occupied .load)) i.statement.panic 0 (Run.columnRow bits 0) := by
  intro bits low history sheet
  obtain ⟨tab, rs, ms, enc, _, _, _, proj, bundle, _⟩ := committed.encoding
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
      (2 ^ s.logT) tab rs ms prem.runs enc.toHonestEncoding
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
  have same : NativeAgree i.frame.widths sheet tab := proj.native
  obtain ⟨valid, bound, updates, rebuilt⟩ := rebuild i d prem enc same bundle.2
  refine ⟨valid, bound, updates, ?_⟩
  have honest := reorder (honestEncoding_committed enc.toHonestEncoding) rebuilt
  have eqs : Constraints.Run.ConstraintEquations s.configuration i.frame.widths
      (MachineRows.fields tab) (records sheet i.frame.widths (rows i) history) (rows i) low rt
      i.statement.panic 0 (Run.columnRow (MachineRows.fields tab) 0) := by
    cases enabled : s.configuration.zicclsm with
    | true =>
      exact Machine.Run.Replay.equations ⟨enabled, normal⟩ prem honest F128 realize missing 0
    | false =>
      exact Machine.Run.AlignedEncoding.equations
        ⟨⟨enabled, normal⟩, committed.execution.valid.programAligned⟩ prem honest F128 realize 0
  exact same.equations eqs

/-- Reindex the public rows and first sheet together at the admitted dimensions. -/
private theorem equations (committed : Committed i d) :
    let r := reader i
    let sheet := MachineRows.nativeTrace i d
    let history := MachineRows.history i d
    RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ r.admitted.logT) ∧
    DeltasMatch sheet r.admitted.widths r.program.pub history ∧
    ConstraintEquations r.program.configuration r.admitted.widths (MachineRows.bits i d)
      (records sheet r.admitted.widths r.program.pub history) r.program.pub r.admitted.lowestAddress.toBitVec
      (MachineRows.routes i) r.admitted.statement.panic 0 (Run.columnRow (MachineRows.bits i d) 0) := by
  intro r sheet history
  obtain ⟨pub, low, _⟩ := selectedRowsOfFrame i.frame i.base i.source i.sourceProgram
    rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have address : (window i).lowestAddress = i.base.lowestAddress.toBitVec := low
  have selected := replay i d committed
  dsimp only at selected
  rw [address] at selected
  have move (t : ℕ) (w : ChunkWidths) (p : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq p (rows i)) :
      let tab := fun j => d.2 ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j)
      let bits := MachineRows.fields tab
      RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ t) ∧
      DeltasMatch tab w p history ∧
      ConstraintEquations s.configuration w bits (records tab w p history) p
        i.base.lowestAddress.toBitVec (Router.Slots.canonicalRoutes s.configuration w
          i.base.lowestAddress.toBitVec ((portGeometry i.frame).occupied .load))
        i.statement.panic 0 (Run.columnRow bits 0) := by
    subst t w
    obtain rfl := eq_of_heq hp
    exact selected
  have trace : MachineRows.nativeTrace i d =
      (Original.oracles i.frame r.admitted r.time).trace d.2 := (r.physical d.2).2.2.2.1
  change RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ r.admitted.logT) ∧
    DeltasMatch (MachineRows.nativeTrace i d) r.admitted.widths r.program.pub history ∧
    ConstraintEquations r.program.configuration r.admitted.widths
    (MachineRows.fields (MachineRows.nativeTrace i d))
    (records (MachineRows.nativeTrace i d) r.admitted.widths r.program.pub history) r.program.pub
    r.admitted.lowestAddress.toBitVec (Router.Slots.canonicalRoutes r.program.configuration
      r.admitted.widths r.admitted.lowestAddress.toBitVec ((portGeometry i.frame).occupied .load))
    r.admitted.statement.panic 0 (Run.columnRow (MachineRows.fields (MachineRows.nativeTrace i d)) 0)
  rw [r.config, r.low, r.panic, trace]
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm)

/-- The outer witness computed directly on the first message has zero residual. -/
private theorem lanes (committed : Committed i d) :
    ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (IndexedOuter.witness i d) row cycle = 0 := by
  let r := reader i
  let sheet := MachineRows.nativeTrace i d
  let history := MachineRows.history i d
  obtain ⟨valid, bound, updates, eqs⟩ := equations i d committed
  rw [MachineRows.witness_eq i d]
  have lane := (Constraints.Run.Epoch1.laneRowsHold_iff sheet r.admitted.widths r.program.pub
    history valid updates r.program.configuration (MachineRows.bits i d)
    r.admitted.lowestAddress.toBitVec).mpr eqs.laneRows
  have routed := (Constraints.Run.Epoch1.routedWitnessIdentity_iff sheet r.program.configuration
    r.admitted.widths (MachineRows.bits i d) history r.program.pub r.admitted.lowestAddress.toBitVec
    (MachineRows.routes i) valid updates).mpr eqs.routedWitness
  refine residual lane routed ?_
  obtain ⟨_, C, e, checked⟩ := eqs.straddleRecords
  have embed : ∀ j c, MachineRows.bits i d j c = ofBool (sheet j c) := fun _ _ => rfl
  cases Constraints.Run.embedded_unique embed e
  refine ⟨valid, bound, sheet, embed, updates, ?_⟩
  rw [Constraints.Run.Epoch1.tableState_eq_of_deltasMatch sheet r.admitted.widths
    r.program.pub history valid updates sheet,
    Constraints.Run.Epoch1.laneBase_eq_of_deltasMatch sheet r.admitted.widths
      r.program.pub history valid updates sheet]
  exact checked

open Interactive Interaction Verifier
open CrossingRegistration.IntegerHost
open Commitment (LiveReads)

/-- An extension may change the bundle, but matching committed cells determine
the class ranks, scan history and cycle values used by both replies. -/
private theorem transfer_reads {B C : OracleBundle} {a a' : Admitted}
    {v : Reduce.Cycles.TableView a B} {v' : Reduce.Cycles.TableView a' C}
    {p : Placement v} {q : Placement v'} {x : B.Data} {y : C.Data}
    {n : Memory.Bytecode.NativeConfiguration a} {n' : Memory.Bytecode.NativeConfiguration a'}
    {rs : List StraddleRecord} (admitted : a = a') (program : HEq n n')
    (frame : p.frame = q.frame) (cells : HEq (p.witness x) (q.witness y))
    (reads : LiveReads q n' y rs) : LiveReads p n x rs := by
  subst a'
  have sameProgram := eq_of_heq program
  subst n'
  cases p with
  | mk f ht hr hw hs =>
    cases q with
    | mk g ht' hr' hw' hs' =>
      change f = g at frame
      subst g
      have same := eq_of_heq cells
      let left : Placement v := ⟨f, ht, hr, hw, hs⟩
      let right : Placement v' := ⟨f, ht', hr', hw', hs'⟩
      have tables : Placed.table left x = Placed.table right y := by
        funext fam
        exact congrArg (fun w => f.decodeTable w fam) same
      have trace : Placed.trace left x = Placed.trace right y := by
        funext j c
        exact congrArg (fun w : f.Sheets => w ⟨0, Nat.two_pow_pos _⟩
          (Fin.cast (congrArg (2 ^ ·) ht.symm) j) c) same
      have history : Placed.rows left x = Placed.rows right y := by
        unfold Placed.rows
        rw [tables]
      have oldPair : Placed.oldPair left n x = Placed.oldPair right n y := by
        funext fam rank
        unfold Placed.oldPair
        rw [tables, trace, history]
      have cycle : Placed.cycle left n x = Placed.cycle right n y := by
        funext j
        unfold Placed.cycle
        rw [trace, history]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Placed.table, same] using reads.permutation
      · simpa only [Placed.table, same] using reads.rows
      · simpa only [Placed.table, same] using reads.inactive
      · intro fam rank tile index found
        obtain ⟨x, mem, atRank, pair, row, time, ram, old, load, store⟩ :=
          reads.rank fam rank tile index found
        refine ⟨x, mem, atRank, pair, ?_, time, ram, ?_, ?_, ?_⟩
        · simpa only [Placed.table, same] using row
        · exact (congrFun (congrFun oldPair fam) rank).trans old
        · intro h
          exact (congrArg (Straddle.cycleValueWord .load) (congrFun cycle x.cycle)).trans (load h)
        · intro h
          exact (congrArg (Straddle.cycleValueWord .store) (congrFun cycle x.cycle)).trans (store h)

/-- The circuit has the same equations after reindexing its cycle coordinate. -/
private theorem transfer_lanes {t u : ℕ} {x : Fin 448 → Fin t → F128}
    {y : Fin 448 → Fin u → F128} (time : t = u) (same : HEq x y)
    (valid : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta y row cycle = 0) :
    ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta x row cycle = 0 := by
  subst u
  obtain rfl := eq_of_heq same
  exact valid

variable (k : PackedInput.Input i)
    (x : (SparseReport.selected k.u k.v k.a).bundle.Data)

/-- Reindex the first projection at the public shape, retaining the auxiliary
payload in the datum for later openings. -/
private theorem joint_at
    (original : (SparseReport.selected k.u k.v k.a).queries.original.f x = k.read d.2) :
    PublicVerifier.JointAt k x d.2 := by
  have back : FrontPacking.originalSheets (u := k.u) (v := k.v) (a := k.a) i k.frame
      (SparseReport.selected k.u k.v k.a).queries x = d.2 :=
    PublicVerifier.sheets_cast_eq
      (k.u.sheets.trans (congrArg (fun f : Spec.Epoch1.PlacedHeader => f.placement.logSheets) k.frame))
      (k.u.time.trans (congrArg Spec.Epoch1.PlacedHeader.logT k.frame))
      ((SparseReport.selected k.u k.v k.a).queries.original.f x) d.2
      ((heq_of_eq original).trans (k.original d.2))
  exact (congrArg (PublicVerifier.JointAt k x) back).mp (k.selected.joint x)

/-- The joint outer claim and crossing replies use the same execution. -/
private theorem joint_facts (committed : Committed i d) (joint : PublicVerifier.JointAt k x d.2) :
    (∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (jointWitness k.host.placed x) row cycle = 0) ∧
    ∃ rs, LiveReads k.host.placed k.host.bridge.bytecode x rs := by
  obtain ⟨cells, _, _, witness⟩ := joint
  constructor
  · have identical := witness.trans (heq_of_eq (IndexedOuter.witness_eq i d).symm)
    exact transfer_lanes (congrArg (fun a : Admitted => 2 ^ a.logT) k.selected.admitted)
      identical (lanes i d committed)
  · obtain ⟨_, rs, _, _, _, _, _, _, bundle, _⟩ := committed.encoding
    have back : (IndexedOuter.placement i).witness d = d.2 := bundle.1.1
    exact ⟨rs, transfer_reads (q := IndexedOuter.placement i) (y := d)
      k.selected.admitted k.selected.bytecode k.selected.frame
      (cells.trans (heq_of_eq back.symm)) bundle.2⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalMachine
