import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Integer.Proofs.Placement

/-!
# Integer checks on one honest projection

The native columns and decoded M records suffice to recover the fields and verify
the integer equations. The RAM scan reconstructs crossing records separately, so
these lemmas use the projection of the particular execution on the supplied sheets.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRecords

open Interactive Integer Integer.Records
open Constraints.Run (mRecordsAt NativeAgree)
open Protocol.Layout
open Protocol (boolTable)
open Rv64i
open private Integer.HonestPlacement.lowerAdvice Integer.HonestPlacement.wordAdvice
  Integer.HonestPlacement.rankEnumeration from BinaryJoltQed.Piop.Integer.Proofs.Placement
open private read_step from BinaryJoltQed.Piop.Integer.Records.Proofs.Witness.Trace

variable {plan : ConfiguredLayout} {w : plan.Witness}
    {prog : Program} {win : Window (2 ^ Protocol.Tables.logKRam plan.widths)}
    {final : State (2 ^ Protocol.Tables.logKRam plan.widths)}
    {tab : Fin (2 ^ plan.logT) → Fin 256 → Bool} {rs : List StraddleRecord}
    {ms : List Constraints.Run.MRecord}
    (valid : Constraints.Run.ValidInstance plan.configuration plan.logT plan.widths plan.pub
      win.lowestAddress prog)
    (enc : Constraints.Run.HonestEncoding plan.configuration encodeIntegerFields plan.widths
      plan.pub prog win (Run.initialState plan.pub) (2 ^ plan.logT) tab rs ms)
    (runs : run prog win (2 ^ plan.logT) (Run.initialState plan.pub) = some final)
    (native : NativeAgree plan.widths (plan.native w) tab)
    (decoded : (plan.geometry.decodeInteger w).Perm (ms.map Constraints.Run.MRecord.committed))
    (counts : ∀ op, (ms.filter fun r => decide (r.op = op)).length = plan.layout.counts op)

section Execution

include valid

/-- The committed bytecode index selects the program row at the current PC. -/
private theorem storedFetch (j : Fin (2 ^ plan.logT)) (pc : Rv64i.Word) (instr : Instr)
    (row : Bytecode.BytecodeRow) (parts : Bytecode.SourceParts)
    (fetch : prog pc = some instr)
    (lower : Configured.lower plan.configuration win.lowestAddress pc instr = some row)
    (stored : tab j =
      Run.committedRow plan.widths ((pc - plan.pub.pcBase).toNat / 4) parts) :
    ∃ k, plan.pub.pc k = pc ∧ Constraints.Run.StoresRow plan.configuration plan.pub k row ∧
      ∀ f, Protocol.Tables.fetch plan.widths (boolTable tab) f j = f k := by
  obtain ⟨k, _, address, lowered, stores⟩ := valid.rows pc instr fetch
  obtain rfl := Option.some.inj (lowered.symm.trans lower)
  rw [← address, Run.pc_row valid.pcRange] at stored
  refine ⟨k, address, stores, ?_⟩
  have hot : ∀ c ∈ bytecodeChunks plan.widths, Protocol.Tables.OneHot (tab j) c.1 c.2 := by
    rw [stored]
    exact (Run.encodes_committedRow_bytecode _ valid.admissible _ _).oneHot
  obtain ⟨_, selected⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := ZMod 2)
    plan.widths tab j hot
  intro f
  refine (selected f).trans (congrArg f (Fin.ext ?_))
  dsimp only
  rw [stored]
  exact Run.bytecodeIndex_committedRow _ valid.admissible _ _ k.isLt

include enc

section Registers

open Protocol.Tables (regVal wordBit logKRam)
open BinaryJoltQed.Run (regOf regOf_eq initialState)
open BinaryJoltQed.Run.Sound (regAt regAt_zero regAt_succ regVal_eq_regAt)
open Constraints.Run (store_digit read_inc)

/-- The register scan agrees with each execution prefix. The step uses the straddle record
only when the instruction crosses a word boundary. -/
private theorem registerHistory (r : Fin 32) (b : Fin 64) :
    ∀ n ≤ 2 ^ plan.logT, ∀ state,
      run prog win n (initialState plan.pub) = some state →
      regAt plan.widths (boolTable tab) plan.pub r b n =
        wordBit (state.read (regOf r)) b := by
  intro n
  induction n with
  | zero =>
    intro _ state before
    cases Option.some.inj before
    simp [regAt_zero, wordBit, initialState, State.read, Protocol.Tables.ofBool]
  | succ n ih =>
    intro bound nextState after
    have lt : n < 2 ^ plan.logT := bound
    obtain ⟨state, before⟩ := Run.run_prefix _ _ _ _ after (Nat.le_succ n)
    obtain ⟨instr, row, base, parts, fetch, lower, ob, lanes, result, committed, _, cross⟩ :=
      enc.cycles ⟨n, lt⟩ state before
    obtain ⟨_, _, stored, read⟩ := storedFetch (plan := plan) (win := win) valid _ _ _ _ _ fetch lower committed
    have ordinary : plan.configuration.ap = false := by
      obtain ⟨_, _, gf, keccak, bigint⟩ := plan.supported
      simp [Bytecode.Configuration.ap_eq, gf, keccak, bigint]
    have step := read_step ordinary valid.programAligned fetch lower ob lanes result
      cross (Run.run_step _ _ _ state nextState before after) (regOf r)
    rw [regAt_succ _ _ _ _ _ _ lt, ih lt.le state before, step, read_inc committed]
    simp only [wordBit, BitVec.getLsbD_xor, Protocol.Tables.ofBool_xor, Protocol.Tables.rdWa,
      Protocol.Tables.store, read, stored.rd, stored.store, store_digit, Run.one_add_ofBool,
      Run.ofBool_getLsbD_ite, ← regOf_eq stored.rd_lt]
    by_cases eq : r.val = row.rd.toNat <;> cases Bytecode.stores row <;>
      simp [eq, Protocol.Tables.ofBool]

include runs in
/-- The native register reads recover the operands and destination of a committed record.
The advice is the only field truncated by the commitment. -/
private theorem recoverFields (record : Constraints.Run.MRecord) (member : record ∈ ms) :
    record.committed.virtualize tab plan.widths plan.pub
      (enc.integerInTrace record member) = record.withCommittedAdvice := by
  let j : Fin (2 ^ plan.logT) := ⟨record.cycle, enc.integerInTrace record member⟩
  obtain ⟨state, before⟩ := Run.run_prefix _ _ _ _ runs j.isLt.le
  obtain ⟨instr, row, base, parts, fetch, lower, ob, _, _, committed, records, _⟩ :=
    enc.cycles j state before
  obtain ⟨_, _, stored, read⟩ := storedFetch (plan := plan) (win := win) valid _ _ _ _ _ fetch lower committed
  have get (x : BitVec 8) (hx : x.toNat < 32) (b : Fin 64) :
      ∑ u : Fin 32, (Protocol.Tables.ofBool (decide (u.val = x.toNat)) : ZMod 2) *
        regVal plan.widths (boolTable tab) plan.pub u b j =
          wordBit (state.read (x.setWidth 5)) b := by
    simp only [Protocol.Tables.ofBool, decide_eq_true_eq]
    rw [Run.sum_indicator _ _ hx, regVal_eq_regAt,
      registerHistory (plan := plan) valid enc _ b j.val j.isLt.le state before, (regOf_eq hx _).mp rfl]
  have here : record ∈ mRecordsAt ms j.val := by simp [mRecordsAt, j, member]
  split at records
  · rename_i op active
    obtain ⟨flags, single⟩ := records
    rw [single, List.mem_singleton] at here
    have decoded := Run.laneParts_committedRow plan.widths valid.admissible
      tab j _ _ committed ob.ramIndex ob.pos
    have recovered := Constraints.Run.virtualize_record j op base
      (encodeIntegerFields op base.rs1Value base.rs2Value)
      (pub := plan.pub) (widths := plan.widths) (table := tab) (by
        dsimp only [Protocol.laneBase]
        refine ⟨Run.Sound.wordOf_eq_of_bits fun b => ?_, Run.Sound.wordOf_eq_of_bits fun b => ?_,
          Run.Sound.wordOf_eq_of_bits fun b => ?_⟩
        · simp only [Protocol.Tables.rs1, Protocol.Tables.rs1Ra, read, stored.rs1, ob.rs1]
          exact get _ stored.rs1_lt b
        · simp only [Protocol.Tables.rs2, Protocol.Tables.rs2Ra, read, stored.rs2, ob.rs2]
          exact get _ stored.rs2_lt b
        · simp only [Protocol.Tables.rdPre, Protocol.Tables.rdWa, read, stored.rd, get _ stored.rd_lt,
            Protocol.Tables.store, stored.store, store_digit, read_inc committed, ob.rdWrite, ob.rdPre]
          simp only [wordBit, BitVec.getLsbD_xor, Protocol.Tables.ofBool_xor]
          cases Bytecode.stores row <;> simp [Protocol.Tables.ofBool, CharTwo.add_self_eq_zero])
      (by rw [decoded]; exact flags)
    have transfer (a b : Constraints.Run.MRecord) (eq : a = b)
        (ha : a.cycle < 2 ^ plan.logT) (hb : b.cycle < 2 ^ plan.logT)
        (restored : a.committed.virtualize tab plan.widths plan.pub ha =
          a.withCommittedAdvice) :
        b.committed.virtualize tab plan.widths plan.pub hb = b.withCommittedAdvice := by
      subst b
      exact restored
    exact transfer _ _ here.symm j.isLt _ recovered
  · rw [records] at here
    contradiction

end Registers

include runs native

/-- Each active cycle has just its encoded record, with the native position and flags. -/
private theorem cycleRecords (j : Fin (2 ^ plan.logT)) :
    let row := plan.row w j
    let parts := Protocol.laneParts (plan.native w) plan.widths j
    (row.variant ≠ some .ADVICE ∧ mRecordsAt ms j = []) ∨
    ∃ r : Constraints.Run.MRecord, mRecordsAt ms j = [r] ∧
      row.variant = some .ADVICE ∧ row.mode = some (.mul r.op) ∧ row.imm.toNat = MOpcode.index r.op ∧
      r.rd = MOpcode.eval r.op r.rs1 r.rs2 ∧ r.fields = encodeIntegerFields r.op r.rs1 r.rs2 ∧
      r.fields.writeTo parts = parts := by
  obtain ⟨state, ran⟩ := Run.run_prefix _ _ _ _ runs j.isLt.le
  obtain ⟨instr, row, base, parts, fetch, lower, obligations, _, result, stored, records, _⟩ :=
    enc.cycles j state ran
  have fetched : plan.row w j = row := by
    obtain ⟨k, address, stores, read⟩ := storedFetch (plan := plan) (win := win) valid
      j _ instr row parts fetch lower stored
    rw [← address] at lower
    unfold ConfiguredLayout.row
    rw [native.row plan.pub plan.configuration]
    exact Constraints.Run.laneRow_of_storesRow _ _ _ _ _ k instr _ _ lower stores read
  have decoded := Run.laneParts_committedRow _ valid.admissible _ _ _ _ stored
    obligations.ramIndex obligations.pos
  have code := Integer.HonestPlacement.lowerAdvice lower
  dsimp only
  rw [fetched]
  cases active : Constraints.Run.activeMOp instr with
  | none =>
    rw [active] at records code
    exact .inl ⟨code, records⟩
  | some op =>
    rw [active] at records code
    obtain ⟨advice, mode, imm⟩ := code
    refine .inr ⟨_, records.2, advice, mode, imm, ?_, rfl, ?_⟩
    · rw [Configured.IntegerRecord, mode] at result
      cases op <;> exact result
    · rw [native.parts, decoded]
      exact records.1

/-- A record in the run is the sole M record at its cycle and carries the machine result. -/
private theorem recordFacts (record : Constraints.Run.MRecord) (member : record ∈ ms)
    (cycle : Fin (2 ^ plan.logT)) (points : record.cycle = cycle.val) :
    let row := plan.row w cycle
    let parts := Protocol.laneParts (plan.native w) plan.widths cycle
    mRecordsAt ms cycle = [record] ∧ row.variant = some .ADVICE ∧
      row.mode = some (.mul record.op) ∧ row.imm.toNat = MOpcode.index record.op ∧
      record.rd = MOpcode.eval record.op record.rs1 record.rs2 ∧
      record.fields = encodeIntegerFields record.op record.rs1 record.rs2 ∧
      record.fields.writeTo parts = parts := by
  have present : record ∈ mRecordsAt ms cycle :=
    List.mem_filter.mpr ⟨member, beq_iff_eq.mpr points⟩
  rcases cycleRecords (plan := plan) (w := w) valid enc runs native cycle with ⟨_, empty⟩ | ⟨r, single, facts⟩
  · simp [empty] at present
  · rw [single, List.mem_singleton] at present
    subst r
    exact ⟨single, facts⟩

end Execution

include enc native in
/-- Committing an encoded record removes no advice bits. -/
private theorem restoreRecord (record : Constraints.Run.MRecord) (member : record ∈ ms)
    (encoded : record.fields = encodeIntegerFields record.op record.rs1 record.rs2)
    (recovered : record.committed.virtualize tab plan.widths plan.pub
      (enc.integerInTrace record member) = record.withCommittedAdvice) :
    record.committed.virtualize (plan.native w) plan.widths plan.pub
      (enc.integerInTrace record member) = record := by
  have bound : record.fields.advice.toNat < 2 ^ Constraints.Run.MOp.width record.op := by
    rw [encoded]
    cases record.op with
    | inl op => exact BitVec.isLt _
    | inr op => exact Integer.HonestPlacement.wordAdvice op _ _
  have unchanged : record.committed.advice.setWidth 64 = record.fields.advice := by
    apply BitVec.eq_of_toNat_eq
    simp only [Constraints.Run.MRecord.committed, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt record.fields.advice.isLt]
  have same : record.committed.virtualize (plan.native w) plan.widths plan.pub
      (enc.integerInTrace record member) = record.committed.virtualize
        tab plan.widths plan.pub (enc.integerInTrace record member) := by
    simp only [Constraints.Run.CommittedMRecord.virtualize,
      (native.words plan.pub rs).1, native.parts]
  rw [same, recovered, Constraints.Run.MRecord.withCommittedAdvice, unchanged]

section Ranks

include decoded

/-- Decoding a class permutes the committed parts of its records. -/
private theorem decodedPerm (op : MOpcode) :
    (plan.decoded w op).Perm
      ((ms.filter fun record => decide (record.op = op)).map
        Constraints.Run.MRecord.committed) := by
  have perm := decoded.filter (fun record => decide (record.op = op))
  rw [List.filter_map] at perm
  exact perm

include counts

/-- Each live class has precisely its public number of decoded entries. -/
private theorem decodedLength (op : MOpcode) :
    (plan.decoded w op).length = plan.layout.counts op := by
  rw [(decodedPerm (plan := plan) (w := w) decoded op).length_eq, List.length_map, counts op]

/-- A live local index decodes the committed part of a run record of that opcode. -/
private theorem readLocal (op : MOpcode) (index : ℕ) (live : index < plan.layout.counts op) :
    ∃ record ∈ ms, record.op = op ∧
      (plan.decoded w op)[index]? = some record.committed := by
  have bound : index < (plan.decoded w op).length := by
    rwa [decodedLength (plan := plan) (w := w) decoded counts]
  obtain ⟨record, member, same⟩ := List.mem_map.mp
    ((decodedPerm (plan := plan) (w := w) decoded op).mem_iff.mp (List.getElem_mem bound))
  obtain ⟨member, opEq⟩ := List.mem_filter.mp member
  exact ⟨record, member, of_decide_eq_true opEq, by rw [same, List.getElem?_eq_getElem bound]⟩

end Ranks

/-- A decoded pointer follows the rank lookup to the original in-range cycle. -/
private theorem followRank {rank index : ℕ} {op : MOpcode} {record : Constraints.Run.CommittedMRecord}
    (found : plan.rankRecord rank = some (op, index))
    (decoded : (plan.decoded w op)[index]? = some record)
    (cycle : Fin (2 ^ plan.logT)) (points : record.cycle = cycle.val) :
    plan.rankCycle w rank = some cycle := by
  simp [ConfiguredLayout.rankCycle, found, decoded, points,
    cycle.isLt]

section Checks

include valid enc runs native decoded counts

/-- Follow a live rank to the unique cycle of its record. This reads the
same virtual operands, flags and encoded advice as the machine. -/
private theorem readRank (rank : ℕ) (live : rank < plan.liveRecords) :
    ∃ (opcode : MOpcode) (index : ℕ) (record : Constraints.Run.MRecord)
      (cycle : Fin (2 ^ plan.logT)) (hCycle : record.committed.cycle < 2 ^ plan.logT),
      plan.rankRecord rank = some (opcode, index) ∧ index < plan.layout.counts opcode ∧
      plan.rankCycle w rank = some cycle ∧ record ∈ ms ∧
      record.op = opcode ∧ record.cycle = cycle.val ∧
      (plan.decoded w opcode)[index]? = some record.committed ∧
      record.committed.virtualize (plan.native w) plan.widths plan.pub hCycle = record ∧
      plan.recordsOf w opcode index = classRecord record ∧
      (plan.row w cycle).mode = some (.mul opcode) ∧
      record.fields = encodeIntegerFields opcode record.rs1 record.rs2 ∧
      record.fields.writeTo (Protocol.laneParts (plan.native w) plan.widths cycle) =
        Protocol.laneParts (plan.native w) plan.widths cycle := by
  have ranks := (Integer.HonestPlacement.rankEnumeration plan).2
  obtain ⟨op, index, found, bound⟩ := ranks rank live
  obtain ⟨record, member, rfl, lookup⟩ := readLocal (plan := plan) (w := w) decoded counts op index bound
  let cycle : Fin (2 ^ plan.logT) := ⟨record.cycle, enc.integerInTrace record member⟩
  obtain ⟨_, _, mode, _, _, encoded, written⟩ := recordFacts (plan := plan) (w := w) valid enc runs native record member cycle rfl
  have inTrace : record.committed.cycle < 2 ^ plan.logT := cycle.isLt
  have restored := restoreRecord (plan := plan) (w := w) enc native record member encoded
    (recoverFields (plan := plan) valid enc runs record member)
  refine ⟨record.op, index, record, cycle, inTrace, found, bound,
    followRank (plan := plan) (w := w) found lookup cycle rfl, member, rfl, rfl, lookup, restored,
    ?_, mode, encoded, written⟩
  simp only [ConfiguredLayout.recordsOf, lookup, dite_eq_left inTrace, restored]

/-- A live record satisfies the integer and sparse relations for its class. -/
private theorem liveChecks (op : MOpcode) (index : ℕ) (live : index < plan.layout.counts op) :
    MRecordChecks op (plan.recordsOf w op index) := by
  have unique := (Integer.HonestPlacement.rankEnumeration plan).1
  have reads := readRank (plan := plan) (w := w) valid enc runs native decoded counts
  obtain ⟨rank, found, _⟩ := unique op index live
  obtain ⟨_, _, record, cycle, _, atRank, _, _, member, rfl, points, _, _, placed, _, encoded, _⟩ :=
    reads rank rank.isLt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans atRank))
  have result := (recordFacts (plan := plan) (w := w) valid enc runs native record member cycle points).2.2.2.2.1
  rw [placed]
  simp only [classRecord, result, encoded]
  exact encodedChecks record.cycle record.op record.rs1 record.rs2

/-- The same vector supplies the front and all sparse comparisons. -/
private theorem checks :
    IntegerEquationsHold plan.system (plan.witnessBits w) ∧
    ∀ op index, index < plan.layout.counts op → SparseChecksHold op (plan.recordsOf w op index) := by
  have ok := liveChecks (plan := plan) (w := w) valid enc runs native decoded counts
  exact ⟨(mLayout_equations_iff_classEquations plan.layout plan.admitted plan.bounded
    (plan.recordsOf w)).mpr (fun op i live => (ok op i live).1),
    fun op i live => (ok op i live).2⟩

end Checks

open private Integer.HonestPlacement.sum_unique_rank Integer.HonestPlacement.packWord
  Integer.HonestPlacement.indicator_eq from BinaryJoltQed.Piop.Integer.Proofs.Placement

section Coverage

include valid enc runs native decoded

/-- Filtering by class and permuting the committed records preserves distinct cycle pointers. -/
private theorem decodedDistinct (op : MOpcode) :
    ((plan.decoded w op).map Constraints.Run.CommittedMRecord.cycle).Nodup := by
  have distinct : (ms.map Constraints.Run.MRecord.cycle).Nodup := by
    apply List.nodup_iff_count_eq_one.mpr
    intro cycle present
    obtain ⟨record, member, rfl⟩ := List.mem_map.mp present
    have single := (recordFacts (plan := plan) (w := w) valid enc runs native record member
      ⟨record.cycle, enc.integerInTrace record member⟩ rfl).1
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    change (mRecordsAt ms record.cycle).length = 1
    rw [single]
    rfl
  rw [((decodedPerm (plan := plan) (w := w) decoded op).map _).nodup_iff, List.map_map]
  exact distinct.sublist (List.filter_sublist.map Constraints.Run.MRecord.cycle)

include counts

/-- The sole record at an advice cycle has a unique global rank even after decoding. -/
private theorem uniquePointer (cycle : Fin (2 ^ plan.logT)) (record : Constraints.Run.MRecord)
    (single : mRecordsAt ms cycle = [record]) :
    ∃! rank : Fin plan.liveRecords, plan.rankCycle w rank = some cycle := by
  have present : record ∈ mRecordsAt ms cycle := by simp [single]
  obtain ⟨member, points⟩ := List.mem_filter.mp present
  have listed : record.committed ∈ plan.decoded w record.op :=
    (decodedPerm (plan := plan) (w := w) decoded _).mem_iff.mpr (List.mem_map.mpr
      ⟨record, List.mem_filter.mpr ⟨member, decide_eq_true rfl⟩, rfl⟩)
  obtain ⟨index, lookup⟩ := List.mem_iff_getElem?.mp listed
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp lookup
  have live := (decodedLength (plan := plan) (w := w) decoded counts record.op) ▸ bound
  have unique := (Integer.HonestPlacement.rankEnumeration plan).1
  have reads := readRank (plan := plan) (w := w) valid enc runs native decoded counts
  obtain ⟨rank, found, onlyRank⟩ := unique record.op index live
  refine ⟨rank, followRank (plan := plan) (w := w) found lookup cycle (beq_iff_eq.mp points), ?_⟩
  intro other follows
  obtain ⟨op, i, r, t, _, atRank, _, pointer, mem, rfl, time, atLocal, _⟩ := reads other other.isLt
  obtain rfl := Option.some.inj (pointer.symm.trans follows)
  have same := (recordFacts (plan := plan) (w := w) valid enc runs native r mem _ time).1.symm.trans single
  obtain rfl := List.cons.inj same |>.1
  obtain ⟨bound', atIndex'⟩ := List.getElem?_eq_some_iff.mp atLocal
  have sameIndex : i = index := by
    apply ((decodedDistinct (plan := plan) (w := w) valid enc runs native decoded r.op).getElem_inj (i := i) (j := index)
      (hi := by simpa using bound') (hj := by simpa using bound)).mp
    rw [List.getElem_map, List.getElem_map, atIndex, atIndex']
  exact onlyRank other (sameIndex ▸ atRank)

/-- The live one-hot rows sum to the advice selector, without any contribution from padding. -/
private theorem coverage {logRecords : ℕ} (fits : plan.liveRecords ≤ 2 ^ logRecords)
    (cycle : Fin (2 ^ plan.logT)) :
    (∑ rank : Fin (2 ^ logRecords), if rank.val < plan.liveRecords then
      if plan.rankCycle w rank = some cycle then (1 : Verifier.Transcript.F128) else 0
      else 0) = if (plan.row w cycle).variant = some .ADVICE then 1 else 0 := by
  rcases cycleRecords (plan := plan) (w := w) valid enc runs native cycle with ⟨inactive, empty⟩ | ⟨record, single, active, _⟩
  · rw [ite_eq_right inactive]
    apply Finset.sum_eq_zero
    intro rank _
    split
    · rename_i live
      obtain ⟨_, _, record, time, _, _, _, pointer, member, _, points, _⟩ :=
        readRank (plan := plan) (w := w) valid enc runs native decoded counts rank live
      apply ite_eq_right
      intro eq
      have present : record ∈ mRecordsAt ms time :=
        List.mem_filter.mpr ⟨member, beq_iff_eq.mpr points⟩
      rw [Option.some.inj (pointer.symm.trans eq), empty] at present
      exact List.not_mem_nil present
    · rfl
  · rw [ite_eq_left active]
    exact Integer.HonestPlacement.sum_unique_rank fits (fun rank => plan.rankCycle w rank = some cycle)
      (uniquePointer (plan := plan) (w := w) valid enc runs native decoded counts cycle record single)

end Coverage

include valid enc runs native in
/-- Placing the native columns preserves the bytecode row selected on each cycle. -/
private theorem selected (R : Type) [Field R] [CharP R 2] (logT : ℕ) (widths : ChunkWidths)
    (trace : Fin (2 ^ logT) → Fin 256 → Bool)
    (lengthEq : logT = plan.logT) (widthsEq : widths = plan.widths)
    (traceEq : ∀ cycle (column : Fin 256), column.val < usedColumns plan.widths →
      trace cycle column = plan.native w (Fin.ofNat _ cycle.val) column) :
    Protocol.BytecodeRowSelected widths (fun j c => (Protocol.Tables.ofBool (trace j c) : R)) := by
  subst logT widths
  have agree : Constraints.Run.NativeAgree plan.widths trace tab := by
    intro j c hc
    rw [traceEq j c hc, show Fin.ofNat (2 ^ plan.logT) j.val = j from
      Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    exact native j c hc
  intro cycle
  rw [(agree.reads R).fetchEq]
  obtain ⟨state, before⟩ := Run.run_prefix _ _ _ _ runs cycle.isLt.le
  obtain ⟨_, _, _, parts, _, _, _, _, _, stored, _⟩ := enc.cycles cycle state before
  have hot : ∀ c ∈ bytecodeChunks plan.widths, Protocol.Tables.OneHot (tab cycle) c.1 c.2 := by
    rw [stored]
    exact (Run.encodes_committedRow_bytecode _ valid.admissible _ _).oneHot
  obtain ⟨bound, fetch⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := R)
    plan.widths tab cycle hot
  exact ⟨⟨_, bound⟩, fetch⟩

/-- Transporting the trace and public rows along the admitted dimensions preserves decoding. -/
private theorem fetched (logT : ℕ) (widths : ChunkWidths) (trace : Fin (2 ^ logT) → Fin 256 → Bool)
    (rows : Protocol.Tables.PublicRows (Protocol.Tables.logKRam widths)
      (Protocol.Tables.logKBytecode widths))
    (lengthEq : logT = plan.logT) (widthsEq : widths = plan.widths)
    (traceEq : ∀ cycle (column : Fin 256), column.val < usedColumns plan.widths →
      trace cycle column = plan.native w (Fin.ofNat _ cycle.val) column)
    (rowsEq : HEq rows plan.pub) (time : Fin (2 ^ logT)) :
    Constraints.Run.laneRow plan.configuration trace widths rows time =
      plan.row w (Fin.cast (congrArg (2 ^ ·) lengthEq) time) := by
  subst logT widths
  have agree : Constraints.Run.NativeAgree plan.widths trace (plan.native w) := by
    intro j c hc
    rw [traceEq j c hc, show Fin.ofNat (2 ^ plan.logT) j.val = j from
      Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  rw [eq_of_heq rowsEq, agree.row plan.pub plan.configuration]
  rfl

include valid enc runs native decoded counts in
/-- One live pointer per advice cycle gives both membership at each rank
and parity coverage at every native cycle. -/
private theorem bridge {bundle : OracleBundle} (view : Bridge.BridgeView bundle)
    (data : bundle.Data) (placed : plan.placedBridge w view data) :
    plan.BridgeHolds w view data ∧ Bridge.BytecodeSelected view data := by
  obtain ⟨traceLength, widths, configured, publicRows, trace, census, tiles, _, stored⟩ := placed
  have live : view.live = plan.liveRecords := by
    rw [view.live_eq, census]
    rfl
  have countEq := decodedLength (plan := plan) (w := w) decoded counts
  have reads := readRank (plan := plan) (w := w) valid enc runs native decoded counts
  let time := Fin.cast (congrArg (2 ^ ·) traceLength)
  let slot := Fin.cast (congrArg (2 ^ ·) traceLength.symm)
  have bytecode : Bridge.BytecodeSelected view data :=
    selected (plan := plan) (w := w) valid enc runs native Verifier.Transcript.F128 _ _ _ traceLength widths trace
  have sources (t : Fin (2 ^ view.logT)) :
      view.adviceTable data t = (if (plan.row w (time t)).variant = some .ADVICE
        then 1 else 0) ∧
      view.sourceTable view.registration.adviceSource data ⟨0, Nat.two_pow_pos _⟩ t =
        view.adviceTable data t ∧
      (∑ bit, Bridge.bitPacking bit * view.sourceTable view.registration.immSource data bit t) =
        Bridge.rawField (plan.row w (time t)).imm.toNat := by
    have row : view.fetchedRow data t = plan.row w (time t) := by
      unfold Bridge.BridgeView.fetchedRow
      rw [configured]
      exact fetched (plan := plan) (w := w) _ _ _ _ traceLength widths trace publicRows t
    obtain ⟨advice, imm⟩ := bridge_fetch view data bytecode t
    rw [row] at advice imm
    refine ⟨by simpa only [boolField, decide_eq_true_eq] using advice, ?_, ?_⟩
    · rw [Bridge.BridgeView.sourceTable, view.registration.advice_eq]
      rfl
    · rw [← Integer.HonestPlacement.packWord]
      apply Finset.sum_congr rfl
      intro bit _
      rw [Bridge.BridgeView.sourceTable, view.registration.imm_eq, imm, Bridge.bitValue,
        BitVec.testBit_toNat]
      rfl
  have code (rank : Fin (2 ^ view.logRecords)) (op : MOpcode) (index : ℕ)
      (found : plan.rankRecord rank = some (op, index)) :
      view.registration.recordCode rank = op.index.val := by
    have same : view.registration.placement.recordAt rank = plan.rankRecord rank := by
      rw [Bridge.RecordPlacement.recordAt, tiles]
      rfl
    rw [Bridge.Registration.recordCode, same, found]
  have indicator (rank : Fin (2 ^ view.logRecords)) (cycle : Fin (2 ^ plan.logT))
      (active : rank.val < plan.liveRecords)
      (pointer : plan.rankCycle w rank = some cycle) :=
    Integer.HonestPlacement.indicator_eq view data rank (slot cycle) (stored rank cycle active pointer)
  refine ⟨⟨traceLength, live, countEq, ?_, sources, fun _ _ _ _ => rfl, ?_, ?_⟩, bytecode⟩
  · intro rank active
    rw [live] at active
    obtain ⟨op, index, record, cycle, inTrace, found, bound, pointer, _, _, points, decoded, _⟩ :=
      reads rank active
    refine ⟨op, index, record.committed, found, bound, decoded, code rank op index found, inTrace, ?_⟩
    intro t
    simp only [indicator rank cycle active pointer, Fin.ext_iff, slot, Fin.val_cast,
      Constraints.Run.MRecord.committed, points]
  · intro rank active
    rw [live] at active
    obtain ⟨op, index, record, cycle, _, found, _, pointer, member, same, points, _⟩ :=
      reads rank active
    obtain ⟨_, advice, _, imm, _⟩ := recordFacts (plan := plan) (w := w) valid enc runs native record member cycle points
    rw [same] at imm
    have pull (source : Fin view.sourceCount) (bit : Fin (2 ^ Bridge.wordBits)) :
        view.virtualSource source data rank bit = view.sourceTable source data bit (slot cycle) := by
      simp only [Bridge.BridgeView.virtualSource, Bridge.BridgeView.recordBit,
        indicator rank cycle active pointer, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rfl
    obtain ⟨selector, flag, packed⟩ := sources (slot cycle)
    have back : time (slot cycle) = cycle := Fin.ext rfl
    rw [back, advice, ite_eq_left rfl] at selector
    rw [back, imm] at packed
    simp only [pull, flag, selector, packed, code rank op index found, and_self]
  · intro t
    rw [(sources t).1, ← coverage (plan := plan) (w := w) valid enc runs native decoded counts
      (live ▸ view.live_le) (time t)]
    unfold Bridge.liveCountTable
    apply Finset.sum_congr rfl
    intro rank _
    rw [live]
    split
    · next active =>
        obtain ⟨_, _, _, cycle, _, _, _, pointer, _⟩ := reads rank active
        simp only [indicator rank cycle active pointer, pointer, Option.some.injEq,
          Fin.ext_iff, time, slot, Fin.val_cast, eq_comm]
    · rfl

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRecords
