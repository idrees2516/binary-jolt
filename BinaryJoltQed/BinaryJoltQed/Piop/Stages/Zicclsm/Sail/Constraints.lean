import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Equations
import BinaryJoltQed.Piop.Stages.Zicclsm.LaneQuiet
import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Piop.Stages.Zicclsm.RoutedColumns
import BinaryJoltQed.Constraints.Run.Proofs.ZeroRegister
import BinaryJoltQed.Constraints.Run.Proofs.ControlRow
import BinaryJoltQed.Run.Statements.Common

/-!
# The whole-run constraint entries of a mask-2 proof

The Sail lift of a configured proof consumes the ideal entries `Constraints.Run.ConstraintEquations`
on a record list. This file proves them for a mask-2 proof from its input claims `ZicclsmPre`, on
the rebuilt straddle records (`ZicclsmAdmitted.straddleRecords`).

* **Routed witness.** The input claims route the lane witness through the reading of the decoded
  rows (`ZicclsmAdmitted.readingOf`). Its counts are the family counts of the rebuilt records
  (`ZicclsmAdmitted.readingOf_count`), and under `Crossing.DeltasMatch` its increments are their
  record updates. So the mask-2 routed witness is `Constraints.Run.routedWitness` on the rebuilt
  records (`zicclsmLaneWitness_readingOf`), and the canonical lane tensor gives the routing
  identity (`Constraints.Run.canonical_lane_routes_correct`).
* **Lane rows.** The record parity of the straddle records entry cancels the crossing term, and
  the vanishing lane residual of the input claims then gives the lane relation on
  `Constraints.Run.laneBase`, with the record-aware RAM read.
* **Crossing loads.** Without the load family no cycle fetches a crossing load
  (`crossingLoadsAdmitted_of_zicclsmPre`).
* **Fetched rows.** Row 1 of the residual makes every fetched row valid, so it stores a bytecode
  row (`zicclsmRowsStored_of_residual`); the admission makes it the lowering of a source
  instruction (`zicclsmRowsLowered`), and the lane relation then keeps `x0` at zero
  (`zicclsmRegisterZero_of_lanes`).
* **No family.** With no declared family there is no record. With one-hot constraint chunks,
  row 4 of the residual then clears the crossing bit of every cycle
  (`zicclsmQuietWithoutFamilies_of_residual`).
* **The other entries** come from the native input claims, from one-hot chunks and a stored
  fetched row, or hold for every table.

## Main definitions

* `ZicclsmRowsStored`: every cycle fetches a stored public row.
* `ZicclsmRowsLowered`: every valid public row lowers a source instruction.
* `ZicclsmRegisterZero`: register `x0` holds zero at every cycle.

## Main statements

* `zicclsmLaneWitness_readingOf`: the mask-2 routed witness is the configured routed witness of
  the rebuilt records.
* `zicclsmRowsLowered`: the admission lowers every valid public row.
* `zicclsmRowsStored_of_residual`, `zicclsmRegisterZero_of_lanes`,
  `zicclsmQuietWithoutFamilies_of_residual`: the three facts above from one-hot chunks and the
  vanishing residual.
* `zicclsmPre_constraintEquations`: the whole-run constraint entries of a mask-2 proof.

## References

* `crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474): the
  mask-2 lane tensor.
* `crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect`: the crossing
  toggle of control bit 3.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Bytecode (BytecodeRow Variant)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

/-! ## The routed witness on the rebuilt records -/

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The mask-2 sources on the reading are the configured sources of the rebuilt records**,
when every committed store $\Delta$ is the increment of its rebuilt record: the Variant router
reads the family counts, and the Memory router reads the RAM history with the record updates.
`crates/binary-jolt-verifier/src/public/routes/source_list.rs::source_words_for` -/
theorem zicclsmSource_readingOf
    (deltas : Crossing.DeltasMatch bits adm.widths adm.pub (adm.crossingRows rows))
    (r : Tables.LaneRouter)
    (s : Fin (2 ^ Constraints.Run.sourceBits zicclsmConfiguration.zicclsm r))
    (j : Fin (2 ^ adm.layout.logT)) :
    zicclsmSource adm bits (adm.readingOf rows) r s j =
      Constraints.Run.source adm.widths (bitsField bits) (adm.straddleRecords bits rows) adm.pub
        true adm.occupancy.hasLoad r s j := by
  cases r with
  | variant =>
    simp only [zicclsmSource, Constraints.Run.source, adm.readingOf_count bits rows]
    rfl
  | memory =>
    simp only [zicclsmSource, Constraints.Run.source, zicclsmRamRead, zicclsmRamVal,
      Constraints.Run.ramRead, Constraints.Run.ramVal,
      adm.readingOf_increment_eq_records bits rows deltas]
  | shift => rfl
  | compare => rfl
  | branch => rfl

/-- **The mask-2 routed witness on the reading is the configured routed witness** of the rebuilt
records under `zicclsmRoutes`, when every committed store $\Delta$ is the increment of its
rebuilt record. -/
theorem zicclsmLaneWitness_readingOf
    (deltas : Crossing.DeltasMatch bits adm.widths adm.pub (adm.crossingRows rows)) :
    zicclsmLaneWitness adm bits (adm.readingOf rows) =
      Constraints.Run.routedWitness adm.widths (bitsField bits) (adm.straddleRecords bits rows)
        adm.pub (zicclsmRoutes adm) := by
  funext c j
  unfold zicclsmLaneWitness Constraints.Run.routedWitness
  rw [add_left_inj]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun h _ => ?_
  rw [adm.zicclsmSource_readingOf bits rows deltas]
  rfl

/-- **With no declared family there is no rebuilt record**: every crossing row is a live rank of
a declared family. -/
theorem straddleRecords_eq_nil (none : adm.occupancy.any = false) :
    adm.straddleRecords bits rows = [] := by
  obtain ⟨load, store⟩ := adm.records_eq_none_of_any_eq_false none
  refine List.eq_nil_iff_forall_not_mem.mpr fun record mem => ?_
  obtain ⟨row, hrow, -⟩ := List.mem_filterMap.mp mem
  rcases List.mem_append.mp hrow with live | live <;>
  · obtain ⟨m, hm, -⟩ := adm.familyLive_mem live
    simp [ZicclsmOccupancy.records, load, store] at hm

end ZicclsmAdmitted

/-! ## Routing and lane rows -/

section Routing

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)

/-- **Every cycle fetches a stored public row**: the bytecode chunks of each cycle select a row
`k` that stores some bytecode row under mask 2 (`zicclsmRowsStored_of_residual`). Rust zeroes
invalid rows in `crates/binary-jolt-verifier/src/public/bytecode.rs::packed_columns`
(lines 33-83). -/
def ZicclsmRowsStored : Prop :=
  ∀ j : Fin (2 ^ adm.layout.logT),
    ∃ (k : Fin (2 ^ adm.layout.logKBytecode)) (row : BytecodeRow),
    Layout.bytecodeIndex adm.widths (bits j) = k.val ∧
      Constraints.Run.StoresRow zicclsmConfiguration adm.pub k row

/-- **Every valid public row is the lowering of a source instruction**: each valid row `k`
stores the mask-2 lowered row of some instruction at its PC. This is
`Constraints.Run.ListsProgram` without naming the program (`zicclsmRowsLowered` proves it).
Rust computes the public rows of a public program by lowering it
(`crates/binary-jolt-verifier/src/program.rs:193-206`, `PublicProgram::lower`). -/
def ZicclsmRowsLowered : Prop :=
  ∀ k : Fin (2 ^ adm.layout.logKBytecode), adm.pub.valid k = true → ∃ i row,
    Rv64i.Configured.lower zicclsmConfiguration adm.lowestAddress.toBitVec (adm.pub.pc k) i =
      some row ∧ Constraints.Run.StoresRow zicclsmConfiguration adm.pub k row

/-- **The admission lowers every valid public row**: the admitted program lists only lowered
rows of source instructions (`ZicclsmAdmitted.sourceRows`); the row listing also records that
each such instruction has an even offset, which this statement does not need. -/
theorem zicclsmRowsLowered : ZicclsmRowsLowered adm := fun k valid =>
  let ⟨i, row, _, lower, stored⟩ := adm.sourceRows k valid
  ⟨i, row, lower, stored⟩

/-- **Register `x0` holds zero at every cycle**: every bit of register zero in the register
history is zero (`zicclsmRegisterZero_of_lanes`).
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
def ZicclsmRegisterZero : Prop :=
  ∀ (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)),
    Tables.regVal adm.widths (bitsField bits) adm.pub 0 i j = 0

variable {adm} {bits}

/-- **A vanishing row-1 residual fetches a stored row at every cycle**: on one-hot chunks, row 1
of the lane residual makes the fetched row valid (`Constraints.Run.validSelection`), and the
encoded public rows of the admission make a valid row store a bytecode row. -/
theorem zicclsmRowsStored_of_residual
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    {records : List StraddleRecord}
    (zero : ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) records adm.pub
        (zicclsmRoutes adm)) i j = 0) :
    ZicclsmRowsStored adm bits := fun j =>
  Constraints.Run.storedSelection adm.encoded bits records (zicclsmRoutes adm) j (hot j)
    (zero 1 j)

/-- **Every cycle fetches the lowering of a source instruction**: as in
`zicclsmRowsStored_of_residual` the fetched row is valid, and the admission makes a valid row the
lowered row of an instruction at its PC (`zicclsmRowsLowered`). -/
theorem zicclsmRowsLowered_selection
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    {records : List StraddleRecord}
    (zero : ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) records adm.pub
        (zicclsmRoutes adm)) i j = 0) (j : Fin (2 ^ adm.layout.logT)) :
    ∃ (k : Fin (2 ^ adm.layout.logKBytecode)) (i : Rv64i.Instr) (row : BytecodeRow),
      Layout.bytecodeIndex adm.widths (bits j) = k.val ∧
      Rv64i.Configured.lower zicclsmConfiguration adm.lowestAddress.toBitVec (adm.pub.pc k) i =
        some row ∧ Constraints.Run.StoresRow zicclsmConfiguration adm.pub k row := by
  obtain ⟨bound, read⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) adm.widths bits j
    (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
  obtain ⟨i, row, lower, stored⟩ := zicclsmRowsLowered adm _
    (Constraints.Run.validSelection adm.encoded bits records (zicclsmRoutes adm) j ⟨_, bound⟩ read
      (zero 1 j))
  exact ⟨_, i, row, rfl, lower, stored⟩

/-- **Register `x0` holds zero** once the lane relation holds at every cycle: each cycle fetches
the lowering of a source instruction (`zicclsmRowsLowered_selection`), so each write to `x0` is
gated off by a store row or discarded (`Constraints.Run.regVal_zero_of_lowered`). -/
theorem zicclsmRegisterZero_of_lanes
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    {records : List StraddleRecord}
    (zero : ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) records adm.pub
        (zicclsmRoutes adm)) i j = 0)
    (lanes : Constraints.Run.LaneRowsHold zicclsmConfiguration adm.widths (bitsField bits)
      records adm.pub adm.lowestAddress.toBitVec) :
    ZicclsmRegisterZero adm bits := by
  obtain ⟨B, embed, holds⟩ := lanes
  cases boolBits_eq_of_embed (R := F128) (b₁ := bits) embed
  exact Constraints.Run.regVal_zero_of_lowered zicclsmConfiguration_lines hot
    (zicclsmRowsLowered_selection hot zero) holds

/-- **With no declared family no cycle crosses a word**, from one-hot constraint chunks (`hot`)
and the vanishing routed lane residual on the rebuilt records (`zero`). With no family there is
no rebuilt record. The chunks and row 1 of the residual make the fetched row a stored row
(`zicclsmRowsStored_of_residual`), and with the chunks and that row the routed control bit 3 is
the crossing bit alone (`Constraints.Run.canonical_crossing_control`, which needs no restriction
on crossing loads). Every routed column is a bit (`Constraints.Run.Routing.witness_map`), so the
vanishing row 4 clears that control bit (`Constraints.Run.controlColumn_eq_zero_of_laneResidual`).
`ZicclsmAdmitted.quiet_of_pre` takes `hot` from `zicclsmNativePre_oneHot`. Rust
toggles the crossing bit and both count sources into control bit 3 in
`crates/binary-jolt-verifier/src/public/routes/builder.rs:133-146` (`Builder::collect`). -/
theorem zicclsmQuietWithoutFamilies_of_residual
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    {rows : StraddleRows}
    (zero : ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) (adm.straddleRecords bits rows)
        adm.pub (zicclsmRoutes adm)) i j = 0) :
    ZicclsmQuietWithoutFamilies adm bits := by
  intro none j
  have stored := zicclsmRowsStored_of_residual hot zero j
  rw [adm.straddleRecords_eq_nil bits rows none] at zero
  have control := Constraints.Run.canonical_crossing_control zicclsmConfiguration (by decide)
    rfl F128 adm.widths adm.pub adm.lowestAddress.toBitVec adm.occupancy.hasLoad _ bits [] j
    (hot j) stored
  have cleared := Constraints.Run.controlColumn_eq_zero_of_laneResidual _ _ j
    (fun c => Constraints.Run.Routing.witness_map (F := F128) (B := bits) (widths := adm.widths)
      (records := []) (pub := adm.pub) (j := j) (low := adm.lowestAddress.toBitVec)
      (cfg := zicclsmConfiguration) (occupied := adm.occupancy.hasLoad)
      (increment := Constraints.Run.recordIncrement_eq) (c := c))
    4 (by decide) (by decide) (zero 4 j)
  have bit : Tables.ofBool (Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths
      adm.pub j) = (0 : F128) := by
    have sum := control.symm.trans cleared
    simpa [Constraints.Run.crossingCorrection, Constraints.Run.familyCount,
      Rv64i.StraddleRecord.recordsAt] using sum
  cases h : Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j
  · rfl
  · rw [h] at bit
    exact absurd bit one_ne_zero

/-- **The canonical mask-2 tensor gives the routing identity** on any record list: the admitted
layout is admissible (`ZicclsmAdmitted.admissible`), so with one-hot chunks, a stored fetched row
at every cycle and no crossing load without the load family, the configured routed witness is the
lane witness plus the crossing term of control bit 3. -/
theorem zicclsmRoutedWitnessIdentity
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    (stored : ZicclsmRowsStored adm bits)
    (loads : Constraints.Run.CrossingLoadsAdmitted zicclsmConfiguration adm.occupancy.hasLoad
      bits adm.widths adm.pub)
    (records : List StraddleRecord) :
    Constraints.Run.RoutedWitnessIdentity zicclsmConfiguration adm.widths (bitsField bits)
      records adm.pub adm.lowestAddress.toBitVec (zicclsmRoutes adm) :=
  (Constraints.Run.canonical_lane_routes_correct zicclsmConfiguration (by decide) adm.widths
    adm.pub adm.lowestAddress.toBitVec adm.admissible adm.occupancy.hasLoad).2 F128 _ bits records
    hot stored loads

/-- **The lane rows from the vanishing residual**: when the routing identity holds and the
records satisfy the straddle records entry, the record parity cancels the crossing term, and a
vanishing lane residual of the configured routed witness is the lane relation at every cycle on
`Constraints.Run.laneBase`. -/
theorem zicclsmLaneRowsHold_of_identity {records : List StraddleRecord}
    (routing : Constraints.Run.RoutedWitnessIdentity zicclsmConfiguration adm.widths
      (bitsField bits) records adm.pub adm.lowestAddress.toBitVec (zicclsmRoutes adm))
    (checked : Constraints.Run.StraddleRecordsHold zicclsmConfiguration adm.widths
      (bitsField bits) records adm.pub)
    (zero : ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) records adm.pub
        (zicclsmRoutes adm)) i j = 0) :
    Constraints.Run.LaneRowsHold zicclsmConfiguration adm.widths (bitsField bits) records adm.pub
      adm.lowestAddress.toBitVec := by
  obtain ⟨B, embed, columns⟩ :=
    Constraints.Run.routedWitnessMatches_of_identity F128 _ _ _ _ _ _ _ routing checked
  exact ⟨B, embed, fun j i =>
    (laneResidual_eq_residual _ _ j (fun c hc => columns c hc j) i).symm.trans (zero i j)⟩

end Routing

/-! ## The entries from a stored fetched row -/

section Rows

variable {adm : ZicclsmAdmitted} {bits : adm.layout.BitTable}

/-- **A stored fetched row gives the register reads**: on one-hot chunks the register indicators
of each cycle are one-hot at the stored row's `rs1`, `rs2` and `rd`, and the read words are the
register history.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
theorem zicclsmRegisterReads
    (hot : ∀ j, ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2)
    (stored : ZicclsmRowsStored adm bits) :
    RegisterReads adm.widths (bitsField bits) adm.pub := by
  rw [registerReads_iff_oneHot]
  intro j
  obtain ⟨k, _, addr, row⟩ := stored j
  obtain ⟨_, fetch⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) adm.widths bits j
    (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
  have read (f : Fin (2 ^ adm.layout.logKBytecode) → F128) :
      Tables.fetch adm.widths (bitsField bits) f j = f k :=
    (fetch f).trans (congrArg f (Fin.ext addr))
  refine ⟨⟨_, row.rs1_lt⟩, ⟨_, row.rs2_lt⟩, ⟨_, row.rd_lt⟩, ?_, ?_, ?_⟩ <;> intro u
  · rw [Tables.rs1Ra, read, row.rs1]
    simp [Fin.ext_iff, Tables.ofBool]
  · rw [Tables.rs2Ra, read, row.rs2]
    simp [Fin.ext_iff, Tables.ofBool]
  · rw [Tables.rdWa, read, row.rd]
    simp [Fin.ext_iff, Tables.ofBool]

/-- **The register write** from the register reads and `x0` at zero: the destination register
after cycle `j` holds the write word. -/
theorem zicclsmRegisterWrite (reads : RegisterReads adm.widths (bitsField bits) adm.pub)
    (zero : ZicclsmRegisterZero adm bits) :
    RegisterWrite adm.widths (bitsField bits) adm.pub := by
  intro j
  refine ⟨fun i => zero i j, fun h i => ?_⟩
  obtain ⟨_, _, rd, -, -, selects, values⟩ := reads j
  rw [(values i).2.2]
  simp only [selects, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Tables.regVal_succ _ _ _ rd i j h, selects, ite_eq_left rfl, one_mul]

/-- **Mask 2 owes no integer record**: its catalogue has no `ADVICE` selector, so no fetched row
has a mode. -/
theorem zicclsmIntegerRecordsHold (records : List StraddleRecord) :
    Constraints.Run.IntegerRecordsHold zicclsmConfiguration adm.widths (bitsField bits) records
      adm.pub := by
  refine ⟨bits, fun _ _ => rfl, fun j => ?_⟩
  have mode : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).mode =
      if (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).variant =
        some .ADVICE then
        Constraints.Run.modeOfCode
          (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).imm
      else none := rfl
  have no : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).variant ≠
      some .ADVICE := by
    simp only [Constraints.Run.laneRow]
    intro h
    obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp h
    exact (by decide : Variant.ADVICE ∉ zicclsmConfiguration.variants) (List.mem_of_getElem? hq)
  rw [Rv64i.Configured.IntegerRecord, mode, ite_eq_right no]
  trivial

end Rows

/-! ## The constraint entries -/

variable {adm : ZicclsmAdmitted} {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **The input claims give the whole-run constraint entries of a mask-2 proof**, on the rebuilt
straddle records and the 0/1 embedding of the bit table, at every terminal point `r₆` with the
true column evaluations as the claimed row. Besides `ZicclsmPre` the only premise is the value
bind's identity: the admission supplies the admissible layout and the lowering of every valid
public row (`zicclsmRowsLowered`).
`crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleVariantSymbolic` -/
theorem zicclsmPre_constraintEquations (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d)
    (r₆ : Fin adm.layout.logT → F128) :
    Constraints.Run.ConstraintEquations zicclsmConfiguration adm.widths (bitsField (bitsOf d))
      (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub
      adm.lowestAddress.toBitVec (zicclsmRoutes adm) adm.statement.panic r₆
      (Run.columnRow (bitsField (bitsOf d)) r₆) := by
  have hot := zicclsmNativePre_oneHot adm (bitsOf d) pre.1
  have deltas := deltasMatch_of_valueHolds adm view bitsOf d pre value
  have residual := pre.1.1
  rw [adm.zicclsmLaneWitness_readingOf (bitsOf d) _ deltas] at residual
  have stored := zicclsmRowsStored_of_residual hot residual
  have checked := zicclsmPre_straddleRecordsHold view bitsOf d pre value
    (zicclsmQuietWithoutFamilies_of_residual hot residual)
  have routing := zicclsmRoutedWitnessIdentity hot stored
    (crossingLoadsAdmitted_of_zicclsmPre view bitsOf d pre)
    (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d))
  have lanes := zicclsmLaneRowsHold_of_identity routing checked residual
  have reads := zicclsmRegisterReads hot stored
  refine
    { laneRows := lanes
      routedWitness := routing
      integerRecords := zicclsmIntegerRecordsHold _
      straddleRecords := checked
      position := positionSelected_of_oneHot (bitsOf d) fun j c =>
        hot j (Layout.posChunkStart c, 3) (by fin_cases c <;> simp [Layout.constraintChunks])
      bytecodeRow := fun j => ?_
      registerReads := reads
      registerWrite :=
        zicclsmRegisterWrite reads (zicclsmRegisterZero_of_lanes hot residual lanes)
      ramAccess := zicclsmNativePre_ramAccess adm (bitsOf d) pre.1 _
      pcSuccessor := pcSuccessor_holds _ _ _
      columnClaims := fun _ => rfl
      outputs := zicclsmNativePre_outputsAgree adm (bitsOf d) _ pre.1 deltas
      initialMemory := initialMemory_holds _ _ _
      entryPc := pre.1.2.1
      finalRow := pre.1.2.2.2.2.2
      chunksOneHot := pre.1.2.2.2.2.1
      ramWord := fun j => ?_
      commitment := fun j c => ?_ }
  · obtain ⟨_, read⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) adm.widths (bitsOf d) j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨_, read⟩
  · obtain ⟨_, selected⟩ := ramWordSelected_ramIndex (R := F128) adm.widths (bitsOf d) j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨_, selected⟩
  · unfold bitsField Tables.ofBool
    cases bitsOf d j c <;> simp

end BinaryJoltQed.Piop.Stages
