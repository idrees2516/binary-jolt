import BinaryJoltQed.Constraints.Run.Defs.Records.Carryless
import BinaryJoltQed.InstructionSet.Sets.Zbc
import BinaryJoltQed.Protocol.Defs.Bytecode

/-!
# Configured whole runs: completeness and soundness of the carry-less records

The carry-less record relation (`CarrylessRecordsHold`) is complete and sound for the
destination word.

* Complete: the honest records of a list of Zbc steps hold on the honest rows of those steps.
* Sound: a record that holds on its row fixes the row's output word. It is the projection that
  `Ext/Zbc.lean` computes from the two source words. Suppose the row's mode and sources come
  from a Zbc step. Then the output word is the value that the step writes to `rd`.

Both directions rest on one fact about positions. The written word and the complementary word
sit on disjoint bits of the 128-bit product. Together they cover all of it.

## Main statements

* `carrylessMode_iff_advice_imm`: on a lowered row, the mode test is the gathered `ADVICE`
  selector and immediate.
* `Full.Zbc.Instr.row_imm_not_mem_pairCodes`: no Zbc row passes the packed `Pair` test of Xgf128.
* `product_eq_pack`: the written word and the complementary word rebuild the product.
* `CarrylessRecord.rdOut_eq_of_productHolds`: the product equation fixes the output word.
* `CarrylessRecord.holds_ofStep`, `carrylessRecordsHold_honest`: honest records hold.
* `CarrylessRecordsHold.rdOut_eq`, `CarrylessRecordsHold.rdOut_eq_step`: the relation fixes the
  destination word.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Rv64i (State Word)
open BinaryJoltQed.Full.Zbc (Instr Op product)

/-! ## Classes -/

/-- Distinct Zbc operations have distinct row modes. So the row's mode fixes the record's class.
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::flavour` -/
theorem carrylessMode_injective : Function.Injective carrylessMode := by
  intro a b
  cases a <;> cases b <;> decide

/-- **On a lowered Zbc row, the mode test is the gathered selector and immediate.** Rust's gather
reads the row's `ADVICE` selector and its immediate. The record relation tests the row's mode
instead. On the row of a Zbc instruction, the mode names the class of `op` exactly when the row
is an `ADVICE` row whose immediate is the advice code of `op`.

The row must be the lowered row `Full.Zbc.Instr.row pc i`. On arbitrary row data the three fields
are independent, and neither test implies the other.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`,
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
theorem carrylessMode_iff_advice_imm (pc : Word) (i : Instr) (op : Op) :
    (Full.Zbc.Instr.row pc i).mode = some (carrylessMode op) ↔
      (Full.Zbc.Instr.row pc i).variant = some .ADVICE ∧
        (Full.Zbc.Instr.row pc i).imm = op.adviceCode := by
  have key : ∀ a b : Op, a.flavour = b.flavour ↔ a.adviceCode = b.adviceCode := by
    intro a b
    cases a <;> cases b <;> decide
  by_cases zero : i.rd = 0
  · simp [Full.Zbc.Instr.row, Rv64i.sourceRow, zero, Rv64i.withRdX0]
  · have zero' : ¬i.rd = 0#5 := zero
    simpa [Full.Zbc.Instr.row, Rv64i.sourceRow, zero', carrylessMode]
      using key i.op op

/-- **No Zbc row passes the packed `Pair` test.** The test asks for an immediate in
`Protocol.Configured.pairCodes`, the Xgf128 advice codes 263, 271 and 279. A Zbc row stores 13, 14
or 15, or 0 on its `NOOP` row. So the sheet leaves the row's `Pair` lane clear. Rust's `pair` test
reads the row's mode, and `Mode::Cl` is not `Mode::Gf` either.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem _root_.BinaryJoltQed.Full.Zbc.Instr.row_imm_not_mem_pairCodes (pc : Word) (i : Instr) :
    (Full.Zbc.Instr.row pc i).imm ∉ Protocol.Configured.pairCodes := by
  simp only [Full.Zbc.Instr.row, Rv64i.sourceRow]
  split
  · decide
  · cases i.op <;> decide

/-! ## Word positions -/

/-- **The written word and the complementary word rebuild the product.** Place the word that
`op` writes at its shift, and the complementary word at its own place. Their XOR is the product
of the two source words.

The statement is about the product of two words, not any 128-bit value. That matters only for
`CLMULR`. Its two words miss bit 127, which is zero in such a product
(`Full.Zbc.getLsbD_product_of_le`).
`crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord::from_product`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h` -/
theorem product_eq_pack (op : Op) (left right : Word) :
    product left right =
      ((op.project (product left right)).setWidth 128 <<< carrylessShift op) ^^^
        packComplement op (carrylessComplement op (product left right)) := by
  have top := Full.Zbc.getLsbD_product_of_le left right (k := 127) (Nat.le_refl 127)
  generalize product left right = p at top ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases op
  · by_cases low : k < 64
    · simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, Nat.sub_zero]
      simp [low, hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 64 + m := ⟨k - 64, by omega⟩
      simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, Nat.sub_zero, Nat.add_sub_cancel_left]
      simp [low, hk, show m < 64 by omega, show m < 128 by omega]
  · by_cases low : k < 64
    · simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight]
      simp [low, hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 64 + m := ⟨k - 64, by omega⟩
      simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, Nat.add_sub_cancel_left]
      simp [low, hk, show m < 64 by omega, show m < 128 by omega]
  · by_cases low : k < 63
    · simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
      simp [low, hk, show k < 64 by omega, show 1 + k < 64 by omega]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 63 + m := ⟨k - 63, by omega⟩
      simp only [Op.project, carrylessShift, packComplement, carrylessComplement,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_allOnes,
          Nat.add_sub_cancel_left]
      by_cases mid : m < 64
      · simp [low, hk, mid, show m < 128 by omega, show ¬ 1 + (63 + m) < 64 by omega]
      · obtain rfl : m = 64 := by omega
        simpa using top

/-- **The product equation fixes the output word.** Suppose a record's product equation holds
on a row. Then the row's output word is a projection of the product of its two sources. It is
the projection that `Ext/Zbc.lean` assigns to the record's operation.

No premise bounds the complementary word: its packed form never reaches the output bits.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem CarrylessRecord.rdOut_eq_of_productHolds {record : CarrylessRecord} {row : CarrylessRow}
    (holds : record.ProductHolds row) :
    row.rdOut = record.op.project (product row.rs1 row.rs2) := by
  obtain ⟨cycle, op, c⟩ := record
  unfold CarrylessRecord.ProductHolds at holds
  rw [holds]
  generalize row.rdOut = rd
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  cases op <;> simp only [Op.project, carrylessShift, packComplement, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, BitVec.getLsbD_allOnes, Nat.sub_zero, Nat.add_sub_cancel_left]
  · simp [hk, show k < 128 by omega]
  · simp [hk, show ¬ 64 + k < 64 by omega, show k < 128 by omega, show 64 + k < 128 by omega]
  · simp [hk, show ¬ 63 + k < 63 by omega, show k < 128 by omega,
      show ¬ 1 + (63 + k) < 64 by omega, show 63 + k < 128 by omega]

/-! ## Completeness -/

/-- The honest record of a step names the step's cycle and operation.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
theorem CarrylessRecord.ofStep_eq_some {K : ℕ} {step : CarrylessStep K} {record : CarrylessRecord}
    (encoded : CarrylessRecord.ofStep step = some record) :
    step.instr.rd ≠ 0 ∧ record.cycle = step.cycle ∧ record.op = step.instr.op := by
  unfold CarrylessRecord.ofStep at encoded
  split at encoded
  · cases encoded
  · next nonzero =>
    cases encoded
    exact ⟨nonzero, rfl, rfl⟩

/-- **An honest record holds on its honest row.** Suppose a Zbc step has a record. Then that
record holds on the step's honest row.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
theorem CarrylessRecord.holds_ofStep {K : ℕ} {step : CarrylessStep K} {record : CarrylessRecord}
    (encoded : CarrylessRecord.ofStep step = some record) :
    record.Holds (CarrylessRow.ofStep step) := by
  have nonzero := (CarrylessRecord.ofStep_eq_some encoded).1
  simp only [CarrylessRecord.ofStep, nonzero, ↓reduceIte, Option.some.injEq] at encoded
  subst encoded
  refine ⟨by simp only [CarrylessRow.ofStep, CarrylessRecord.ofProduct, nonzero, ↓reduceIte], ?_⟩
  simp only [CarrylessRecord.ProductHolds, CarrylessRow.ofStep, CarrylessRecord.ofProduct,
    Full.Zbc.read_step_rd _ _ nonzero, Full.Zbc.Instr.result]
  exact product_eq_pack _ _ _

/-- **Honest records satisfy the relation.** Take a list of Zbc steps and a trace view `rows` of
length `T`. Suppose that each step with `rd ≠ x0` lies in the trace and its row is the honest row.
Then the honest records of the steps satisfy `CarrylessRecordsHold`.

The premise covers only steps with `rd ≠ x0`, because the other steps have no record.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
theorem carrylessRecordsHold_honest {K T : ℕ} (rows : Fin T → CarrylessRow)
    (steps : List (CarrylessStep K))
    (honestRows : ∀ step ∈ steps, step.instr.rd ≠ 0 →
      ∃ inTrace : step.cycle < T, rows ⟨step.cycle, inTrace⟩ = CarrylessRow.ofStep step) :
    CarrylessRecordsHold rows (honestCarrylessRecords steps) := by
  intro record mem
  simp only [honestCarrylessRecords, List.mem_filterMap] at mem
  obtain ⟨step, stepMem, encoded⟩ := mem
  obtain ⟨nonzero, cycle, -⟩ := CarrylessRecord.ofStep_eq_some encoded
  obtain ⟨inTrace, row⟩ := honestRows step stepMem nonzero
  refine ⟨by rw [cycle]; exact inTrace, ?_⟩
  rw [show (⟨record.cycle, _⟩ : Fin T) = ⟨step.cycle, inTrace⟩ from Fin.ext cycle, row]
  exact CarrylessRecord.holds_ofStep encoded

/-! ## Soundness -/

/-- **The relation fixes the output word at each record's row.** Each record of a valid list
names a cycle of the trace. That row is an `ADVICE` row of the record's class. Its output word is
the projection of the product of its sources, as `Ext/Zbc.lean` computes it.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem CarrylessRecordsHold.rdOut_eq {T : ℕ} {rows : Fin T → CarrylessRow}
    {records : List CarrylessRecord} (valid : CarrylessRecordsHold rows records)
    {record : CarrylessRecord} (mem : record ∈ records) :
    ∃ inTrace : record.cycle < T,
      (rows ⟨record.cycle, inTrace⟩).mode = some (carrylessMode record.op) ∧
      (rows ⟨record.cycle, inTrace⟩).rdOut =
        record.op.project
          (product (rows ⟨record.cycle, inTrace⟩).rs1 (rows ⟨record.cycle, inTrace⟩).rs2) := by
  obtain ⟨inTrace, mode, holds⟩ := valid record mem
  exact ⟨inTrace, mode, CarrylessRecord.rdOut_eq_of_productHolds holds⟩

/-- **A holding record fixes the destination word of a Zbc step.** Let a record hold on a row.
Suppose the row's mode and sources are those of a Zbc step. Then the step's `rd` is not `x0`.
The row's output word is the value that `Ext/Zbc.lean`'s step writes to `rd`.

Why each premise is there:

* `mode` ties the row's class to the step's operation, and rules out `rd = x0`.
* `rs1` and `rs2` say that the row's sources are the step's operands before the step.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem CarrylessRecord.rdOut_eq_step {K : ℕ} {record : CarrylessRecord} {row : CarrylessRow}
    (holds : record.Holds row) (step : CarrylessStep K)
    (mode : row.mode = (CarrylessRow.ofStep step).mode)
    (rs1 : row.rs1 = step.state.read step.instr.rs1)
    (rs2 : row.rs2 = step.state.read step.instr.rs2) :
    step.instr.rd ≠ 0 ∧
      row.rdOut = (Full.Zbc.step step.instr step.state).read step.instr.rd := by
  obtain ⟨classMode, holds⟩ := holds
  have modes := classMode.symm.trans mode
  simp only [CarrylessRow.ofStep] at modes
  by_cases zero : step.instr.rd = 0
  · simp [zero] at modes
  · simp only [zero, ↓reduceIte, Option.some.injEq] at modes
    refine ⟨zero, ?_⟩
    rw [Full.Zbc.read_step_rd _ _ zero, CarrylessRecord.rdOut_eq_of_productHolds holds, rs1, rs2,
      carrylessMode_injective modes]
    rfl

/-- **The relation fixes the destination word at every recorded cycle.** Let some record of a
valid list name cycle `j`. Suppose the row of `j` has the mode and sources of a Zbc step. Then
the step's `rd` is not `x0`. The row's output word is the value the step writes to `rd`.

The premises on the row are those of `CarrylessRecord.rdOut_eq_step`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::prepare`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem CarrylessRecordsHold.rdOut_eq_step {K T : ℕ} {rows : Fin T → CarrylessRow}
    {records : List CarrylessRecord} (valid : CarrylessRecordsHold rows records)
    {record : CarrylessRecord} (mem : record ∈ records) (j : Fin T) (named : record.cycle = j.val)
    (step : CarrylessStep K) (mode : (rows j).mode = (CarrylessRow.ofStep step).mode)
    (rs1 : (rows j).rs1 = step.state.read step.instr.rs1)
    (rs2 : (rows j).rs2 = step.state.read step.instr.rs2) :
    step.instr.rd ≠ 0 ∧
      (rows j).rdOut = (Full.Zbc.step step.instr step.state).read step.instr.rd := by
  obtain ⟨inTrace, holds⟩ := valid record mem
  rw [show (⟨record.cycle, inTrace⟩ : Fin T) = j from Fin.ext named] at holds
  exact CarrylessRecord.rdOut_eq_step holds step mode rs1 rs2

end BinaryJoltQed.Constraints.Run
