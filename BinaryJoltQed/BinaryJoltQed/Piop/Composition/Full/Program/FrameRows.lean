import BinaryJoltQed.Piop.Composition.Full.Program.RowSourceReplay

/-!
# The committed rows with the frame's RAM columns

A committed key gives bytecode rows with no RAM columns (`PublicRows 0 b`). The epoch-1 replay
reads rows at the selected widths. Those rows carry the frame's RAM columns, its entry PC and its
final PC. This module builds those rows from the committed ones and shows that the program facts
carry over.

The program facts (`ReadRowsLower`, `TextRows`) read only the bytecode columns and the PC base.
The new rows share those columns, so the facts hold for them unchanged. The RAM side of the new
rows is the RAM side of the frame's public rows, `frame.pub noRows memory`.

## Main definitions

* `PublicRows.withRamColumns`: the same bytecode columns with other RAM columns and PCs.
* `frameRows`: the committed rows with the frame's RAM columns, entry PC and final PC.

## Main statements

* `ReadRowsLower.withRamColumns`: the replay's program facts carry over to the new rows.
* `TextRows.withRamColumns`: the text extent carries over too.
* `frameRows_ramSide`: the RAM side of `frameRows` is that of the frame's public rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame noRows)

/-- **The same bytecode columns with other RAM columns and PCs.** The result keeps the PC base
and every bytecode column of `pub`. It takes the initial RAM, the I/O mask, the I/O words, the
entry PC and the final PC from the arguments. The RAM exponent may change, from `a` to `c`.

Why: a committed key fixes only the bytecode columns. The statement and the image fix the RAM
side. The verifier reads the two from different places.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points` -/
def _root_.BinaryJoltQed.Protocol.Tables.PublicRows.withRamColumns {a b c : ℕ}
    (pub : PublicRows a b) (initialRam : Fin (2 ^ c) → BitVec 64) (ioMask : Fin (2 ^ c) → Bool)
    (valIo : Fin (2 ^ c) → BitVec 64) (entry final : BitVec 64) : PublicRows c b where
  pcBase := pub.pcBase
  imm := pub.imm
  pcImm := pub.pcImm
  variant := pub.variant
  shiftKind := pub.shiftKind
  accessKind := pub.accessKind
  keyKind := pub.keyKind
  branch := pub.branch
  store := pub.store
  rs1Ra := pub.rs1Ra
  rs2Ra := pub.rs2Ra
  rdWa := pub.rdWa
  valid := pub.valid
  initialRam := initialRam
  ioMask := ioMask
  valIo := valIo
  entry := entry
  final := final

/-- **The committed rows with the frame's RAM columns.** Take bytecode rows `pub` at the frame's
program-table exponent. The result has the frame's RAM exponent, its initial RAM from `memory`,
its I/O mask and words, its entry PC and its final PC.

These are the rows the epoch-1 replay reads for a committed key. `frameRows_ramSide` shows their
RAM side is that of `frame.pub noRows memory`, the rows of the full relation.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
def frameRows (frame : Frame) {a : ℕ} (pub : PublicRows a frame.logKBytecode)
    (memory : ℕ → BitVec 64) : PublicRows frame.logKRam frame.logKBytecode :=
  pub.withRamColumns (frame.initialRam memory) frame.ioMask frame.valIo
    frame.metadata.entryPc.toBitVec frame.finalPc.toBitVec

variable {I : InstructionSet} {cfg : Configuration} {lowestAddress : UInt64} {a b c : ℕ}
  {pub : PublicRows a b} {image : ℕ → Option (BitVec 8)} {code : I.Program}

/-- The stored-row facts of one lowered instruction read only the bytecode columns. -/
private theorem storesRow {pc : BitVec 64}
    {lowered : Option BinaryJoltQed.Bytecode.BytecodeRow}
    {initialRam : Fin (2 ^ c) → BitVec 64} {ioMask : Fin (2 ^ c) → Bool}
    {valIo : Fin (2 ^ c) → BitVec 64} {entry final : BitVec 64}
    (h : ∃ k row, BinaryJoltQed.Run.rowIndex pub pc = some k ∧ lowered = some row ∧
      Constraints.Run.StoresRow cfg pub k row) :
    ∃ k row, BinaryJoltQed.Run.rowIndex (pub.withRamColumns initialRam ioMask valIo entry final)
        pc = some k ∧ lowered = some row ∧
      Constraints.Run.StoresRow cfg (pub.withRamColumns initialRam ioMask valIo entry final)
        k row := by
  obtain ⟨k, row, index, lower, s⟩ := h
  exact ⟨k, row, index, lower, ⟨s.valid, s.variant, s.shiftKind, s.accessKind, s.keyKind,
    s.branch, s.store, s.rs1_lt, s.rs2_lt, s.rd_lt, s.rs1, s.rs2, s.rd, s.imm, s.pcImm⟩⟩

/-- **The replay's program facts read only the bytecode columns.** If `pub` is the lowered rows
of `code`, so are the same rows with any RAM columns and PCs.

Read it as: the lowering, the codec identities and the PC range never look at the RAM side.
Each field of the result is the matching field of `rows`, unchanged.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem ReadRowsLower.withRamColumns
    (rows : ReadRowsLower I cfg lowestAddress pub image code)
    (initialRam : Fin (2 ^ c) → BitVec 64) (ioMask : Fin (2 ^ c) → Bool)
    (valIo : Fin (2 ^ c) → BitVec 64) (entry final : BitVec 64) :
    ReadRowsLower I cfg lowestAddress (pub.withRamColumns initialRam ioMask valIo entry final)
      image code :=
  ⟨⟨fun pc i listed => storesRow (rows.program.lowers pc i listed), rows.program.listed,
      rows.program.decodes⟩,
    ⟨rows.encoded.invalid, rows.encoded.kinds, rows.encoded.registers, rows.encoded.target,
      rows.encoded.window⟩,
    ⟨rows.range.aligned, rows.range.fits⟩⟩

/-- **The text extent reads only the valid column.** `TextRows extent pub` says three things:
row 0 is valid, the row just below `extent` is valid, and no valid row lies at or past `extent`.
Rows in between may be holes. The same three facts hold for the same rows with any RAM columns
and PCs.
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture` -/
theorem TextRows.withRamColumns {extent : ℕ} (text : TextRows extent pub)
    (initialRam : Fin (2 ^ c) → BitVec 64) (ioMask : Fin (2 ^ c) → Bool)
    (valIo : Fin (2 ^ c) → BitVec 64) (entry final : BitVec 64) :
    TextRows extent (pub.withRamColumns initialRam ioMask valIo entry final) :=
  ⟨text.first, text.last, text.below⟩

/-- **The RAM side of the frame's rows is that of the full relation's rows.** The initial
state, the final PC, the I/O mask and the I/O words of `frameRows` are those of
`frame.pub noRows memory`. The full relation states its run over the latter rows.

The initial state reads only the entry PC and the initial RAM, so both rows start the same run.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
theorem frameRows_ramSide (frame : Frame) (pub : PublicRows a frame.logKBytecode)
    (memory : ℕ → BitVec 64) :
    BinaryJoltQed.Run.initialState (frameRows frame pub memory) =
        BinaryJoltQed.Run.initialState (frame.pub noRows memory) ∧
      (frameRows frame pub memory).final = (frame.pub noRows memory).final ∧
      (frameRows frame pub memory).ioMask = (frame.pub noRows memory).ioMask ∧
      (frameRows frame pub memory).valIo = (frame.pub noRows memory).valIo :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The PC base of the frame's rows is that of the committed rows. -/
@[simp] theorem frameRows_pcBase (frame : Frame) (pub : PublicRows a frame.logKBytecode)
    (memory : ℕ → BitVec 64) : (frameRows frame pub memory).pcBase = pub.pcBase :=
  rfl

/-- The valid column of the frame's rows is that of the committed rows. -/
@[simp] theorem frameRows_valid (frame : Frame) (pub : PublicRows a frame.logKBytecode)
    (memory : ℕ → BitVec 64) : (frameRows frame pub memory).valid = pub.valid :=
  rfl

end BinaryJoltQed.Piop.Composition.Full.Program
