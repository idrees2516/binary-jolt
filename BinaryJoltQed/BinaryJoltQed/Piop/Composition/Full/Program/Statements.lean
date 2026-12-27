import BinaryJoltQed.InstructionSet.Full.BaseRun
import BinaryJoltQed.Piop.Composition.Full.Program.CommittedOracle
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.Committed
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.Encodes
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.Halt

/-!
# What a committed program gives the full verifier

With a public program the verifier holds the rows and checks them. With a committed program it
holds a key and opens claims on a committed table. This module states what those claims give,
when the table encodes a source (`EncodesSource`). The facts are the ones that today's proofs
take from a public program.

There are two groups of facts.

* Reading facts (`ReadsCommittedRows`): some public rows with the key's PC base and PC range
  have the bytecode face as packed sheet. They are the lowered text rows of the source. A valid
  row has Rust's grid PC. Every listed PC is 4-aligned. A row without an instruction is zero.
* Halt facts (`FinalPcHalts`): if the halt term of the final row's claims is 1, the source lists
  the selected halt at the final PC.

`EncodesSource.readsRows` proves the reading facts. `finalPcHalts_of_lowersHaltsOnly` proves the
halt facts from one lemma, `LowersHaltsOnly`. It says that only the selected halt lowers to a row
that passes the halt test. For RV64I this is `Run.Sound.eq_haltInstr_of_variant`. For `fullSet`
it is `fullSet_lowersHaltsOnly`, and the halt facts of a committed `fullSet` program are
`fullSet_finalPcHalts`. Both are proved in `Program.Proofs.HaltInversion`.

The code bytes in the run's initial memory are `codeAt_ramImage_of_instance`, already proved.

## The public-program lemmas and their committed counterparts

Each item names a lemma that today's epoch-1 proofs use, with a verdict.

* `Constraints.Run.ValidInstance.lists`, `.rows`, through `Constraints.Run.Epoch1.validRowsAtSelected`
  and `selectedRowsOfFrame`: they generalize over the program source as is. `LowersTo.lists`
  and `LowersTo.covers` are `ListsProgram` and `ProgramRows` for any instruction set.
* `ValidInstance.pcRange` and `Memory.Bytecode.NativeConfiguration.pcRange`: they generalize as
  is. The key's checks give them (`ReadsCommittedRows.range`).
* `ValidInstance.encoded` and `NativeConfiguration.encoded` (`Protocol.Configured.RowsEncoded`):
  they need a named change. Admission checks them on public rows. For a committed table they
  must follow from lowering: the lowered rows of `fullSet` satisfy the identities of
  `RowsEncoded`. `fullSet_committedRowsEncoded` proves this in `Program.Proofs.RowsEncoded`.
* `ValidInstance.programAligned` (`Rv64i.Program.Aligned`, from `evenOffset_of_sourceDecodes`):
  it is specific to RV64I programs. Its PC part generalizes (`ReadsCommittedRows.aligned`). Its
  offset part needs a named change: the base part `Full.baseProgram` of the source is aligned.
* `Memory.Bytecode.configuredHaltCheck` and `FinalRowHalts`: they are specific to public
  programs, since they read row fields. The committed check is the halt term of the claims,
  `committedHaltTerm_eq_one_iff` and `Encodes.halt_fields_of_packedHaltWord`.
* `Run.Sound.eq_haltInstr_of_variant`: it needs a named change to `fullSet`, `LowersHaltsOnly`.
  `fullSet_lowersHaltsOnly` proves it.
* `Protocol.Tables.PublicRows.pc_finalRow`: it generalizes as is. Here the final row is given by
  its offset from the key's PC base.
* `Constraints.Run.Epoch1.startAndCodeOfBase`: its code part is specific to public programs. The
  committed counterpart is `codeAt_ramImage_of_instance`.
* `Spec.Full.Epoch1.sourceProgram_rv64im_iff` and the embedding lemmas: they are specific to
  public programs.
* The read check of batch `memory.bytecode` reads column claims. It generalizes as is, with the
  committed table in place of the public sheet (`columnQuery_sound`).

## Main definitions

* `ReadsCommittedRows`: the reading facts on given public rows.
* `LowersHaltsOnly`: only the selected halt lowers to a row that passes the halt test. For
  `fullSet` it is `fullSet_lowersHaltsOnly`.
* `FinalPcHalts`: the halt facts.

## Main results

* `EncodesSource.readsRows`: an encoded source gives the reading facts.
* `finalPcHalts_of_lowersHaltsOnly`: with `LowersHaltsOnly`, an encoded source gives the halt
  facts.
  For `fullSet` no premise remains (`fullSet_finalPcHalts`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (BytecodeRow Configuration)
open BinaryJoltQed.Full (InstructionSet HaltSelector)
open BinaryJoltQed.Protocol (haltVariant)
open BinaryJoltQed.Protocol.Configured (packedSheet)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Piop.Memory.Bytecode (committedHaltTerm packedHaltWord)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource)

variable {I : InstructionSet} {cfg : Configuration}

/-! ### The reading facts -/

/-- **The reading facts of a committed table.** The public rows `pub` describe the bytecode face
of `table` under `key`. Read `ReadsCommittedRows key table code pub` as seven facts.

* `base`, `range`: the rows start at the key's PC base, and their PC range fits.
* `sheet`: the bytecode face is the packed sheet of the rows.
* `lowers`: the rows are the lowering of `code` (`LowersTo`).
* `text`: the valid rows are the text rows of the key's extent (`TextRows`).
* `gridPc`: a valid row has the PC that Rust's grid gives it.
* `aligned`: every listed PC is a multiple of 4.
* `empty`: a row without an instruction is zero in every column.

These are the facts that public rows give today's proofs through `ValidInstance`. The row
identities of `RowsEncoded` come separately, from `fullSet_committedRowsEncoded`.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey`,
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture`,
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::pc_at` -/
structure ReadsCommittedRows (key : ValidMetadata cfg)
    (table : CommittedTable (StaticShape.ofKey key)) (code : I.Program)
    (pub : PublicRows 0 key.logKBytecode) : Prop where
  /-- The rows start at the key's PC base. -/
  base : pub.pcBase = key.pcBase.toBitVec
  /-- The PC base is aligned and the rows do not wrap. -/
  range : pub.PcRangeFits
  /-- The bytecode face is the packed sheet of the rows. -/
  sheet : ∀ k y, table .bytecode k y = packedSheet cfg key.lowestAddress.toBitVec pub k y
  /-- The rows are the lowering of the code. -/
  lowers : LowersTo I cfg key.lowestAddress.toBitVec code pub
  /-- The valid rows are the text rows of the key's extent. -/
  text : TextRows key.extent.toNat pub
  /-- A valid row has Rust's grid PC. -/
  gridPc : ∀ k, pub.valid k = true → BinaryJoltQed.Full.pcAt cfg key.extent.toNat pub k = pub.pc k
  /-- Every listed PC is a multiple of 4. -/
  aligned : ∀ pc i, code pc = some i → pc.toNat % 4 = 0
  /-- A row without an instruction is zero in every column. -/
  empty : ∀ k, pub.valid k = false → ∀ y, table .bytecode k y = false

/-- The PC of row `k` as a number, when the rows do not wrap. -/
private theorem toNat_pc {b : ℕ} {pub : PublicRows 0 b} (range : pub.PcRangeFits)
    (k : Fin (2 ^ b)) : (pub.pc k).toNat = pub.pcBase.toNat + 4 * k.val := by
  have hk := k.isLt
  have fits := range.fits
  simp only [PublicRows.pc, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 4 * k.val) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **An encoded source gives the reading facts.** Let `table` encode `source` under `key`. Then
some public rows satisfy `ReadsCommittedRows` for the source's code.

The key supplies the PC range: Rust's `check_aperture` runs on it. The encoding supplies the
rest. Why the premise is there: the verifier never checks that the table encodes a program.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem EncodesSource.readsRows {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {source : CommittedSource I}
    (enc : EncodesSource key table source) :
    ∃ pub : PublicRows 0 key.logKBytecode, ReadsCommittedRows key table source.code pub := by
  obtain ⟨pub, base, lowers, text, sheet⟩ := enc.encodes.rows
  have baseNat : pub.pcBase.toNat = key.pcBase.toNat := by rw [base]; rfl
  have range : pub.PcRangeFits := ⟨by rw [baseNat]; exact key.pcAligned,
    by rw [baseNat]; exact key.noWrap⟩
  refine ⟨pub, base, range, sheet, lowers, text, fun k valid => text.pcAt_eq cfg valid, ?_, ?_⟩
  · intro pc i listed
    obtain ⟨k, -, hpc, -, -⟩ := lowers.covers pc i listed
    rw [← hpc, toNat_pc range]
    have := range.aligned
    omega
  · intro k invalid y
    exact (sheet k y).trans (by simp [packedSheet, invalid])

/-! ### The halt facts -/

/-- **Only the selected halt passes the halt test.** Let instruction `i` of `I` lower under
`cfg` to a row whose variant is `haltVariant panic`. Let its low 32 immediate bits be zero and
its `rs1` and `rs2` names agree. Then `i` is the halt that `halts` selects for `panic`.

These are the three facts that Rust's halt test gives on a stored row. For RV64I the variant
alone suffices (`Run.Sound.eq_haltInstr_of_variant`). For `fullSet` it is
`fullSet_lowersHaltsOnly`: the rows of each extension member never select a halt variant.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant`,
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
def LowersHaltsOnly (I : InstructionSet) (cfg : Configuration) (halts : HaltSelector I) :
    Prop :=
  ∀ (lowestAddress pc : BitVec 64) (i : I.Instr) (row : BytecodeRow) (panic : Bool),
    I.lower cfg lowestAddress pc i = some row → row.variant = some (haltVariant panic) →
    (∀ j < 32, row.imm.getLsbD j = false) → row.rs1 = row.rs2 → i = halts.instr panic

/-- **The halt facts of a committed program.** Let `table` encode `source` under `key`. Let `f`
be the row of the final PC: its PC is the key's PC base plus `4 f`. Let the halt term of the
claimed columns of row `f` be 1. Then the final PC is 4-aligned, and the source lists there the
halt that `halts` selects for `panic`.

Read `fun c => ofBool (table .bytecode f c)` as the column claims at the Boolean point `f`. The
column opening (`columnQuery_sound`) ties the claims to the table. Why the premises are there:
* `final` is how Rust's `check_final_pc` finds the final row from the final PC.
* `halt` is the committed halt term on the final row, which the terminal value checks.
These are the conditions of `Full.AdmissibleRun.halts` that a public program gets from
`FinalRowHalts`.
`crates/binary-jolt-verifier/src/statement.rs::check_final_pc`,
`claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value` -/
def FinalPcHalts (I : InstructionSet) (cfg : Configuration) (halts : HaltSelector I) : Prop :=
  ∀ (key : ValidMetadata cfg) (table : CommittedTable (StaticShape.ofKey key))
    (source : CommittedSource I), EncodesSource key table source →
    ∀ (panic : Bool) (finalPc : BitVec 64) (f : Fin (2 ^ key.logKBytecode)),
    key.pcBase.toNat + 4 * f.val = finalPc.toNat →
    committedHaltTerm cfg panic (fun c => Protocol.Tables.ofBool (table .bytecode f c)) = 1 →
    finalPc.toNat % 4 = 0 ∧ source.code finalPc = some (halts.instr panic)

/-- **An encoded source gives the halt facts, given `LowersHaltsOnly`.** The halt term of the
final row is 1, so its packed halt word is 1. The encoding then gives a listed instruction at
the row's PC whose row passes the halt test. `LowersHaltsOnly` makes it the selected halt.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
theorem finalPcHalts_of_lowersHaltsOnly {halts : HaltSelector I}
    (only : LowersHaltsOnly I cfg halts) : FinalPcHalts I cfg halts := by
  intro key table source enc panic finalPc f final halt
  have word : packedHaltWord cfg panic (table .bytecode f) = 1 :=
    (Memory.Bytecode.committedHaltTerm_eq_one_iff cfg panic _).mp halt
  obtain ⟨pub, base, i, row, code, lower, variant, imm, regs⟩ :=
    enc.encodes.halt_fields_of_packedHaltWord f word
  have baseNat : pub.pcBase.toNat = key.pcBase.toNat := by rw [base]; rfl
  have range : pub.PcRangeFits := ⟨by rw [baseNat]; exact key.pcAligned,
    by rw [baseNat]; exact key.noWrap⟩
  have pc : pub.pc f = finalPc := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_pc range, baseNat, final]
  rw [pc] at code lower
  refine ⟨by have := key.pcAligned; omega, ?_⟩
  rw [show source.code = (CommittedProgram.ofSource key source).code from rfl, code,
    only _ _ i row panic lower variant imm regs]

end BinaryJoltQed.Piop.Composition.Full.Program
