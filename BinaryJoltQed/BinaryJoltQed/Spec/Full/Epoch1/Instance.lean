import BinaryJoltQed.InstructionSet.Sets.Rv64im
import BinaryJoltQed.Spec.Full.Epoch1.Frame

/-!
# The public input of a full shape

A full instance is what the verifier knows before it reads the proof. It has three parts.

* The frame: the admitted statement. It holds the program metadata, the memory layout, the
  public inputs and outputs, the panic bit, the final PC, the RAM widths and the protected
  words. Public and committed programs share it.
* The program: the public rows, image and source program, or a committed table.
* The advice region, when the shape has one. Its place comes from the memory layout.

The executed program behind a committed table is not public, and neither are the step count or
the advice bytes. The relation quantifies over the program and takes the rest as the witness.

The frame is defined in `Spec/Full/Epoch1/Frame.lean`.

## Main definitions

* `SourceProgram`: the source program of public rows over any instruction set.
* `InvalidRowsZero`: holes and padding rows are zero.
* `AdviceBytes`, `adviceWord`, `memoryOf`: the advice witness and its place in initial RAM.
* `PublicSource`, `CommittedSource`, `CommittedOracle`, `ProgramData`: the program part.
* `Instance`: the public input of a full shape.

## Main results

* `sourceProgram_rv64im_iff`: at the base set the source program is today's.
* `Configured.RowsEncoded.invalidRowsZero`: today's encoded rows have zero invalid rows.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Protocol Tables Rv64i Run
open Layout (ChunkWidths)
open BinaryJoltQed.Full (InstructionSet)

/-! ### Advice -/

/-- The advice witness of a region: `L` bytes for a region of advice length `L`, and nothing
without a region. -/
def AdviceBytes : Option AdviceShape → Type
  | none => Unit
  | some advice => Fin advice.byteLength.toNat → BitVec 8

/-- Byte `i` of the advice, and zero past its length. -/
def adviceByte (advice : AdviceShape) (bytes : AdviceBytes (some advice)) (i : ℕ) : BitVec 8 :=
  if h : i < advice.byteLength.toNat then bytes ⟨i, h⟩ else 0

/-- The advice word at RAM word `k`. Word `startWord + j` holds bytes `8j` through `8j + 7`,
least significant first, with zero bytes past the length. Words before the region are zero.
`crates/binary-jolt-tracer/src/source_trace/ram.rs::load_io_doubleword`,
`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight` -/
def adviceWord (advice : AdviceShape) (bytes : AdviceBytes (some advice)) (k : ℕ) : BitVec 64 :=
  if advice.startWord.toNat ≤ k then
    let j := k - advice.startWord.toNat
    BitVec.ofNat 64 (∑ b : Fin 8, (adviceByte advice bytes (8 * j + b.val)).toNat * 256 ^ b.val)
  else 0

/-- The initial program and advice words: the image words XOR the advice words.
Without a region they are the image words.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
def memoryOf : (advice : Option AdviceShape) → (ℕ → BitVec 64) → AdviceBytes advice →
    ℕ → BitVec 64
  | none, image, _ => image
  | some advice, image, bytes => fun k => image k ^^^ adviceWord advice bytes k

/-! ### The program -/

/-- The source program agrees with the public rows and the initial RAM, for any instruction set.

Read `SourceProgram I cfg low pub image source` as three conditions. Each listed instruction
lowers to the valid row at its PC. Each valid row has a listed instruction. The four bytes at
each listed PC decode to the instruction. The bytes matter because two instructions can lower
to the same row.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
structure SourceProgram (I : InstructionSet) (configuration : Configuration) {a b : ℕ}
    (lowestAddress : UInt64) (pub : PublicRows a b) (image : ℕ → Option (BitVec 8))
    (source : I.Program) : Prop where
  /-- Each listed instruction lowers to the valid row at its PC. -/
  lowers : ∀ pc instruction, source pc = some instruction →
    ∃ k row, rowIndex pub pc = some k ∧
      I.lower configuration lowestAddress.toBitVec pc instruction = some row ∧
      Constraints.Run.StoresRow configuration pub k row
  /-- Each valid row has a listed instruction. -/
  listed : ∀ pc k, rowIndex pub pc = some k → pub.valid k = true → (source pc).isSome = true
  /-- The four bytes at each listed PC decode to the instruction. -/
  decodes : ∀ pc instruction, source pc = some instruction →
    InstructionSet.CodeAt image pc instruction

/-- At the base set the source program is today's `Spec.SourceProgram`. -/
theorem sourceProgram_rv64im_iff {configuration : Configuration}
    (base : BaseAdmitted configuration) (source : Rv64i.Program) :
    SourceProgram Full.rv64im configuration base.lowestAddress base.pub (ramImage base) source ↔
      Spec.SourceProgram configuration base source :=
  ⟨fun h => ⟨h.lowers, h.listed, h.decodes⟩, fun h => ⟨h.lowers, h.listed, h.decodes⟩⟩

/-- Every invalid row, a hole below the extent or padding above it, is zero in every field but
the geometric PC. Rust builds such rows as `BytecodeRow::default()`, so its packed sheet holds
zero there. The public row arrays must agree, since the relation reads them.

`SourceProgram` fixes every field of a valid row. This fixes the invalid rows. It is the
`invalid` field of `Configured.RowsEncoded`, which today's programs carry
(`Configured.RowsEncoded.invalidRowsZero`).
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::place_sorted` -/
def InvalidRowsZero {a b : ℕ} (pub : PublicRows a b) : Prop :=
  ∀ k, pub.valid k = false →
    (∀ q, pub.variant k q = false) ∧ (∀ s, pub.shiftKind k s = false) ∧
    (∀ s, pub.accessKind k s = false) ∧ (∀ s, pub.keyKind k s = false) ∧
    pub.branch k = false ∧ pub.store k = false ∧ (∀ u, pub.rs1Ra k u = false) ∧
    (∀ u, pub.rs2Ra k u = false) ∧ (∀ u, pub.rdWa k u = false) ∧ pub.imm k = 0 ∧
    pub.pcImm k = 0

/-- Rows encoded under a configuration have zero invalid rows. -/
theorem _root_.BinaryJoltQed.Protocol.Configured.RowsEncoded.invalidRowsZero {a b : ℕ}
    {configuration : Configuration} {lowestAddress : BitVec 64} {pub : PublicRows a b}
    (encoded : Configured.RowsEncoded configuration lowestAddress pub) : InvalidRowsZero pub :=
  encoded.invalid

/-- A public program: its rows, its image and its source program, with the checks of
`describe` that do not depend on the instruction set.
`crates/binary-jolt-verifier/src/program.rs::PublicProgram` -/
structure PublicSource (I : InstructionSet) (configuration : Configuration) (frame : Frame) where
  /-- The packed rows, `2^logKBytecode` of each field. -/
  rows : BytecodeRows
  /-- The nonzero image words as `(word index, word)`, indices increasing. -/
  image : Array (UInt64 × UInt64)
  /-- The instruction at each listed PC. -/
  source : I.Program
  /-- Every row array has `2^logKBytecode` entries. -/
  sized : rows.Sized frame.logKBytecode
  /-- The image checks of `describe`. -/
  imageOk : ImageOk frame.lowestAddress image
  /-- The PC range is aligned and does not wrap. -/
  pcRange : (rows.toRows frame.metadata.pcBase frame.logKBytecode).PcRangeFits
  /-- Row 0, the row of `pcBase`, is valid. -/
  first : (rows.toRows frame.metadata.pcBase frame.logKBytecode).valid
    ⟨0, Nat.two_pow_pos _⟩ = true
  /-- The frame's extent is the extent of the rows. -/
  extentOf : frame.extent = rows.extent
  /-- Holes and padding rows are zero in every field but the geometric PC. -/
  invalidZero : InvalidRowsZero (rows.toRows frame.metadata.pcBase frame.logKBytecode)
  /-- The image starts at or above the RAM word of `RAM_START_ADDRESS`, above the public I/O.
  Rust's `ImageInsideIo` check passes. Read `floor` as Rust's `image_floor`.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
  imageFloor : ∃ floor, frame.memoryLayout.remapped ramStart = .ok floor ∧
    floor ≤ imageStartOf frame.lowestAddress image
  /-- The padded image region ends inside RAM. Rust's `ImageOutsideRam` check passes.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
  imageEnd : imageStartOf frame.lowestAddress image + 2 ^ logImageWordsOf image ≤
    2 ^ frame.logKRam
  /-- The source program agrees with the rows and the initial RAM. -/
  sourceProgram : SourceProgram I configuration frame.lowestAddress
    (frame.pub rows (imageMemory image)) (frame.ramImage (imageMemory image)) source

/-- A program that a committed table may encode: its code and its image words. -/
structure CommittedSource (I : InstructionSet) where
  /-- The instruction at each listed PC. -/
  code : I.Program
  /-- The image word at each RAM word index. -/
  imageWord : ℕ → BitVec 64

/-- The committed tables of an instruction set and what it means for one to encode a program.
The committed-program package defines both. This module takes them as parameters.

`Encodes key table program` says that `table` is the committed form of `program` under `key`.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
structure CommittedOracle (I : InstructionSet) where
  /-- The committed table of a key. -/
  Table : {configuration : Configuration} → ValidMetadata configuration → Type
  /-- The table encodes the program. -/
  Encodes : {configuration : Configuration} → (key : ValidMetadata configuration) →
    Table key → CommittedSource I → Prop

/-- The program part of an instance: a public program, or the committed table of a key.
`crates/binary-jolt-verifier/src/program.rs::Program` -/
def ProgramData (I : InstructionSet) (oracle : CommittedOracle I) (configuration : Configuration)
    (frame : Frame) : ProgramIndex configuration → Type
  | .publicProgram => PublicSource I configuration frame
  | .committed key => oracle.Table key

/-- The registration accepts a public program's image and static table exponents. The image
exponent comes from the image. The static table exponent is one face bit over the longer face:
the program table, or the image at four words per row. A committed key's exponents are checked
by `ProgramIndex.Admitted`, so this asks nothing of a committed table.
`descriptor/domain.rs::RegistrationDescriptor::validate_metadata_restrictions`,
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::log_rows` -/
def ProgramData.Registered {I : InstructionSet} {oracle : CommittedOracle I}
    (r : Full.Epoch1.Registration) {frame : Frame} :
    (index : ProgramIndex r.configuration) → ProgramData I oracle r.configuration frame index →
      Prop
  | .publicProgram, program =>
    Full.maskContains r.sizes.imageBits (logImageWordsOf program.image) = true ∧
      Full.maskContains r.sizes.staticRowBits
        (1 + max frame.logKBytecode (logImageWordsOf program.image - 2)) = true
  | .committed _, _ => True

/-! ### The instance -/

/-- The public input of a full shape.

Read `Instance I oracle s` as the statement the verifier admitted for shape `s` with
instruction set `I`. Everything in it is public. The program behind a committed table, the step
count and the advice bytes are not. The frame matches the shape's dimensions, a committed key's
metadata and the advice region of the memory layout. A committed key's lowest address is the
layout's, and its image starts above the public I/O region.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
structure Instance (I : InstructionSet) (oracle : CommittedOracle I) (s : Shape) where
  /-- The admitted statement. -/
  frame : Frame
  /-- The shape passed admission. -/
  admitted : s.Admitted
  /-- The RAM exponent is the shape's. -/
  ramExponent : frame.logKRam = s.ramExponent
  /-- The bytecode exponent is the shape's. -/
  bytecodeExponent : frame.logKBytecode = s.bytecodeExponent
  /-- A committed key carries the frame's metadata and extent. -/
  keyMatches : ∀ key, s.index = .committed key →
    key.toProgramMetadata = frame.metadata ∧ key.extent.toNat = frame.extent
  /-- A committed key's lowest address is the memory layout's, the lower advice start.
  Rust's `LowestAddressMismatch` check passes.
  `crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
  keyLowestAddress : ∀ key, s.index = .committed key →
    key.lowestAddress.toNat = frame.memoryLayout.lowestAddress
  /-- A committed key's image starts at or above the RAM word of `RAM_START_ADDRESS`, so the
  public I/O and advice words lie below it. Rust's `ImageInsideIo` check passes. Read `floor`
  as Rust's `image_floor`, the remapped word index of `RAM_START_ADDRESS`.
  `crates/binary-jolt-verifier/src/statement.rs::Statement::check_memory`, `:99-101`
  (`image_floor`) -/
  keyAboveIo : ∀ key, s.index = .committed key →
    ∃ floor, frame.memoryLayout.remapped ramStart = .ok floor ∧ floor ≤ key.imageStart.toNat
  /-- The advice region starts at the remapped untrusted advice address and has its capacity. -/
  adviceMatches : ∀ advice, s.adviceRegion = some advice →
    frame.memoryLayout.remapped frame.memoryLayout.untrustedAdviceStart.toNat =
      .ok advice.startWord.toNat ∧
    advice.capacityBytes = frame.memoryLayout.maxUntrustedAdviceSize
  /-- The statement fits the registration's statement caps. The public I/O words, with both
  control words, are at most the cap and `2^22`. The layout's untrusted advice size is at most
  the advice cap.
  `descriptor/production.rs::RegistrationDescriptor::validate_statement_caps`,
  `crates/binary-jolt-verifier/src/admission/bounds.rs::ContextBound::io_words` -/
  statementCaps : wordCount frame.inputs + wordCount frame.outputs + 2 ≤
      min s.registration.statementCaps.publicIoWordsMax (2 ^ 22) ∧
    frame.memoryLayout.maxUntrustedAdviceSize.toNat ≤ s.registration.statementCaps.adviceBytesMax
  /-- Under `ap` the final PC is not in the odd tail: its row lies below the extent. Rows at or
  past the extent sit at odd PCs under `ap`, so Rust's `FinalPcPastExtent` check rejects them.
  `FinalPcChecked` in the frame covers the other checks of `check_final_pc`.
  `crates/binary-jolt-verifier/src/statement.rs::check_final_pc`,
  `crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::in_odd_tail` -/
  finalInText : s.configuration.ap = true →
    (frame.finalPc.toNat - frame.metadata.pcBase.toNat) / 4 < frame.extent
  /-- The public program, or the committed table. -/
  program : ProgramData I oracle s.configuration frame s.index
  /-- The registration accepts a public program's image and static table exponents. -/
  registered : ProgramData.Registered s.registration s.index program

end BinaryJoltQed.Spec.Full.Epoch1
