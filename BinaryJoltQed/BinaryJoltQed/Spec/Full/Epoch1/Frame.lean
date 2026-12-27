import BinaryJoltQed.Spec.Defs.Relation.PublicRun
import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# The admitted statement of a full shape

The frame is the admitted statement without the program rows and image. It holds the program
metadata, the memory layout, the public inputs and outputs, the panic bit, the final PC, the RAM
widths and the protected words. Its proof fields are the conditions an admitted statement meets.
Rust checks most of them in preprocessing, before it reads the proof body. It checks the advice
regions and builds the protected words again in the memory read stage, after it draws the
register read coefficients. Public and committed programs share the frame.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`

Today's `BaseAdmitted` holds a `ConfiguredProgram`, whose rows must lower RV64IM instructions.
A program with add-on instructions has other rows, so the frame keeps only the statement data.
Every frame accessor copies its `BaseAdmitted` counterpart, so `Frame.ofBase` agrees with today
by `rfl`. `BaseAdmitted` does not record every check of `admitBase`, so `Frame.ofBase` takes the
others as `BaseChecks`.

## Main definitions

* `Shape.traceExponent`, `Shape.ramExponent`, `Shape.bytecodeExponent`, `Shape.headerAt`,
  `Shape.index`, `Shape.adviceRegion`: the only places that read shape fields.
* `memoryBoundsChecked`: Rust's public memory bounds on the statement data alone.
* `Frame`, `BaseChecks`, `Frame.ofBase`: the admitted statement data, and its value at today's
  admission.

## Main results

* `checkMemoryBounds_eq`: today's memory bounds check is `memoryBoundsChecked`.
* `Frame.pub_ofBase`, `Frame.ramImage_ofBase`, `Frame.initial_ofBase`, `Frame.ramWindow_ofBase`:
  the frame of today's admission gives today's rows, image, start and window.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Protocol Tables Rv64i Run
open Layout (ChunkWidths)

/-! ### Shape accessors

The shape type is still changing, so this section holds every read of its fields. -/

/-- The trace exponent `log_T` of a full shape. -/
abbrev Shape.traceExponent (s : Shape) : ℕ := s.logT

/-- The RAM word exponent `log_K_ram` of a full shape. -/
abbrev Shape.ramExponent (s : Shape) : ℕ := s.logKRam.toNat

/-- The bytecode row exponent `log_K_bytecode` of a full shape. -/
abbrev Shape.bytecodeExponent (s : Shape) : ℕ := s.logKBytecode

/-- The execution header of a full shape with final PC `pc`. -/
abbrev Shape.headerAt (s : Shape) (pc : UInt64) :
    Spec.Epoch1.Header s.configuration s.traceExponent :=
  s.core.header pc

/-- How the verifier knows the program: public rows or a committed key. -/
abbrev Shape.index (s : Shape) : ProgramIndex s.configuration := s.program

/-- The untrusted advice region of a full shape, if any. -/
abbrev Shape.adviceRegion (s : Shape) : Option AdviceShape := s.advice

/-! ### The admitted statement -/

/-- Rust's public memory bounds on the statement data alone. The memory layout is canonical. Its
lowest address is the program's. The RAM exponent is at most the layout's bound. The inputs and
outputs fit their maxima.

Read `memoryBoundsChecked m lowest inputs outputs a`, where `lowest` is the program's lowest
address and `a` the RAM exponent. It is today's `Spec.checkMemoryBounds` with the statement
fields as arguments, so that a committed key can use it too. `checkMemoryBounds_eq` proves the
two agree.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
def memoryBoundsChecked (m : Transcript.MemoryLayout) (lowestAddress : UInt64)
    (inputs outputs : ByteArray) (logKRam : ℕ) : Except AdmissionError Unit := do
  let canonical ← m.canonical.mapError .memoryLayout
  if canonical.words ≠ m.words then throw .nonCanonicalMemoryLayout
  if lowestAddress.toNat ≠ m.lowestAddress then throw .lowestAddressMismatch
  let maxRamK ← m.maxRamK.mapError .ramBound
  if Nat.log2 maxRamK < logKRam then throw .ramTooLarge
  if m.maxInputSize.toNat < inputs.size then throw .inputsTooLong
  if m.maxOutputSize.toNat < outputs.size then throw .outputsTooLong

/-- Today's memory bounds check is `memoryBoundsChecked` on the statement fields. -/
theorem checkMemoryBounds_eq {configuration : Configuration}
    (statement : ConfiguredStatement configuration) (logKRam : ℕ) :
    Spec.checkMemoryBounds statement logKRam =
      memoryBoundsChecked statement.memoryLayout statement.program.lowestAddress
        statement.inputs statement.outputs logKRam :=
  rfl

/-- The admitted statement of one execution, for a public or a committed program.

It holds the fields of today's `BaseAdmitted` without the program rows and image: the program
metadata and extent, the device, the final PC, the RAM widths, the I/O indices and the protected
words. The proof fields are the checks admission made. Read `ioOf` as "the I/O indices are what
`PublicIoMemory::new` computes", and `protectedOf` likewise for `ProtectedWords::new`.
`crates/binary-jolt-verifier/src/statement.rs::Statement`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
structure Frame where
  /-- The program metadata: `pc_base`, the entry PC, the lowest address and `log_K_bytecode`. -/
  metadata : ProgramMetadata
  /-- One past the highest valid bytecode row. -/
  extent : ℕ
  /-- `device.memory_layout`. -/
  memoryLayout : Transcript.MemoryLayout
  /-- `device.inputs`. -/
  inputs : ByteArray
  /-- `device.outputs`. -/
  outputs : ByteArray
  /-- `device.panic`. -/
  panic : Bool
  /-- The header's final PC. -/
  finalPc : UInt64
  /-- The chunk widths whose sum is the RAM exponent. -/
  widths : ChunkWidths
  /-- The I/O mask and segment word indices. -/
  io : PublicIo
  /-- `io` is the record `PublicIoMemory::new` builds from the device. -/
  ioOf : PublicIo.of memoryLayout inputs outputs = .ok io
  /-- The lowest address is a multiple of 8. -/
  ramAligned : metadata.lowestAddress.toNat % 8 = 0
  /-- The `2^a` RAM words end by `2^64`. -/
  ramFits : metadata.lowestAddress.toNat + 8 * 2 ^ Tables.logKRam widths ≤ 2 ^ 64
  /-- The bytecode chunk widths sum to the program's bytecode exponent. Rust builds both width
  lists from the two exponents, so this holds by construction.
  `crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration` -/
  bytecodeAgree : Tables.logKBytecode widths = metadata.logKBytecode
  /-- `check_layout` passed, and the widths are the layout it builds. Rust builds the native
  layout from the two exponents alone: `chunk_counts` picks the chunk counts and
  `balanced_widths` splits each exponent, the same for every configuration (`layoutOf`). Its
  `from_widths` then checks each width and the one-sheet bound (`LayoutFacts`). The layout that
  a record placement later selects for the committed table is the placement's, not these widths.
  `crates/binary-jolt-verifier/src/statement.rs::check_layout`,
  `crates/binary-jolt-arith/src/layout.rs::Layout::new_with_configuration`,
  `crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
  nativeLayout : layoutOf metadata.logKBytecode (Tables.logKRam widths) = some widths ∧
    LayoutFacts metadata.logKBytecode (Tables.logKRam widths) widths
  /-- `check_final_pc` passed. -/
  finalChecked : FinalPcChecked metadata.pcBase metadata.logKBytecode finalPc
  /-- The protected RAM word intervals `[s, e)`. -/
  protectedWords : List (ℕ × ℕ)
  /-- `protectedWords` is `ProtectedWords::new` on the statement. -/
  protectedOf : protectedWordsOf memoryLayout metadata.pcBase.toNat extent
    (2 ^ Tables.logKRam widths) = .ok protectedWords
  /-- The public memory bounds passed: a canonical layout at the program's lowest address, RAM
  within the layout's bound, and inputs and outputs within their maxima.
  `crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
  bounds : memoryBoundsChecked memoryLayout metadata.lowestAddress inputs outputs
    (Tables.logKRam widths) = .ok ()
  /-- The I/O mask ends inside RAM. Rust's `IoRangeTooLarge` check passes.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
  maskFits : io.maskEnd ≤ 2 ^ Tables.logKRam widths
  /-- The code starts at or above the lowest address and ends inside RAM. Rust's
  `CodeOutsideRam` check passes.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
  codeEnd : (codeRamEnd memoryLayout.lowestAddress metadata.pcBase.toNat extent).any
    (· ≤ 2 ^ Tables.logKRam widths) = true
  /-- Both advice regions of the layout are aligned and end inside RAM. Rust checks them even
  when no advice is supplied.
  `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
  adviceRegions : adviceRegionsCheck memoryLayout (2 ^ Tables.logKRam widths) = none

/-- The checks of today's `admitBase` that `BaseAdmitted` does not record: the native layout,
the memory bounds, the I/O mask, the code range and the advice regions. `admitBase` makes each
one, so every admitted `base` passes them.
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
structure BaseChecks {configuration : Configuration} (base : BaseAdmitted configuration) :
    Prop where
  /-- The widths are those of `check_layout` for the two exponents. -/
  nativeLayout : layoutOf base.statement.program.logKBytecode (Tables.logKRam base.widths) =
    some base.widths
  /-- The public memory bounds passed. -/
  bounds : Spec.checkMemoryBounds base.statement (Tables.logKRam base.widths) = .ok ()
  /-- The I/O mask ends inside RAM. -/
  maskFits : base.io.maskEnd ≤ 2 ^ Tables.logKRam base.widths
  /-- The code starts at or above the lowest address and ends inside RAM. -/
  codeEnd : (codeRamEnd base.statement.memoryLayout.lowestAddress
    base.statement.program.pcBase.toNat base.statement.program.extent).any
    (· ≤ 2 ^ Tables.logKRam base.widths) = true
  /-- Both advice regions are aligned and end inside RAM. -/
  adviceRegions : adviceRegionsCheck base.statement.memoryLayout
    (2 ^ Tables.logKRam base.widths) = none

/-- The frame of today's admission result: the same statement data without the program rows.
`checks` supplies the admission checks that `BaseAdmitted` does not record.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
def Frame.ofBase {configuration : Configuration} (base : BaseAdmitted configuration)
    (checks : BaseChecks base) : Frame where
  metadata := base.statement.program.toProgramMetadata
  extent := base.statement.program.extent
  memoryLayout := base.statement.memoryLayout
  inputs := base.statement.inputs
  outputs := base.statement.outputs
  panic := base.statement.panic
  finalPc := base.finalPc
  widths := base.widths
  io := base.io
  ioOf := base.ioOf
  ramAligned := base.ramAligned
  ramFits := base.ramFits
  bytecodeAgree := base.layout.2.2.2.2
  nativeLayout := ⟨checks.nativeLayout, base.layout.2⟩
  finalChecked := base.finalChecked
  protectedWords := base.protectedWords
  protectedOf := base.protectedOf
  bounds := checks.bounds
  maskFits := checks.maskFits
  codeEnd := checks.codeEnd
  adviceRegions := checks.adviceRegions

namespace Frame

variable (frame : Frame)

/-- The RAM exponent `a`, the sum of the RAM widths. -/
abbrev logKRam : ℕ := Tables.logKRam frame.widths

/-- The program-table exponent `b`. -/
abbrev logKBytecode : ℕ := frame.metadata.logKBytecode

/-- The lowest RAM byte address. -/
abbrev lowestAddress : UInt64 := frame.metadata.lowestAddress

/-- The input word at RAM word `k`, zero outside the input segment. -/
def inputWord (k : ℕ) : UInt64 :=
  if frame.io.inputIndex ≤ k ∧ k < frame.io.inputIndex + wordCount frame.inputs
  then wordLE frame.inputs (k - frame.io.inputIndex) else 0

/-- The output word at RAM word `k`, zero outside the output segment. -/
def outputWord (k : ℕ) : UInt64 :=
  if frame.io.outputIndex ≤ k ∧ k < frame.io.outputIndex + wordCount frame.outputs
  then wordLE frame.outputs (k - frame.io.outputIndex) else 0

/-- The initial RAM: the program and advice words `memory` XOR the input words.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
def initialRam (memory : ℕ → BitVec 64) (k : Fin (2 ^ frame.logKRam)) : BitVec 64 :=
  memory k.val ^^^ (frame.inputWord k.val).toBitVec

/-- `IoMask[k] = [maskStart ≤ k < maskEnd]`. -/
def ioMask (k : Fin (2 ^ frame.logKRam)) : Bool :=
  decide (frame.io.maskStart ≤ k.val ∧ k.val < frame.io.maskEnd)

/-- `ValIo[k]`: the input and output words at their indices, zero elsewhere. -/
def valIo (k : Fin (2 ^ frame.logKRam)) : BitVec 64 :=
  (if frame.io.inputIndex ≤ k.val ∧ k.val < frame.io.inputIndex + wordCount frame.inputs
    then frame.inputWord k.val else frame.outputWord k.val).toBitVec

/-- The public rows of the run: the bytecode rows `rows` and the RAM columns of this frame.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
def pub (rows : BytecodeRows) (memory : ℕ → BitVec 64) :
    PublicRows frame.logKRam frame.logKBytecode :=
  { (rows.withRam frame.metadata.pcBase #[] default frame.metadata.entryPc
      frame.finalPc).toRows frame.logKRam frame.logKBytecode with
    initialRam := frame.initialRam memory, ioMask := frame.ioMask, valIo := frame.valIo }

/-- The RAM window at the lowest address, without Zicclsm. -/
def window : Rv64i.Window (2 ^ frame.logKRam) :=
  Run.windowOf _ frame.lowestAddress.toBitVec frame.ramAligned frame.ramFits

/-- The RAM window of the run: crossing accesses follow the configuration's Zicclsm bit.
`crates/binary-jolt-tracer/src/source_trace/memory.rs::SourceProgram::memory_access_with_second_word` -/
def ramWindow (configuration : Configuration) : Window (2 ^ frame.logKRam) :=
  { frame.window with zicclsm := configuration.zicclsm }

/-- The byte address of byte `byte` of RAM word `word`. -/
def ramByteAddress (word byte : ℕ) : ℕ :=
  frame.lowestAddress.toNat + 8 * word + byte

/-- The initial byte at each address in the RAM window, and `none` outside it. -/
def ramImage (memory : ℕ → BitVec 64) (address : ℕ) : Option (BitVec 8) :=
  let start := frame.ramByteAddress 0 0
  let offset := address - start
  let word := offset / 8
  let byte := offset % 8
  if inside : start ≤ address ∧ word < 2 ^ frame.logKRam then
    some (wordByte (frame.initialRam memory ⟨word, inside.2⟩) byte)
  else none

/-- The initial Sail memory: every byte of every RAM word. -/
def initialMemory (memory : ℕ → BitVec 64) : Std.ExtHashMap ℕ (BitVec 8) :=
  Std.ExtHashMap.ofList <|
    (List.finRange (2 ^ frame.logKRam)).flatMap fun word =>
      (List.range 8).map fun byte =>
        (frame.ramByteAddress word.val byte, wordByte (frame.initialRam memory word) byte)

/-- Start at the entry PC with zero registers, HTIF disabled and the initial memory.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
def initial (memory : ℕ → BitVec 64) : SailState :=
  let entry : Word := frame.metadata.entryPc.toBitVec
  let joltState := init_state entry #[] initialDevice ⟨#[], 0⟩
  let registers := Step.setReg (WholeRun.sailRegs joltState entry 0 false)
    Register.htif_tohost_base none
  { registers with mem := frame.initialMemory memory }

end Frame

/-- The image words of a public program at each RAM word index, zero off the image. -/
def imageMemory (image : Array (UInt64 × UInt64)) (k : ℕ) : BitVec 64 :=
  (match image.find? (fun entry : UInt64 × UInt64 => entry.1.toNat = k) with
    | some (_, v) => v
    | none => 0).toBitVec

/-- The image words of today's admitted program. -/
abbrev baseMemory {configuration : Configuration} (base : BaseAdmitted configuration) :
    ℕ → BitVec 64 :=
  imageMemory base.statement.program.image

section OfBase

variable {configuration : Configuration} (base : BaseAdmitted configuration)
  (checks : BaseChecks base)

/-- The frame of today's admission gives today's public rows. -/
theorem Frame.pub_ofBase :
    (Frame.ofBase base checks).pub base.statement.program.rows (baseMemory base) = base.pub :=
  rfl

/-- The frame of today's admission gives today's RAM image. -/
theorem Frame.ramImage_ofBase :
    (Frame.ofBase base checks).ramImage (baseMemory base) = Spec.ramImage base :=
  rfl

/-- The frame of today's admission gives today's initial Sail state. -/
theorem Frame.initial_ofBase :
    (Frame.ofBase base checks).initial (baseMemory base) = Spec.Epoch1.initial base :=
  rfl

/-- The frame of today's admission gives today's RAM window. -/
theorem Frame.ramWindow_ofBase :
    (Frame.ofBase base checks).ramWindow configuration = Spec.ramWindow configuration base :=
  rfl

end OfBase

end BinaryJoltQed.Spec.Full.Epoch1
