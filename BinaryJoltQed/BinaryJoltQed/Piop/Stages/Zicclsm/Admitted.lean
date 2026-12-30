import BinaryJoltQed.Constraints.Run.Defs.Routes
import BinaryJoltQed.Piop.Stages.Cycles.Reduce
import BinaryJoltQed.Piop.Stages.Zicclsm.KeyLink
import BinaryJoltQed.Piop.Stages.Zicclsm.Occupancy
import BinaryJoltQed.Piop.Stages.Zicclsm.Rows
import BinaryJoltQed.Spec.Defs.Program

/-!
# The admitted Zicclsm instance and its input claims

A public single-segment proof of `RV64I_Zicclsm` (mask 2) is admitted with its own layout: when a
straddle family is declared, Rust chooses the bytecode and RAM chunk counts jointly with the
straddle segments, among the layouts of one trace sheet. The straddle records sit in rectangles
of the committed table, in sheet 0's spare columns or in growth sheets above the trace.

The input claims `ZicclsmPre` read the straddle rows decoded from the committed cells
(`Zicclsm/Rows.lean`). The native part is the RV64I precondition read with the mask-2 lane
routes, with the record counts in the Variant router's sources and the store records' increments
in the RAM history. The straddle part says that the decoded tables are in range, that every live
record agrees with the key words of its cycle, that the records cover the crossing cycles, and
that the pointer digits of every live record are one-hot. When no family is declared the
straddle part holds vacuously and the native part is the configured precondition with no records
(`zicclsmPre_iff_of_any_eq_false`).

## Scope

Every record dimension is at most 32 (`ZicclsmAdmitted.records_le`, so `ZicclsmAdmitted.M_le`):
the dimension of a declared table is $m = \lceil \log_2 R \rceil$ (`records_clog`) and its rank
count $R$ fits 32 bits (`ranks_lt`). The trace exponent is a byte (`ZicclsmAdmitted.logT_lt`).
These bounds keep the error of the front, `(4t + 61 + valueBindLoss) / |F|`
(`outerToSlotsZicclsmCells_errBound`), below $2^{12} / 2^{128}$: $t < 256$, and
`valueBindLoss ≤ 79` by `ZicclsmOccupancy.valueBindLoss_le_of_records_le` at $n = 32$. No lemma here
states the combined bound.

`ZicclsmAdmitted` is an abstract admission: it does not carry every Rust check on the straddle
tables. A declared family may have zero ranks ($R = 0$ and $m = 0$ meet `ranks_le` and
`records_clog`), and `placement` is any assignment of rectangles that gives an absent family none
(`rects_eq_nil`). That the placement is the allocator's is the separate premise
`ZicclsmAdmitted.PlacementAllocated` (`Zicclsm/AdmittedHonest.lean`). That the trace view and the
bit table read one committed table is `TableAgreesZicclsm`, which no statement of this
development takes as a premise.

## Main definitions

* `zicclsmConfiguration`: the configuration of mask 2.
* `statementPublicRows`: the public rows of a configured statement, as `Spec.BaseAdmitted.pub`
  builds them.
* `ZicclsmAdmitted`: the admitted instance; it coerces to its `StageLayout`, its statement is a
  mask-2 configured statement, and its public rows are those of its statement
  (`ZicclsmAdmitted.pub_eq`).
* `ZicclsmAdmitted.straddleRowsOf`, `StraddleDigitsOneHot`: the decoded straddle rows of the
  committed data and the one-hot condition on their digits.
* `StraddleReading`, `ZicclsmAdmitted.readingOf`: the record counts and increments that the
  native relations read, from the decoded rows.
* `ZicclsmNativePre`, `ZicclsmStraddlePre`, `ZicclsmPre`: the input claims.
* `TableAgreesZicclsm`: the trace view and the bit table read the same committed data, and the
  placed rectangles hold bits.

## Main statements

* `ZicclsmAdmitted.encoded`, `ZicclsmAdmitted.sourceRows`: the public rows are encoded under
  mask 2, and every valid one is the mask-2 lowering of a source instruction.
* `ZicclsmAdmitted.records_le`: the record dimension of every family is at most 32.
* `ZicclsmAdmitted.M_le`, `ZicclsmAdmitted.logT_lt`: the largest record dimension is at most 32
  and the trace exponent is below 256.
* `ZicclsmAdmitted.readingOf_of_any_eq_false`: with no family the reading is zero.
* `zicclsmPre_iff_of_any_eq_false`: with no family `ZicclsmPre` is `ConfiguredPre` with no
  records and the routes of an absent load family.
* `ZicclsmAdmitted.straddleRowsOf_cycle_lt`, `ZicclsmAdmitted.straddleTablesValid_of_oneHot`:
  one-hot digits give the cycle conjunct of `StraddleTablesValid`, which then needs only the
  base-word bound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open Interactive (OracleBundle)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Protocol.Tables (LaneRouter PublicRows ofBool)
open BinaryJoltQed.Records.PublicTiles (Census)
open BinaryJoltQed.Piop.Straddle (Family Table Projected)
open BinaryJoltQed.Verifier (PublicIo Statement protectedWordsOf wordCount wordLE)
open BinaryJoltQed.Verifier.Decode (Header)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **The configuration `RV64I_Zicclsm`** (mask 2): RV64I with misaligned loads and stores.
`crates/binary-jolt-arith/src/configuration.rs::Configuration::zicclsm` (lines 72-74) -/
abbrev zicclsmConfiguration : Configuration :=
  { Configuration.rv64i with zicclsm := true }

/-! ## The public rows of a statement -/

section PublicRows

variable {cfg : Configuration} (statement : Spec.ConfiguredStatement cfg) (io : PublicIo)

/-- The image word of the statement's program at RAM word `k`, zero off the image. -/
def statementImageWord (k : ℕ) : UInt64 :=
  match statement.program.image.find? (·.1.toNat = k) with
  | some (_, v) => v
  | none => 0

/-- The input word at RAM word `k`, zero outside the input segment.
`crates/binary-jolt-verifier/src/statement.rs::input_words` -/
def statementInputWord (k : ℕ) : UInt64 :=
  if io.inputIndex ≤ k ∧ k < io.inputIndex + wordCount statement.inputs then
    wordLE statement.inputs (k - io.inputIndex)
  else 0

/-- The output word at RAM word `k`, zero outside the output segment. -/
def statementOutputWord (k : ℕ) : UInt64 :=
  if io.outputIndex ≤ k ∧ k < io.outputIndex + wordCount statement.outputs then
    wordLE statement.outputs (k - io.outputIndex)
  else 0

/-- **The public rows of a configured statement**: the program's packed rows with the final PC,
the initial RAM image XOR the inputs, the I/O mask and the I/O words. This is
`Spec.BaseAdmitted.pub` read from the statement, the final PC and the I/O indices alone, at any
exponents.
`crates/binary-jolt-verifier/src/public/bytecode.rs::packed_columns` (lines 33-83) -/
def statementPublicRows (finalPc : UInt64) (a b : ℕ) : PublicRows a b :=
  { (statement.program.rows.withRam statement.program.pcBase #[] default
      statement.program.entryPc finalPc).toRows a b with
    initialRam := fun k => (statementImageWord statement k.val).toBitVec ^^^
      (statementInputWord statement io k.val).toBitVec
    ioMask := fun k => decide (io.maskStart ≤ k.val ∧ k.val < io.maskEnd)
    valIo := fun k =>
      (if io.inputIndex ≤ k.val ∧ k.val < io.inputIndex + wordCount statement.inputs then
        statementInputWord statement io k.val
      else statementOutputWord statement io k.val).toBitVec }

end PublicRows

/-! ## The admitted instance -/

/-- **The admitted Zicclsm instance**: the mask-2 statement and the header, the layout, the
public rows, the protected words, the straddle occupancy, the public shape of each declared
record table, the placement of its rectangles, and the admission checks of the RAM base, the
layout, the record tables, the image region and the final PC.

The statement is a `Spec.ConfiguredStatement` of mask 2, so its rows are encoded and lowered
under mask 2 (`ZicclsmAdmitted.encoded`, `ZicclsmAdmitted.sourceRows`): a load into `x0` of two,
four or eight bytes lowers to its own access kind, as in Rust
(`crates/binary-jolt-arith/src/bytecode/row.rs:212-216`).

The layout has one trace sheet: Rust skips every layout with more
(`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:748-750`), and its widths come
from `Layout::with_read_address_counts` (line 745) when a family is declared. The census and the
rank count of a family are public: the statement declares each class's capacity
(`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table`, lines
39-51, and `crates/binary-jolt-arith/src/family/capacity/table.rs::RecordTable`).

Rust declares no family of zero capacity: `RecordTable::new` rejects zero ranks
(`crates/binary-jolt-arith/src/family/capacity/table.rs:64-69`), so `straddle_table` returns
`None` (`crates/binary-jolt-verifier/src/statement/straddle.rs:50`). It also rejects a placement
with too few rectangles for a declared family
(`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles`, lines 380-383).
Neither condition is a field here. -/
structure ZicclsmAdmitted where
  /-- The admitted statement, with its program encoded and lowered under mask 2. -/
  statement : Spec.ConfiguredStatement zicclsmConfiguration
  /-- The admitted header. -/
  header : Header
  /-- The trace exponent and the chunk widths. -/
  layout : StageLayout
  /-- The layout's trace exponent is the header's.
  `crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::log_T` -/
  logT_eq : layout.logT = header.logT.toNat
  /-- The RAM widths give the header's `log_K_ram`. -/
  logKRam_eq : layout.logKRam = header.logKRam.toNat
  /-- `log K_ram ≥ 5`: `check_layout` rejects a smaller RAM exponent with `RamExponentTooSmall`
  (`crates/binary-jolt-verifier/src/statement.rs:610-612`). The bound is `min_log_ram`, the
  larger of the register exponent 5 and the straddle exponent 1
  (`crates/binary-jolt-arith/src/configuration.rs:182-190`). -/
  ramFive : 5 ≤ layout.logKRam
  /-- The bytecode widths give the program's `log_K_bytecode`. -/
  logKBytecode_eq : layout.logKBytecode = statement.program.logKBytecode
  /-- The public rows of the program, with its RAM and I/O data.
  `crates/binary-jolt-verifier/src/public/bytecode.rs::packed_columns` (lines 33-83) -/
  pub : PublicRows layout.logKRam layout.logKBytecode
  /-- The lowest RAM address is a multiple of 8: `Layout::check` rejects it otherwise
  (`crates/binary-jolt-arith/src/layout.rs:471-473`). -/
  ramAligned : statement.program.lowestAddress.toNat % 8 = 0
  /-- The read-address chunks fit one sheet: Rust skips every candidate layout with
  `log_sheets() ≠ 0` (`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:748-750`),
  and `log_sheets` is zero exactly when the used columns fit one sheet
  (`crates/binary-jolt-arith/src/layout.rs:570-574`). -/
  admissible : Layout.Admissible layout.widths
  /-- The protected RAM word intervals $[s, e)$ that `memory.read` weights. -/
  protectedWords : List (ℕ × ℕ)
  /-- `protectedWords` is the result of `ProtectedWords::new`. -/
  protectedOf : protectedWordsOf statement.memoryLayout statement.program.pcBase.toNat
    statement.program.rows.extent (2 ^ layout.logKRam) = .ok protectedWords
  /-- The record dimension of each declared family. -/
  occupancy : ZicclsmOccupancy
  /-- The live count of each class of each family. -/
  census : (family : Family) → Census (Fin family.flagCount)
  /-- The physical rank count $R$ of each family. -/
  ranks : Family → ℕ
  /-- A declared table has $L \le R \le 2^{m}$; `records_clog` and `ranks_lt` bound $m$ by 32.
  `crates/binary-jolt-arith/src/family/capacity/table.rs::RecordTable::log_records` -/
  ranks_le : ∀ family m, occupancy.records family = some m →
    (census family).live ≤ ranks family ∧ ranks family ≤ 2 ^ m
  /-- The record dimension of a declared table is $m = \lceil \log_2 R \rceil$, the bit width
  of $R - 1$ (`crates/binary-jolt-arith/src/family/capacity/table.rs:76-78`). -/
  records_clog : ∀ family m, occupancy.records family = some m → m = Nat.clog 2 (ranks family)
  /-- The rank count of a declared table fits 32 bits: the descriptor builds a family's table from
  its capacity with `u32::try_from` (`crates/binary-jolt-verifier/src/statement/straddle.rs:50`). -/
  ranks_lt : ∀ family m, occupancy.records family = some m → ranks family < 2 ^ 32
  /-- The placement of the families' rectangles. -/
  placement : ZicclsmPlacement
  /-- An absent family has no rectangle (`placed_straddles`, lines 117-122). -/
  rects_eq_nil : ∀ family, occupancy.records family = none → placement.rects family = []
  /-- The I/O mask and segment word indices. -/
  io : PublicIo
  /-- `io` is the record `PublicIoMemory::new` builds from the statement
  (`crates/binary-jolt-verifier/src/statement.rs:791`). -/
  ioOf : PublicIo.of statement.memoryLayout statement.inputs statement.outputs = .ok io
  /-- The public rows are those of the statement, with the header's final PC. -/
  pub_eq : pub = statementPublicRows statement io header.finalPc layout.logKRam
    layout.logKBytecode
  /-- `ImageOutsideRam` passed: the image region ends by $2^{\mathrm{log\_K\_ram}}$ words.
  `crates/binary-jolt-verifier/src/statement.rs::Statement::check_memory` (lines 116-118) -/
  imageInRam : statement.program.imageStart + 2 ^ statement.program.logImageWords ≤
    2 ^ header.logKRam.toNat
  /-- `check_final_pc` passed on the header's final PC: it is 4-aligned, at or above `pc_base`,
  and its row lies below $2^{\mathrm{log\_K\_bytecode}}$. Admission runs it for every
  configuration (`crates/binary-jolt-verifier/src/statement.rs:749-762`, in `check_finish`;
  `crates/binary-jolt-verifier/src/statement.rs::check_final_pc`, lines 570-602). -/
  finalChecked : Verifier.FinalPcChecked statement.program.pcBase statement.program.logKBytecode
    header.finalPc

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- An admitted instance is read as its stage layout, the dimensions that the stages use. -/
instance : CoeOut ZicclsmAdmitted StageLayout := ⟨layout⟩

/-- The lowest RAM byte address. -/
abbrev lowestAddress : UInt64 := adm.statement.program.lowestAddress

/-- The chunk widths. -/
abbrev widths : Layout.ChunkWidths := adm.layout.widths

/-- The decoded table of a family from its rows: the public census, rank count and record
dimension, zero for an absent family. -/
def table (family : Family) (rows : ℕ → Projected) : Table family :=
  ⟨adm.census family, adm.ranks family, (adm.occupancy.records family).getD 0, rows⟩

/-- The occupied families' record tables, in key order. -/
def recordTables (rows : StraddleRows) : List Piop.VirtualOperands.RecordTable :=
  adm.occupancy.occupied.map fun family => Zicclsm.tableRecords (adm.table family (rows family))

/-- **The public rows are encoded under mask 2**: they read the rows of the configured program,
which are encoded under mask 2 (`Spec.ConfiguredProgram.encoded`). -/
theorem encoded :
    Configured.RowsEncoded zicclsmConfiguration adm.lowestAddress.toBitVec adm.pub := by
  have key : ∀ b (_ : b = adm.statement.program.logKBytecode)
      (pub : PublicRows adm.layout.logKRam b),
      pub = statementPublicRows adm.statement adm.io adm.header.finalPc _ b →
      Configured.RowsEncoded zicclsmConfiguration adm.lowestAddress.toBitVec pub := by
    rintro _ rfl pub rfl
    have h := adm.statement.program.encoded
    exact ⟨h.invalid, h.kinds, h.registers, h.target, h.window⟩
  exact key _ adm.logKBytecode_eq adm.pub adm.pub_eq

/-- **Every valid public row is the mask-2 lowering of a source instruction**: the public rows
read the rows of the configured program, which lists only such rows
(`Spec.ConfiguredProgram.source`). Rust builds the program's rows by lowering its source
instructions (`crates/binary-jolt-arith/src/bytecode/row.rs:212-216` for the destination-zero
variants). -/
theorem sourceRows :
    Spec.ConfiguredSourceRows zicclsmConfiguration adm.lowestAddress.toBitVec adm.pub := by
  have key : ∀ b (_ : b = adm.statement.program.logKBytecode)
      (pub : PublicRows adm.layout.logKRam b),
      pub = statementPublicRows adm.statement adm.io adm.header.finalPc _ b →
      Spec.ConfiguredSourceRows zicclsmConfiguration adm.lowestAddress.toBitVec pub := by
    rintro _ rfl pub rfl k hv
    obtain ⟨i, row, he, hl, hs⟩ := adm.statement.program.source k hv
    exact ⟨i, row, he, hl, ⟨hs.valid, hs.variant, hs.shiftKind, hs.accessKind, hs.keyKind,
      hs.branch, hs.store, hs.rs1_lt, hs.rs2_lt, hs.rd_lt, hs.rs1, hs.rs2, hs.rd, hs.imm,
      hs.pcImm⟩⟩
  exact key _ adm.logKBytecode_eq adm.pub adm.pub_eq

/-- **The record dimension of every family is at most 32**: a declared table has
$m = \lceil \log_2 R \rceil$ with $R < 2^{32}$, and an absent one reads dimension 0. -/
theorem records_le (family : Family) : (adm.occupancy.records family).getD 0 ≤ 32 := by
  cases h : adm.occupancy.records family with
  | none => exact Nat.zero_le _
  | some m =>
    rw [Option.getD_some, adm.records_clog family m h]
    exact Nat.clog_le_of_le_pow (adm.ranks_lt family m h).le

/-- **The largest record dimension is at most 32** (`records_le` for both families). -/
theorem M_le : adm.occupancy.M ≤ 32 :=
  adm.occupancy.M_le_of_records_le adm.records_le

/-- **The trace exponent is below 256**: the header stores $\log T$ as one byte
(`Verifier.Header.logT`). -/
theorem logT_lt : adm.layout.logT < 256 := by
  rw [adm.logT_eq]
  exact UInt8.toNat_lt _

end ZicclsmAdmitted

/-- **The image exponent of a configured program is at least two**: `p.logImageWords`, the
number of bits of an image word index (`log_image_words`), is at least `MIN_LOG_IMAGE_WORDS`,
the `2` of `logImageWordsOf`
(`crates/binary-jolt-verifier/src/commitment.rs:62`). -/
theorem two_le_configuredLogImageWords {cfg : Configuration} (p : Spec.ConfiguredProgram cfg) :
    2 ≤ p.logImageWords :=
  le_max_right _ _

/-! ## The reading of the records -/

/-- **What the native relations read from the records**: the record count of each family at
each cycle, which the Variant router adds to its sources at `64 · 13` and `64 · 14`, and the
record increment of each RAM word, bit and cycle, which the RAM history adds to the native
increment.
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474), and
`RamValEvaluationSymbolic::with_port_writes` at
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:213` -/
structure StraddleReading (L : StageLayout) where
  /-- The live record count of each family at each cycle. -/
  count : Family → Fin (2 ^ L.logT) → F128
  /-- The record increment of each RAM word and bit at each cycle. -/
  increment : Fin (2 ^ L.logKRam) → Fin 64 → Fin (2 ^ L.logT) → F128

/-- The reading of no record. -/
def StraddleReading.zero (L : StageLayout) : StraddleReading L :=
  ⟨fun _ _ => 0, fun _ _ _ => 0⟩

/-- Bit `i` of the increment that a store row adds to RAM word `k`: lane 0 of its $\Delta$ at
its base word $A$ and lane 1 at $A + 1$.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words` (line 49) -/
def rowIncrement (row : Projected) (k i : ℕ) : F128 :=
  let delta := row.delta.getD 0
  if k = row.baseWord then ofBool (delta.getLsbD i)
  else if k = row.baseWord + 1 then ofBool (delta.getLsbD (64 + i)) else 0

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- **The reading of the decoded rows**: the count table $\mathrm{Cnt}_P$ of each declared
family, and the increments of the live store rows at their cycles. An absent family reads
zero. -/
def readingOf (rows : StraddleRows) : StraddleReading adm.layout where
  count family j :=
    if (adm.occupancy.records family).isSome then
      Zicclsm.countTable (Zicclsm.tableRecords (adm.table family (rows family))) j.val
    else 0
  increment k i j :=
    if adm.occupancy.hasStore then
      (((List.range (adm.census .store).live).filter fun g => (rows .store g).cycle = j.val).map
        fun g => rowIncrement (rows .store g) k.val i.val).sum
    else 0

/-- With no declared family both records of the occupancy are absent. -/
theorem records_eq_none_of_any_eq_false (h : adm.occupancy.any = false) :
    adm.occupancy.load = none ∧ adm.occupancy.store = none := by
  have e := (ZicclsmOccupancy.any_eq_false_iff _).mp h
  exact ⟨congrArg ZicclsmOccupancy.load e, congrArg ZicclsmOccupancy.store e⟩

/-- **With no declared family the reading is zero.** -/
theorem readingOf_of_any_eq_false (h : adm.occupancy.any = false) (rows : StraddleRows) :
    adm.readingOf rows = .zero adm.layout := by
  obtain ⟨hl, hs⟩ := adm.records_eq_none_of_any_eq_false h
  unfold readingOf StraddleReading.zero
  congr 1
  · funext family j
    cases family <;>
      simp only [ZicclsmOccupancy.records, hl, hs, Option.isSome_none, Bool.false_eq_true,
        ite_false]
  · funext k i j
    simp only [ZicclsmOccupancy.hasStore, hs, Option.isSome_none, Bool.false_eq_true, ite_false]

end ZicclsmAdmitted

/-! ## The native input claims -/

section Native

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) (R : StraddleReading adm.layout)

/-- **The mask-2 lane routes**: the configured tensor with the presence bit of the load family.
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474) -/
def zicclsmRoutes : Constraints.Run.ConfiguredRoutes zicclsmConfiguration :=
  Constraints.Run.laneRoute zicclsmConfiguration adm.widths adm.lowestAddress.toBitVec
    adm.occupancy.hasLoad

/-- $\mathrm{RamVal}[k, i, j]$ with the record increments of the cycles before `j`. -/
def zicclsmRamVal (k : Fin (2 ^ adm.layout.logKRam)) (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    F128 :=
  Tables.ramVal adm.widths (bitsField bits) adm.pub k i j +
    ∑ l : Fin (2 ^ adm.layout.logT), (if l < j then 1 else 0) * R.increment k i l

/-- The read word $\sum_k \mathrm{RamRa}[k, j]\,\mathrm{RamVal}[k, i, j]$ on that history. -/
def zicclsmRamRead (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) : F128 :=
  ∑ k, Tables.ramRa adm.widths (bitsField bits) k j * zicclsmRamVal adm bits R k i j

/-- **The mask-2 sources**: the RV64I sources, with the record counts in the Variant router and
three Memory words, `RamReadValue`, `RdPreValue` and, with the load family, `Inc`.
`crates/binary-jolt-verifier/src/public/routes/source_list.rs::source_words_for` -/
def zicclsmSource : (r : LaneRouter) →
    Fin (2 ^ Constraints.Run.sourceBits zicclsmConfiguration.zicclsm r) →
      Fin (2 ^ adm.layout.logT) → F128
  | .variant, s, j =>
      Tables.source adm.widths (bitsField bits) adm.pub .variant s j +
        (if s.val = 64 * 13 then R.count .load j else 0) +
        (if s.val = 64 * 14 then R.count .store j else 0)
  | .memory, s, j =>
      let bit : Fin 64 := ⟨s.val % 64, Nat.mod_lt _ (by norm_num)⟩
      if s.val / 64 = 0 then zicclsmRamRead adm bits R bit j
      else if s.val / 64 = 1 then Tables.rdPre adm.widths (bitsField bits) adm.pub bit j
      else if s.val / 64 = 2 ∧ adm.occupancy.hasLoad = true then
        Tables.incTable (bitsField bits) bit j
      else 0
  | .shift, s, j => Tables.source adm.widths (bitsField bits) adm.pub .shift s j
  | .compare, s, j => Tables.source adm.widths (bitsField bits) adm.pub .compare s j
  | .branch, s, j => Tables.source adm.widths (bitsField bits) adm.pub .branch s j

/-- **The mask-2 routed witness** $Z[c, j]$ under `zicclsmRoutes`, with the sources
`zicclsmSource` and the RV64I selectors. -/
def zicclsmLaneWitness (c : Fin 448) (j : Fin (2 ^ adm.layout.logT)) : F128 :=
  (∑ r, ∑ s, ∑ h, ofBool ((zicclsmRoutes adm).route r c s h) *
      zicclsmSource adm bits R r s j * Tables.select adm.widths (bitsField bits) adm.pub r h j) +
    (if c.val = Lane.controlResidualColumn then 1 else 0)

/-- **The native input claims under mask 2**: the lane residual of the mask-2 routed witness
vanishes, the PC of cycle 0 is the entry PC, the final RAM with the record increments agrees
with the public outputs, no store and no record changes a protected word, every chunk is
one-hot, and the final row is the halt that the panic bit claims, with the mask-2 selector.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect`
(line 322) checks the record increments at the protected words. -/
def ZicclsmNativePre : Prop :=
  (∀ i j, Tables.laneResidual Encoding.theta (zicclsmLaneWitness adm bits R) i j = 0) ∧
    EntryPc adm.widths (bitsField bits) adm.pub ∧
    (∀ k i, Tables.ioMask adm.widths adm.pub k *
      (Tables.ramFinal adm.widths (bitsField bits) adm.pub k i +
        ∑ l, R.increment k i l + Tables.valIo adm.widths adm.pub k i) = 0) ∧
    (ProtectedStoresKeep adm.widths (bitsField bits) adm.pub adm.protectedWords ∧
      ∀ k i j, Tables.protectedMask (R := F128) adm.protectedWords k * R.increment k i j = 0) ∧
    ChunksOneHot adm.widths (bitsField bits) ∧
    Constraints.Run.FinalRowHalts zicclsmConfiguration adm.widths adm.pub adm.statement.panic

/-- **The configured precondition with no records**: the RV64I precondition read with the
mask-2 routes and sources of `Constraints.Run` at the empty record list. -/
def ConfiguredPre : Prop :=
  (∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField bits) [] adm.pub (zicclsmRoutes adm))
      i j = 0) ∧
    EntryPc adm.widths (bitsField bits) adm.pub ∧
    OutputsAgree adm.widths (bitsField bits) adm.pub ∧
    ProtectedStoresKeep adm.widths (bitsField bits) adm.pub adm.protectedWords ∧
    ChunksOneHot adm.widths (bitsField bits) ∧
    Constraints.Run.FinalRowHalts zicclsmConfiguration adm.widths adm.pub adm.statement.panic

/-- With no record the mask-2 sources are those of `Constraints.Run` at the empty record list. -/
theorem zicclsmSource_zero (r : LaneRouter)
    (s : Fin (2 ^ Constraints.Run.sourceBits zicclsmConfiguration.zicclsm r))
    (j : Fin (2 ^ adm.layout.logT)) :
    zicclsmSource adm bits (.zero adm.layout) r s j =
      Constraints.Run.source adm.widths (bitsField bits) [] adm.pub true adm.occupancy.hasLoad
        r s j := by
  cases r <;>
    simp only [zicclsmSource, Constraints.Run.source, zicclsmRamRead, zicclsmRamVal,
      Constraints.Run.ramRead, Constraints.Run.ramVal, Constraints.Run.recordIncrement,
      Constraints.Run.familyCount, StraddleReading.zero, Rv64i.StraddleRecord.recordsAt,
      List.filter_nil, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero,
      ite_self]

/-- With no record the mask-2 routed witness is that of `Constraints.Run`. -/
theorem zicclsmLaneWitness_zero :
    zicclsmLaneWitness adm bits (.zero adm.layout) =
      Constraints.Run.routedWitness adm.widths (bitsField bits) [] adm.pub (zicclsmRoutes adm) := by
  funext c j
  simp only [zicclsmLaneWitness, Constraints.Run.routedWitness, zicclsmSource_zero]
  rfl

/-- **With no record the native claims are `ConfiguredPre`.** -/
theorem zicclsmNativePre_zero_iff :
    ZicclsmNativePre adm bits (.zero adm.layout) ↔ ConfiguredPre adm bits := by
  rw [ZicclsmNativePre, ConfiguredPre, zicclsmLaneWitness_zero]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · simp only [OutputsAgree, StraddleReading.zero, Finset.sum_const_zero, add_zero]
  · simp only [StraddleReading.zero, mul_zero, implies_true, and_true]

end Native

/-! ## The straddle input claims -/

section Straddle

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The decoded tables are in range**: every live record of a declared family names a cycle of
the trace and a base word whose successor is a RAM word, and a store record carries its
increment. Rust stores the cycle and base pointers as one-hot digit blocks of `log T` and
`log K_ram` bits.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment` -/
def StraddleTablesValid : Prop :=
  ∀ family m, adm.occupancy.records family = some m → ∀ g < (adm.census family).live,
    (rows family g).cycle < 2 ^ adm.layout.logT ∧
      (rows family g).baseWord + 1 < 2 ^ adm.layout.logKRam ∧
      (family = .store → (rows family g).delta.isSome)

/-- **Every live record agrees with the key words of its cycle**: the access kind of the row
that the cycle fetches is the record class's kind, the cycle's RAM word is the base word, and
its byte offset is the class's. This is what the key link fixes (`Zicclsm.tableKey_agrees`).
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
def StraddleKeyLinkHolds : Prop :=
  ∀ family m, adm.occupancy.records family = some m → ∀ g, ∀ pair,
    Zicclsm.tablePair (adm.table family (rows family)) g = some pair →
      ∀ hj : (rows family g).cycle < 2 ^ adm.layout.logT,
        let j : Fin (2 ^ adm.layout.logT) := ⟨(rows family g).cycle, hj⟩
        (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).accessKind
            zicclsmConfiguration = some pair.kind ∧
          (laneParts bits adm.widths j).ramIndex.toNat = (rows family g).baseWord ∧
          (laneParts bits adm.widths j).pos.toNat % 8 = pair.offset

/-- **The records cover the crossing cycles**: at every cycle the configured crossing bit plus
the record counts of the declared families is zero in $\mathbb{F}_{2^{128}}$, which the Variant
router's crossing toggle enforces (`Zicclsm.coverage_parity`).
`crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect` -/
def StraddleCoverageHolds : Prop :=
  Zicclsm.CoverageHolds F128 adm.layout.logT
    (fun j => if hj : j < 2 ^ adm.layout.logT then
      Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub ⟨j, hj⟩
    else false)
    (adm.recordTables rows)

/-- **The straddle input claims**, each over the declared families. -/
def ZicclsmStraddlePre : Prop :=
  StraddleTablesValid adm rows ∧ StraddleKeyLinkHolds adm bits rows ∧
    (adm.occupancy.any = true → StraddleCoverageHolds adm bits rows)

end Straddle

/-! ## The input claims and the committed tables -/

variable (adm : ZicclsmAdmitted) {O : OracleBundle}

/-- **The decoded straddle rows of committed data `d`**: each rank of each family read back from
its pointer and increment cells in the placed rectangles (`decodedRows`).
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_geometries`
(lines 181-365) -/
def ZicclsmAdmitted.straddleRowsOf (view : TableView adm.layout O) (d : O.Data) : StraddleRows :=
  decodedRows adm.placement adm.ranks adm.layout.logKRam view d

/-- **The digits of every live record are one-hot**: every digit of the cycle and base pointers
of a live rank of a declared family sets at most one indicator. `StraddleTablesValid` reads the
decoded pointers; this is the condition under which a decoded digit is the value of its one set
indicator. -/
def StraddleDigitsOneHot (view : TableView adm.layout O) (d : O.Data) : Prop :=
  ∀ family m, adm.occupancy.records family = some m → ∀ g < (adm.census family).live,
    DecodedOneHot adm.placement adm.ranks adm.layout.logKRam view d family g

/-- **The input claims of the Zicclsm PIOP** at committed data `d`: the native claims on the bit
table `bitsOf d` with the reading of the decoded rows `adm.straddleRowsOf view d`, the straddle
claims on those rows, and the one-hot condition on their digits. -/
def ZicclsmPre (view : TableView adm.layout O) (bitsOf : O.Data → adm.layout.BitTable)
    (d : O.Data) : Prop :=
  ZicclsmNativePre adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d)) ∧
    ZicclsmStraddlePre adm (bitsOf d) (adm.straddleRowsOf view d) ∧
    StraddleDigitsOneHot adm view d

/-- **One-hot digits give the cycle conjunct of `StraddleTablesValid`**: when the digits of every
live record are one-hot, every live record of a declared family names a cycle of the trace
(`decodedRows_cycle_lt`). -/
theorem ZicclsmAdmitted.straddleRowsOf_cycle_lt {view : TableView adm.layout O} {d : O.Data}
    (h : StraddleDigitsOneHot adm view d) {family : Family} {m : ℕ}
    (hm : adm.occupancy.records family = some m) {g : ℕ} (hg : g < (adm.census family).live) :
    (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT :=
  decodedRows_cycle_lt _ _ _ _ _ (h family m hm g hg)

/-- **Every decoded store record carries an increment**: decoding reads the increment cells of
every rank of the store family. -/
theorem ZicclsmAdmitted.straddleRowsOf_delta_isSome (view : TableView adm.layout O) (d : O.Data)
    (g : ℕ) : (adm.straddleRowsOf view d .store g).delta.isSome := by
  show (if Family.store = .store then some _ else none : Option (BitVec 128)).isSome
  rw [ite_eq_left rfl]
  rfl

/-- **The decoded tables are in range when the digits are one-hot and the base words fit**: the
cycle conjunct follows from one-hot decoding and the increment conjunct from decoding, so only
the bound on the base word's successor remains. -/
theorem ZicclsmAdmitted.straddleTablesValid_of_oneHot {view : TableView adm.layout O}
    {d : O.Data} (h : StraddleDigitsOneHot adm view d)
    (hbase : ∀ family m, adm.occupancy.records family = some m →
      ∀ g < (adm.census family).live,
        (adm.straddleRowsOf view d family g).baseWord + 1 < 2 ^ adm.layout.logKRam) :
    StraddleTablesValid adm (adm.straddleRowsOf view d) :=
  fun family m hm g hg => ⟨adm.straddleRowsOf_cycle_lt h hm hg, hbase family m hm g hg,
    fun hs => hs ▸ adm.straddleRowsOf_delta_isSome view d g⟩

/-- With no declared family no family is declared at any dimension. -/
theorem ZicclsmAdmitted.records_ne_some_of_any_eq_false (h : adm.occupancy.any = false)
    (family : Family) (m : ℕ) : adm.occupancy.records family ≠ some m := by
  obtain ⟨hl, hs⟩ := adm.records_eq_none_of_any_eq_false h
  cases family <;>
    simp only [ZicclsmOccupancy.records, hl, hs, ne_eq, reduceCtorEq, not_false_eq_true]

/-- **With no declared family the straddle claims hold** for any decoded rows: each quantifies
over the declared families, and coverage is claimed only when one is declared. -/
theorem zicclsmStraddlePre_of_any_eq_false (h : adm.occupancy.any = false)
    (bits : adm.layout.BitTable) (rows : StraddleRows) : ZicclsmStraddlePre adm bits rows :=
  ⟨fun family m hm => absurd hm (adm.records_ne_some_of_any_eq_false h family m),
    fun family m hm => absurd hm (adm.records_ne_some_of_any_eq_false h family m),
    fun hany => absurd (h.symm.trans hany) Bool.false_ne_true⟩

/-- **With no declared family `ZicclsmPre` is `ConfiguredPre`**: the RV64I precondition read
with the mask-2 routes of an absent load family and no records. -/
theorem zicclsmPre_iff_of_any_eq_false (h : adm.occupancy.any = false)
    (view : TableView adm.layout O) (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data) :
    ZicclsmPre adm view bitsOf d ↔ ConfiguredPre adm (bitsOf d) := by
  rw [ZicclsmPre, adm.readingOf_of_any_eq_false h, zicclsmNativePre_zero_iff]
  exact and_iff_left ⟨zicclsmStraddlePre_of_any_eq_false adm h _ _,
    fun family m hm => absurd hm (adm.records_ne_some_of_any_eq_false h family m)⟩

/-- With no declared family the routes are those of an absent load family. -/
theorem zicclsmRoutes_of_any_eq_false (h : adm.occupancy.any = false) :
    zicclsmRoutes adm = Constraints.Run.laneRoute zicclsmConfiguration adm.widths
      adm.lowestAddress.toBitVec false := by
  obtain ⟨hl, -⟩ := adm.records_eq_none_of_any_eq_false h
  simp only [zicclsmRoutes, ZicclsmOccupancy.hasLoad, hl, Option.isSome_none]

variable {adm} in
/-- **The two readings of the committed data agree, and the placed rectangles hold bits**: the
view has one trace sheet and the placement's committed sheets, sheet 0 of the view is the bit
table `bitsOf d` read as field elements (`TableAgrees`), and every committed cell inside a placed
rectangle of a family is 0 or 1. The committed cell of cycle `j` and column `z` is the table cell
of in-sheet column `z mod 256` and row `⌊z / 256⌋ · T + j`. Rust's bit commitment makes every
committed cell a bit (`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`).
No statement of this development assumes this predicate: the front certificates
(`outerToSlotsZicclsm_cert`, `outerToSlotsZicclsmCells_cert`) take `view` and `bitsOf` as
independent parameters. -/
def TableAgreesZicclsm (view : TableView adm.layout O)
    (bitsOf : O.Data → adm.layout.BitTable) : Prop :=
  view.logTraceSheets = 0 ∧ view.logCommittedSheets = adm.placement.logCommittedSheets ∧
    ∀ d, tableBits view d = bitsField (bitsOf d) ∧
      ∀ family, ∀ rect ∈ adm.placement.rects family, ∀ j z,
        rect.Contains (z.val % 256) (z.val / 256 * 2 ^ adm.layout.logT + j.val) →
          view.cells d j z = 0 ∨ view.cells d j z = 1

end BinaryJoltQed.Piop.Stages
