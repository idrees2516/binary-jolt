import BinaryJoltQed.Piop.Binary.Defs.ReflectedWords
import BinaryJoltQed.Piop.Binary.Defs.Roles
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Configured
import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Table
import BinaryJoltQed.Protocol.Constraints.Bitness

/-!
# What a binary product reads from the core's committed table

The core of the verifier commits one table of cells, read through `Reduce.Cycles.TableView`:
`cells data j z` is the cell of cycle `j` and committed column `z`. Sheet zero, the first 256
columns, holds the RV64I trace. This file reads the two things a binary family needs from it.

* **The trace sources.** A binary product gathers the words `Rs1Value`, `Rs2Value`,
  `RdPreValue`, `RdOut` and `Imm`, the scalar `ADVICE`, and for Xgf128 the reflected high words.
  They are the router's cycle values that Rust's `SourceId::native_value` reads, evaluated on
  sheet zero. `Imm` and `ADVICE` are epoch-1 native tables of `Protocol/Tables`. The register
  words read the register state with the high halves of pair writes (`registerRead`,
  `reflectedRead`), which is the native state when no pair write happens. The high increment
  is the one input that sheet zero does not hold.
* **The committed cells.** `SizedTable.cellTable` reads each cell as a bit at the address that
  `Full.Rect.cell` gives: an in-sheet column and a row. Row `r` is cycle `r % 2^t` of sheet
  `r / 2^t`. A placed family takes it as its `table`.

## Main definitions

* `TraceSources`: the core table, the configured bytecode and the high increments.
* `TraceSources.bits`, `TraceSources.wordTable`, `TraceSources.adviceTable`,
  `TraceSources.source`: sheet zero and the source tables read from it.
* `TraceSources.TraceBoolean`, `TraceSources.HighBoolean`: sheet zero, and the high increments,
  hold bits.
* `BinaryView.ofTrace`: the base view whose sources are those tables.
* `SizedTable.cellAddress`, `SizedTable.cellTable`, `SizedTable.CellsBoolean`: the address of a
  committed cell, the committed cells as bits by address, and the premise that every cell is a
  bit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier Verifier.Transcript
open Reduce.Cycles (TableView)
open VirtualOperands (SourceId Weight)

/-- **What the trace sources of a binary product are read from.**

How to read it: `table` is the core's committed table. `bytecode` is the configured program,
which gives the public rows that the native tables fetch. `high data i j` is bit `i` of the high
increment of cycle `j`: what a pair write stores in the partner of its destination.

Why `high` is an input: Rust opens it as the GF link's `LinkTable` in the register value
evaluation. The link's tables are not modeled, so the memory batches take it as a parameter too
(`Memory.Read.HighIncrements`). It is zero when no GF family is present, and then every register
source is the native one (`pairState_zero`, `registerRead_zero`).
`claims/val_evaluation.rs::RegistersValEvaluationSymbolic::output_expression` -/
structure TraceSources (admitted : Admitted) (O : OracleBundle) where
  /-- The core's committed table. -/
  table : TableView admitted O
  /-- The configured program whose rows the native tables fetch. -/
  bytecode : Memory.Bytecode.NativeConfiguration admitted
  /-- The high increment of each cycle, by word bit and cycle. -/
  high : O.Data → Fin 64 → Fin (2 ^ admitted.logT) → F128

namespace TraceSources

variable {admitted : Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- Sheet zero has 256 columns, so it fits among the committed columns. -/
theorem sheetZero_le (view : TableView admitted O) : 256 ≤ 256 * 2 ^ view.logCommittedSheets :=
  Nat.le_mul_of_pos_right 256 (Nat.two_pow_pos _)

/-- **Sheet zero of the core table**: the cell of cycle `j` and trace column `y < 256`. -/
def bits (data : O.Data) : Fin (2 ^ admitted.logT) → Fin 256 → F128 :=
  fun j y => sources.table.cells data j (Fin.castLE (sheetZero_le sources.table) y)

/-- **The word sources on the Boolean cube**: bit `i` at cycle `j` of each word source. A source
that no binary product gathers reads zero.

How to read it: `Rs1Value`, `Rs2Value` and `RdPreValue` are the register reads over the state
with pair writes (`registerRead`). `RdOut` is `RdPreValue + Inc`, as Rust decomposes it. `Imm`
is the native table `Imm`. The three high words are the reflected reads (`reflectedRead`). All
are read on sheet zero.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`,
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::affine` -/
def wordTable (data : O.Data) (source : SourceId) (i : Fin 64) (j : Fin (2 ^ admitted.logT)) :
    F128 :=
  let widths := admitted.widths
  let bits := sources.bits data
  let rows := sources.bytecode.pub
  let high := sources.high data
  let cfg := sources.bytecode.configuration
  match source with
  | .rs1Value => registerRead widths bits rows high 0 i j
  | .rs2Value => registerRead widths bits rows high 1 i j
  | .rdPreValue => registerRead widths bits rows high 2 i j
  | .rdOut => registerRead widths bits rows high 2 i j + Protocol.Tables.incTable bits i j
  | .imm => Protocol.Tables.imm widths bits rows i j
  | .rs1Hi => reflectedRead cfg widths bits rows high 0 i j
  | .rs2Hi => reflectedRead cfg widths bits rows high 1 i j
  | .rdPreHi => reflectedRead cfg widths bits rows high 2 i j
  | _ => 0

/-- **The `ADVICE` selector at each cycle**: the fetch of the program's advice-row indicator.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`
-/
def adviceTable (data : O.Data) (j : Fin (2 ^ admitted.logT)) : F128 :=
  Protocol.Tables.fetch admitted.widths (sources.bits data)
    (Memory.Bytecode.adviceRowTable sources.bytecode) j

/-- **The trace table of each source**, by cycle and then word bit.

How to read it: a word source is its word table at bits below 64 and zero from bit 64 on. A
scalar source, here only `ADVICE`, is constant in the bit. Every cycle past the trace reads
zero.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::shape` -/
def source (data : O.Data) (source : SourceId) : Weight F128 :=
  fun cycle bit =>
    if hCycle : cycle < 2 ^ admitted.logT then
      match source with
      | .advice => sources.adviceTable data ⟨cycle, hCycle⟩
      | _ =>
        if hBit : bit < 64 then sources.wordTable data source ⟨bit, hBit⟩ ⟨cycle, hCycle⟩
        else 0
    else 0

/-- **Sheet zero holds bits.** Every trace cell is the field element 0 or 1.

Why it is a premise: `TableView` takes the cells as field elements. The epoch-1 tables read
them from a Boolean witness, as `if cell then 1 else 0`; see `SizedTable.CellsBoolean`. -/
def TraceBoolean (data : O.Data) : Prop :=
  ∀ j y, Protocol.Tables.IsBit (sources.bits data j y)

/-- **The high increments hold bits.** Every bit of every high increment is 0 or 1.

Why it is a premise: the high increment is an input here (`TraceSources.high`). In Rust it is a
table of the GF link, whose committed cells are bits. With it and `TraceBoolean`, every register
source is a bit. -/
def HighBoolean (data : O.Data) : Prop :=
  ∀ i j, Protocol.Tables.IsBit (sources.high data i j)

end TraceSources

/-- **The base view of the core's trace.** Its trace exponent is the admitted one, and its
sources are the trace sources read from the core table.

How to read it: a base view gives a placed family only its trace exponent and its sources
(`BinaryView.onPlacedFamily`). The family's view replaces the pointer too
(`BinaryView.decodedBy`). So the other fields here are placeholders: a Zbc kind, an empty
record table and zero committed words. -/
def BinaryView.ofTrace {admitted : Admitted} {O : OracleBundle}
    (sources : TraceSources admitted O) : BinaryView O where
  kind := .carryless
  logT := admitted.logT
  logRecords := 0
  live := 0
  live_le := Nat.zero_le _
  classOf _ := none
  classOf_isSome record := by simp
  source := sources.source
  pointer _ _ := 0
  committed _ _ _ := 0

end BinaryJoltQed.Piop.Binary

namespace BinaryJoltQed.Piop.Reduce.Cycles.SizedTable

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)

/-- A column of sheet `s` lies among the committed columns when `s` is a committed sheet. -/
theorem sheetColumn_lt {sheet column : ℕ} (hSheet : sheet < 2 ^ view.logCommittedSheets)
    (hColumn : column < 256) : sheet * 256 + column < 256 * 2 ^ view.logCommittedSheets := by
  omega

/-- **The address of a committed cell**, as `Full.Rect.cell` numbers it: the in-sheet column
`z % 256` and the row `(z / 256) * 2^t + j` of committed column `z` at cycle `j`. Row `r` is
cycle `r % 2^t` of sheet `r / 2^t`.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
def cellAddress (z : Fin (256 * 2 ^ view.logCommittedSheets)) (j : Fin (2 ^ logT)) :
    ℕ × ℕ :=
  ((z : ℕ) % 256, (z : ℕ) / 256 * 2 ^ logT + j)

/-- **The committed cells as bits, by address.** The address `(c, r)` is an in-sheet column and
a row, as `Full.Rect.cell` gives them. It names cycle `r % 2^t` of committed column
`(r / 2^t) * 256 + c`. A cell is set when the table holds 1 there. An address outside the
table is unset.

Why the translation: a family placed past the first sheet has rows of `2^t` or more. Rust maps
row `r` to sheet `r / 2^t` and its cycle bits.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell`,
`terminal/plan.rs::Builder::placement` -/
def cellTable (data : O.Data) (cell : ℕ × ℕ) : Bool :=
  if h : cell.2 / 2 ^ logT < 2 ^ view.logCommittedSheets ∧ cell.1 < 256 then
    decide (view.cells data ⟨cell.2 % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      ⟨cell.2 / 2 ^ logT * 256 + cell.1, view.sheetColumn_lt h.1 h.2⟩ = 1)
  else false

/-- **Every committed cell is a bit.**

Why it is a premise: `SizedTable` takes the cells as field elements. The committed tables of
the epoch-1 composition read a Boolean witness, so each cell is `if cell then 1 else 0`. See
`Composition.traceView` in `Piop/Composition/Defs/Selection.lean` and `Original.table` in
`Piop/Composition/Proofs/Reduction/Original.lean`.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
def CellsBoolean (data : O.Data) : Prop :=
  ∀ j z, Protocol.Tables.IsBit (view.cells data j z)

end BinaryJoltQed.Piop.Reduce.Cycles.SizedTable
