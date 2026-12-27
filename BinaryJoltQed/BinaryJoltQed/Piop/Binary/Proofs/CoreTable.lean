import BinaryJoltQed.Piop.Binary.Defs.ColumnWords
import BinaryJoltQed.Piop.Binary.Defs.CoreTable
import BinaryJoltQed.Piop.Binary.Defs.TiledView
import BinaryJoltQed.Piop.Binary.Proofs.ColumnWords
import BinaryJoltQed.Piop.Binary.Proofs.ReflectedWords
import BinaryJoltQed.Piop.Openings.Defs.Oracle

/-!
# The binary product's reading of the core table holds bits

The trace sources of `Defs/CoreTable.lean` are ring expressions in the cells of sheet zero and in
public bits. Over $\mathbb{F}_{2^{128}}$, of characteristic two, such an expression of bits is a
bit (`Protocol/Constraints/Bitness.lean`). So the base view `BinaryView.ofTrace` meets
`BinaryView.SourcesBoolean` as soon as sheet zero and the high increments hold bits.

The second half ties the committed cells to the oracle. When every cell is a bit, a cell is
`ofBool` of `SizedTable.cellTable` at its address. The oracle's answer of `ColumnAccess.Agrees` is
then the multilinear extension of `cellTable`, and a placed family over `cellTable` reads the
oracle's cell at every address in the table, on every sheet.

## Main statements

* `TraceSources.wordTable_isBit`, `TraceSources.adviceTable_isBit`: each source table is a bit.
* `TraceSources.sourcesBoolean`: `SourcesBoolean` of the base view of the core's trace.
* `TraceSources.sourcesBoolean_of_cellsBoolean`: the same from Boolean committed cells.
* `SizedTable.cells_eq_cellTable`: a cell that is a bit is `ofBool` of the cell table at its
  address.
* `Openings.ColumnAccess.answer_eq_cellTable`: the oracle answers with the multilinear
  extension of the cell table.
* `PlacedBinaryFamily.cell_eq_cells`: a placed family over the cell table reads the oracle's
  cells.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier Verifier.Transcript
open Reduce.Cycles (TableView committedValuesAt)
open VirtualOperands (SourceId)
open Protocol.Tables (IsBit ofBool bitHom)

/-- A bit is the field element of some Boolean. -/
theorem exists_bool_of_isBit {x : F128} (h : IsBit x) : ∃ b : Bool, x = if b then 1 else 0 := by
  rcases h with h | h
  · exact ⟨false, by simp [h]⟩
  · exact ⟨true, by simp [h]⟩

namespace TraceSources

variable {admitted : Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- **Sheet zero as a Boolean table**: a cell is set when it is 1. -/
def boolTrace (data : O.Data) : Fin (2 ^ admitted.logT) → Fin 256 → Bool :=
  fun j y => decide (sources.bits data j y = 1)

/-- **Sheet zero is the embedding of its Boolean table** when every trace cell is a bit. -/
theorem bits_eq_ofBool {data : O.Data} (hTrace : sources.TraceBoolean data) :
    sources.bits data = fun j y => (ofBool (sources.boolTrace data j y) : F128) := by
  funext j y
  rcases hTrace j y with h | h <;> simp [boolTrace, ofBool, h]

/-- **The high increments as a Boolean table**: a bit is set when it is 1. -/
def boolHigh (data : O.Data) : Fin 64 → Fin (2 ^ admitted.logT) → Bool :=
  fun i j => decide (sources.high data i j = 1)

/-- **The high increments are the embedding of their Boolean table** when each is a bit. -/
theorem high_eq_ofBool {data : O.Data} (hHigh : sources.HighBoolean data) :
    sources.high data = fun i j => (ofBool (sources.boolHigh data i j) : F128) := by
  funext i j
  rcases hHigh i j with h | h <;> simp [boolHigh, ofBool, h]

/-- **Every word-source entry is a bit**, for the sources that the binary products gather.

Why the premises: `hTrace` says sheet zero holds bits, and `hHigh` says the high increments do.
The register reads are then bits by `registerRead_isBit` and `reflectedRead_isBit`, and `Imm`
by `Protocol.Tables.imm_isBit`. -/
theorem wordTable_isBit {data : O.Data} (hTrace : sources.TraceBoolean data)
    (hHigh : sources.HighBoolean data) {source : SourceId}
    (hMem : source ∈ BinaryKind.gf128.sources) (i : Fin 64) (j : Fin (2 ^ admitted.logT)) :
    IsBit (sources.wordTable data source i j) := by
  have hEmbed := Protocol.Tables.embed_eq_mapTable (F := F128) (sources.boolTrace data)
  simp only [BinaryKind.sources, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [wordTable] <;>
    (try rw [bits_eq_ofBool sources hTrace]) <;> (try rw [high_eq_ofBool sources hHigh])
  · exact registerRead_isBit _ _ _ _ 0 i j
  · exact registerRead_isBit _ _ _ _ 1 i j
  · exact registerRead_isBit _ _ _ _ 2 i j
  · rw [embedHigh_eq_map, hEmbed, registerRead_map, Protocol.Tables.incTable_map, ← map_add]
    exact Protocol.Tables.isBit_bitHom _
  · exact Or.inl rfl
  · exact Protocol.Tables.imm_isBit _ _ _ i j
  · exact reflectedRead_isBit _ _ _ _ _ 0 i j
  · exact reflectedRead_isBit _ _ _ _ _ 1 i j
  · exact reflectedRead_isBit _ _ _ _ _ 2 i j

/-- **The `ADVICE` selector is a bit at every cycle**, when sheet zero holds bits. It is the
fetch of a public Boolean row indicator. -/
theorem adviceTable_isBit {data : O.Data} (hTrace : sources.TraceBoolean data)
    (j : Fin (2 ^ admitted.logT)) : IsBit (sources.adviceTable data j) := by
  have hRows : Memory.Bytecode.adviceRowTable sources.bytecode = fun k =>
      bitHom (ofBool (decide (Memory.Bytecode.rowVariant sources.bytecode k =
        some .ADVICE)) : ZMod 2) := by
    funext k
    rw [Protocol.Tables.map_ofBool]
    rfl
  rw [adviceTable, bits_eq_ofBool sources hTrace,
    Protocol.Tables.embed_eq_mapTable (F := F128) (sources.boolTrace data), hRows,
    Protocol.Tables.fetch_map]
  exact Protocol.Tables.isBit_bitHom _

/-- A source other than `ADVICE` reads its word table below bit 64 and zero elsewhere. -/
theorem source_of_ne_advice (data : O.Data) {source : SourceId} (hNe : source ≠ .advice)
    (cycle bit : ℕ) :
    sources.source data source cycle bit =
      if h : cycle < 2 ^ admitted.logT ∧ bit < 64 then
        sources.wordTable data source ⟨bit, h.2⟩ ⟨cycle, h.1⟩ else 0 := by
  unfold TraceSources.source
  by_cases hCycle : cycle < 2 ^ admitted.logT
  · by_cases hBit : bit < 64
    · cases source <;> simp_all
    · cases source <;> simp_all
  · simp [hCycle]

/-- **The base view of the core's trace meets `SourcesBoolean`.** At every cycle, each word
source that a binary product gathers holds a 64-bit word, and `ADVICE` holds a selector.

Why the premises: `hTrace` says sheet zero of the core table holds bits. It holds for the
epoch-1 committed tables, which read a Boolean witness (`SizedTable.CellsBoolean`,
`TraceSources.traceBoolean_of_cellsBoolean`). `hHigh` says the high increments hold bits. It is
a fact of the GF link's Boolean table, which the development does not model.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::shape` -/
theorem sourcesBoolean {data : O.Data} (hTrace : sources.TraceBoolean data)
    (hHigh : sources.HighBoolean data) :
    (BinaryView.ofTrace sources).SourcesBoolean data := by
  refine ⟨fun source hMem hShape cycle => ?_, fun cycle => ?_⟩
  · have hNe : source ≠ .advice := by
      rintro rfl
      simp [SourceId.shape] at hShape
    refine isWordColumn_of_bits (fun bit => ?_) (fun bit hBit => ?_)
    · change ∃ b : Bool, sources.source data source cycle bit = _
      rw [source_of_ne_advice sources data hNe]
      by_cases h : cycle < 2 ^ admitted.logT ∧ bit < 64
      · simp only [h, and_self, ↓reduceDIte]
        exact exists_bool_of_isBit (sources.wordTable_isBit hTrace hHigh hMem _ _)
      · simp only [h, ↓reduceDIte]
        exact ⟨false, by simp⟩
    · change sources.source data source cycle bit = 0
      have hOut : ¬(cycle < 2 ^ admitted.logT ∧ bit < 64) := fun h => absurd h.2 (by omega)
      rw [source_of_ne_advice sources data hNe]
      simp only [hOut, ↓reduceDIte]
  · change ∃ selector, sources.source data .advice cycle = _
    by_cases hCycle : cycle < 2 ^ admitted.logT
    · obtain ⟨b, hb⟩ :=
        exists_bool_of_isBit (sources.adviceTable_isBit hTrace ⟨cycle, hCycle⟩)
      exact ⟨b, funext fun bit => by simp [TraceSources.source, scalarColumn, hCycle, hb]⟩
    · exact ⟨false, funext fun bit => by simp [TraceSources.source, scalarColumn, hCycle]⟩

/-- **Sheet zero holds bits when every committed cell does.** -/
theorem traceBoolean_of_cellsBoolean {data : O.Data} (h : sources.table.CellsBoolean data) :
    sources.TraceBoolean data :=
  fun _ _ => h _ _

/-- **The base view of a core table meets `SourcesBoolean` when every committed cell and every
high increment is a bit.** The reflected high words are Rust's reads, not an input.

Why the premises: `hCells` says every committed cell is a bit. The epoch-1 tables meet it with no
premise (`Composition.traceView_cellsBoolean`, `Epoch1.Original.table_cellsBoolean`). `hHigh`
says the high increments hold bits; it holds with no premise when they are zero.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::shape` -/
theorem sourcesBoolean_of_cellsBoolean {data : O.Data} (hCells : sources.table.CellsBoolean data)
    (hHigh : sources.HighBoolean data) : (BinaryView.ofTrace sources).SourcesBoolean data :=
  sources.sourcesBoolean (sources.traceBoolean_of_cellsBoolean hCells) hHigh

end TraceSources

end BinaryJoltQed.Piop.Binary

namespace BinaryJoltQed.Piop.Reduce.Cycles.SizedTable

open Interactive Verifier Verifier.Transcript
open Protocol.Tables (IsBit ofBool)

variable {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)

/-- **Cells that are written as `if b then 1 else 0` are bits.** This is how the epoch-1
committed tables define their cells. -/
theorem cellsBoolean_of_bool {data : O.Data}
    (b : Fin (2 ^ logT) → Fin (256 * 2 ^ view.logCommittedSheets) → Bool)
    (h : ∀ j z, view.cells data j z = if b j z then 1 else 0) : view.CellsBoolean data := by
  intro j z
  rw [h]
  cases b j z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The cell table at an address in the table reads the cell there**: cycle `r % 2^t` of
committed column `(r / 2^t) * 256 + c`, when that cell is a bit. -/
theorem cellTable_eq {data : O.Data} (h : view.CellsBoolean data) {c r : ℕ}
    (hSheet : r / 2 ^ logT < 2 ^ view.logCommittedSheets) (hColumn : c < 256) :
    (ofBool (view.cellTable data (c, r)) : F128) =
      view.cells data ⟨r % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ⟨r / 2 ^ logT * 256 + c, view.sheetColumn_lt hSheet hColumn⟩ := by
  have hIn : r / 2 ^ logT < 2 ^ view.logCommittedSheets ∧ c < 256 := ⟨hSheet, hColumn⟩
  rcases h ⟨r % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      ⟨r / 2 ^ logT * 256 + c, view.sheetColumn_lt hSheet hColumn⟩ with h | h <;>
    simp [cellTable, hIn, ofBool, h]

/-- The address of committed column `z` at cycle `j` lies in sheet `z / 256` at cycle `j`. -/
theorem cellAddress_row (z : Fin (256 * 2 ^ view.logCommittedSheets))
    (j : Fin (2 ^ logT)) :
    (view.cellAddress z j).2 % 2 ^ logT = j ∧
      (view.cellAddress z j).2 / 2 ^ logT = (z : ℕ) / 256 := by
  have hPos := Nat.two_pow_pos logT
  refine ⟨?_, ?_⟩
  · simp only [cellAddress]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  · simp only [cellAddress]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt j.2, Nat.zero_add]

/-- **A cell that is a bit is the embedding of the cell table at its address.** -/
theorem cells_eq_cellTable {data : O.Data} (h : view.CellsBoolean data)
    (j : Fin (2 ^ logT)) (z : Fin (256 * 2 ^ view.logCommittedSheets)) :
    view.cells data j z = ofBool (view.cellTable data (view.cellAddress z j)) := by
  obtain ⟨hMod, hDiv⟩ := view.cellAddress_row z j
  have hSheet : (view.cellAddress z j).2 / 2 ^ logT < 2 ^ view.logCommittedSheets := by
    rw [hDiv]; have := z.2; omega
  have hColumn : (view.cellAddress z j).1 < 256 := Nat.mod_lt _ (by norm_num)
  rw [show view.cellAddress z j = ((view.cellAddress z j).1, (view.cellAddress z j).2) from rfl,
    view.cellTable_eq h hSheet hColumn]
  have hz : (view.cellAddress z j).2 / 2 ^ logT * 256 + (view.cellAddress z j).1 = z := by
    rw [hDiv]
    show (z : ℕ) / 256 * 256 + (z : ℕ) % 256 = z
    omega
  congr 1
  · exact Fin.ext hMod.symm
  · exact Fin.ext hz.symm

end BinaryJoltQed.Piop.Reduce.Cycles.SizedTable

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier Verifier.Transcript
open Reduce.Cycles (SizedTable TableView committedValuesAt)
open Protocol.Tables (ofBool)

/-- **The oracle answers with the multilinear extension of the cell table.** Take a column
access whose answers agree with the committed cells (`ColumnAccess.Agrees`). When every cell is
a bit, the answer at a column point and a cycle point is the multilinear extension of the cell
table: first in the cycle variables, then in the column and sheet variables.

How to read it: `cellTable data (cellAddress z j)` is the bit of committed column `z` at cycle
`j`. A placed binary family whose `table` is `view.cellTable` therefore reads the cells that the
oracle opens.

Why the premises: `hAgree` is the opening's law for the oracle. `hBits` says every committed
cell is a bit, which the epoch-1 tables give by construction (`SizedTable.cellsBoolean_of_bool`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::bits_at` -/
theorem _root_.BinaryJoltQed.Piop.Openings.ColumnAccess.answer_eq_cellTable
    {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}
    (access : Openings.ColumnAccess view) (hAgree : access.Agrees)
    {data : O.Data} (hBits : view.CellsBoolean data)
    (columnPoint : Fin (Openings.columnRounds view) → F128)
    (cyclePoint : Fin admitted.logT → F128) :
    access.read (access.query columnPoint cyclePoint)
        (O.answer data (access.query columnPoint cyclePoint)) =
      Protocol.EvalContext.mleAt columnPoint (fun vertex =>
        Protocol.EvalContext.mleAt cyclePoint (fun j =>
          (ofBool (view.cellTable data
            (view.cellAddress (Openings.committedColumn view vertex) j)) : F128))) := by
  have h : access.read (access.query columnPoint cyclePoint)
      (O.answer data (access.query columnPoint cyclePoint)) =
      Protocol.EvalContext.mleAt columnPoint (fun vertex =>
        committedValuesAt view cyclePoint data (Openings.committedColumn view vertex)) :=
    hAgree data columnPoint cyclePoint
  refine h.trans (congrArg (Protocol.EvalContext.mleAt columnPoint) (funext fun vertex => ?_))
  show Protocol.EvalContext.mleAt cyclePoint
      (fun j => view.cells data j (Openings.committedColumn view vertex)) = _
  exact congrArg (Protocol.EvalContext.mleAt cyclePoint)
    (funext fun j =>
      SizedTable.cells_eq_cellTable view hBits j (Openings.committedColumn view vertex))

/-- **A placed family over the cell table reads the oracle's cells.** At an address `(c, r)`
that the placement gives the family and that lies in the table, the family's committed bit, as
a field element, is the core table's cell of cycle `r % 2^t` and committed column
`(r / 2^t) * 256 + c`. This holds on every sheet, not only the first.

Why the premises: `hBits` says every committed cell is a bit. `hNames` says the placement gives
the family the address `(c, r)`, an in-sheet column and a row. `hSheet` and `hColumn` say that
address lies in the committed table. -/
theorem PlacedBinaryFamily.cell_eq_cells {admitted : Admitted} {O : OracleBundle}
    {view : TableView admitted O} {logT : ℕ} {gf : Bool}
    (family : PlacedBinaryFamily O view.cellTable logT gf) {data : O.Data}
    (hBits : view.CellsBoolean data) {c r : ℕ}
    (hSheet : r / 2 ^ admitted.logT < 2 ^ view.logCommittedSheets) (hColumn : c < 256)
    (hNames : family.NamesCell (c, r)) :
    (ofBool (family.cell data (c, r)) : F128) =
      view.cells data ⟨r % 2 ^ admitted.logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ⟨r / 2 ^ admitted.logT * 256 + c, view.sheetColumn_lt hSheet hColumn⟩ := by
  rw [← SizedTable.cellTable_eq view hBits hSheet hColumn, PlacedBinaryFamily.cell]
  simp only [hNames, ↓reduceIte]

end BinaryJoltQed.Piop.Binary
