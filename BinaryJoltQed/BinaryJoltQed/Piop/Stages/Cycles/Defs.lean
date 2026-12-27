import BinaryJoltQed.Piop.Stages.Layout
import BinaryJoltQed.Piop.Stages.TableEval
import BinaryJoltQed.Protocol.Catalogue.Batches
import BinaryJoltQed.Verifier.Stages.Reduce.Cycles

/-!
# The records of `reduce.cycles`

`reduce.cycles` reads the committed table of the trace through its oracle and reduces the claims
that the earlier stages leave about tables read from it to the values of the trace columns at one
cycle point. This file states the table, the input and output records of the stage and the values
that the verifier computes from them; `Cycles/Reduce.lean` states the stage.

The table of a trace of `2^logT` cycles has `2^{log P_C}` committed sheets of 256 columns, of
which the first `2^{log P_T}` hold the trace (`SizedTable`); committed column `z` is
`sheet · 256 + column`. The prover sends the values of the trace columns at the final point. When
the table has more committed sheets than trace sheets it *grows*: the family member then reads
the growth sheets, which the verifier cannot evaluate from the trace columns.

## Main definitions

* `SizedTable`, `TableView`: the committed table, read from the oracle data.
* `sheetZero`, `columnValuesAt`, `committedValuesAt`: sheet 0 of a row, and the columns read at a
  cycle point.
* `digitWidth`, `MirrorSet`, `mirrorIndex`: the one-hot chunks and the set that the mirror member
  tests.
* `CycleRecord`: the verifier's record of the stage's points and claimed values.
* `pointOf`, `chunkValueAt`, `flippedChunkValueAt`, `bytecodeChunk`, `ramChunk`, `digitPoint`,
  `bitsColumnWeight`: points, chunk reads and column weights.
* `AddedColumnClaim`, `TensorClaim`, `CycleBatchShape`, `CycleInput`, `CycleFamilyEndpoint`,
  `CycleOutput`: the input and output records.
* `familySize`, `familyDeferred`: the number of tensor claims; the family member defers.
* `tableAt`, `familyTerm`, `familyGrowthValue`: tables read at points and the family's values.

## Implementation notes

`CycleRecord` has the fields of the verifier model's record `Verifier.Stages.Reduce.Cycles.In`
(vectors, `folds[i]`) at a `StageLayout`, and `digitPoint` and `bitsColumnWeight` call the
verifier model's `digitPoints` and `columnWeight`, so the stage reads the same points and weights
as the verifier by definition.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

/-! ## The committed table -/

/-- **The committed table of a trace of `2^logT` cycles**, read from the data of the oracle bundle
`O`: `2^{log P_C}` committed sheets of 256 columns, of which the first `2^{log P_T}` hold the
trace. `cells data j z` is the cell of cycle `j` and committed column `z`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember` -/
structure SizedTable (logT : ℕ) (O : OracleBundle) where
  /-- `log P_T`, the number of sheet bits of the trace. -/
  logTraceSheets : ℕ
  /-- `log P_C`, the number of sheet bits of the committed table. -/
  logCommittedSheets : ℕ
  /-- The trace sheets are among the committed sheets. -/
  trace_le : logTraceSheets ≤ logCommittedSheets
  /-- The committed cells, as field elements. -/
  cells : O.Data → Fin (2 ^ logT) → Fin (256 * 2 ^ logCommittedSheets) → F128

/-- **The committed table at a stage layout**, at its trace length exponent. -/
abbrev TableView (L : StageLayout) (O : OracleBundle) : Type :=
  SizedTable L.logT O

namespace SizedTable

variable {logT : ℕ} {O : OracleBundle}

/-- `W_T = 256 P_T`, the number of trace columns, the length of the column values `C`.
`FamilyMember::trace_columns` at
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:165-167` -/
def traceColumns (view : SizedTable logT O) : ℕ := 256 * 2 ^ view.logTraceSheets

/-- The table grows when it has more committed sheets than trace sheets.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::grows` -/
def grows (view : SizedTable logT O) : Bool :=
  decide (view.logTraceSheets < view.logCommittedSheets)

/-- Trace column `y` as a committed column: the trace sheets come first. -/
def traceColumn (view : SizedTable logT O) (y : Fin view.traceColumns) :
    Fin (256 * 2 ^ view.logCommittedSheets) :=
  Fin.castLE (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by norm_num) view.trace_le)) y

/-- The trace row of cycle `j`: its `W_T` trace columns. -/
def traceRow (view : SizedTable logT O) (data : O.Data) (j : Fin (2 ^ logT)) :
    Fin view.traceColumns → F128 :=
  fun y => view.cells data j (view.traceColumn y)

end SizedTable

/-- Sheet 0 of a row of `width` columns, which holds the RV64I layout; missing entries read as
zero. -/
def sheetZero {width : ℕ} (row : Fin width → F128) : Fin 256 → F128 :=
  fun y => if hY : (y : ℕ) < width then row ⟨y, hY⟩ else 0

/-- The value of each trace column at the cycle point `r`, `Trace(r, y) = ∑_j eq(r, j)
Trace(j, y)`: the honest prover's column values `C`. -/
def columnValuesAt {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)
    (r : Fin logT → F128) (data : O.Data) : Fin view.traceColumns → F128 :=
  fun y => EvalContext.mleAt r fun j => view.traceRow data j y

/-- The value of each committed column at the cycle point `r`, growth sheets included. -/
def committedValuesAt {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)
    (r : Fin logT → F128) (data : O.Data) : Fin (256 * 2 ^ view.logCommittedSheets) → F128 :=
  fun z => EvalContext.mleAt r fun j => view.cells data j z

/-! ## Chunks -/

/-- The number of digit bits of chunk `c` in the constraint order. A chunk of `k` bits stores the
digits `1, …, 2^k − 1` in consecutive columns, and its digit `0` is one plus their sum.
`crates/binary-jolt-arith/src/layout.rs::Layout::chunks` -/
abbrev digitWidth (widths : Layout.ChunkWidths) (c : Fin (Layout.constraintChunks widths).length) :
    ℕ :=
  ((Layout.constraintChunks widths)[c]).2

/-- **A set of chunks on which `reduce.cycles` runs the mirror test**: it contains every chunk
wider than one bit (in Rust, exactly those). A one-bit chunk outside it is one-hot on Boolean bits.
`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks` -/
structure MirrorSet (widths : Layout.ChunkWidths) where
  /-- The chunks that the mirror member tests, as positions in `Layout.constraintChunks`. -/
  chunks : Finset (Fin (Layout.constraintChunks widths).length)
  /-- Every chunk outside `chunks` has a one-bit digit. -/
  digitWidth_eq_one_of_not_mem : ∀ c, c ∉ chunks → digitWidth widths c = 1

/-- The `k`-th chunk of a mirror set, in layout order; the mirror coefficient `μ_k` belongs to it.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror` -/
def mirrorIndex {widths : Layout.ChunkWidths} (M : MirrorSet widths) :
    Fin M.chunks.card → Fin (Layout.constraintChunks widths).length :=
  M.chunks.orderEmbOfFin rfl

/-- **The record of `reduce.cycles`**: the input claims, the points `x_s`, `r₃`, `r₄`, `r₅`,
`a_ram`, `a_bc` and the bytecode folds, with the fields and lengths of the verifier's
`Verifier.Stages.Reduce.Cycles.In` at the layout `L`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
structure CycleRecord (L : StageLayout) where
  /-- The eight input claims of the stages before. -/
  claims : Verifier.Stages.Reduce.Cycles.Claims
  /-- `x_s`, from `router.slots`. -/
  x : Vector F128 17
  /-- `r₃`, from `router.cycles`. -/
  r₃ : Vector F128 L.logT
  /-- `r₄`, from `memory.read`. -/
  r₄ : Vector F128 L.logT
  /-- `r₅`, from `memory.value`. -/
  r₅ : Vector F128 L.logT
  /-- `a_ram`, from `memory.read`. -/
  aRam : Vector F128 L.logKRam
  /-- `a_bc`, from `memory.bytecode`. -/
  aBc : Vector F128 L.logKBytecode
  /-- The bytecode folds `h_w`, from `memory.bytecode`. -/
  folds : Vector F128 5

/-- The digit points of every chunk in `Layout::chunks()` order, sliced from `a_bc`, `a_ram` and
`x_s` by the verifier's `Verifier.Stages.Reduce.digitPoints` (the body of
`Verifier.Stages.Reduce.Cycles.digitPointsOf`). -/
def CycleRecord.digitPoints {L : StageLayout} (record : CycleRecord L) : List (List F128) :=
  Verifier.Stages.Reduce.digitPoints L.widths record.aBc.toArray record.aRam.toArray
    record.x.toArray

/-- A vector of field elements as a point, coordinate `0` first. -/
def pointOf {n : ℕ} (vector : Vector F128 n) : Fin n → F128 :=
  fun i => vector[i]

/-- **The digit vector of chunk `c` read at the digit point `u`** from one row of 256 column values:
`Chunk_c(u, row) = ∑_v eq(u, v) e_{c,v}`, where `e_{c,v}` is the restored entry
(`Tables.mirrorChunk`): the stored column for `v ≥ 1`, and one plus the sum of the stored columns
for `v = 0`.
`crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` -/
def chunkValueAt (widths : Layout.ChunkWidths) (row : Fin 256 → F128)
    (c : Fin (Layout.constraintChunks widths).length) (u : Fin (digitWidth widths c) → F128) :
    F128 :=
  ∑ v : Fin (2 ^ digitWidth widths c),
    Protocol.eq u (Protocol.bits v) * Tables.mirrorChunk widths (fun _ : Fin 1 => row) c v 0

/-- **The complemented digit vector of chunk `c` read at `u`**, `∑_v eq(u, v) e_{c,v̄}`, which is
`Chunk_c(1 + u, row)` (`Tables.mirrorFlip`).
`crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` -/
def flippedChunkValueAt (widths : Layout.ChunkWidths) (row : Fin 256 → F128)
    (c : Fin (Layout.constraintChunks widths).length) (u : Fin (digitWidth widths c) → F128) :
    F128 :=
  ∑ v : Fin (2 ^ digitWidth widths c),
    Protocol.eq u (Protocol.bits v) * Tables.mirrorFlip widths (fun _ : Fin 1 => row) c v 0

/-- Bytecode chunk `c` as a position in `Layout.constraintChunks`, which lists the bytecode chunks
first. -/
def bytecodeChunk (widths : Layout.ChunkWidths) (c : Fin widths.bytecode.length) :
    Fin (Layout.constraintChunks widths).length :=
  ⟨c.val, by rw [Batches.length_constraintChunks]; omega⟩

/-- RAM chunk `c` as a position in `Layout.constraintChunks`, which lists the RAM chunks after the
bytecode chunks. -/
def ramChunk (widths : Layout.ChunkWidths) (c : Fin widths.ram.length) :
    Fin (Layout.constraintChunks widths).length :=
  ⟨widths.bytecode.length + c.val, by rw [Batches.length_constraintChunks]; omega⟩

/-- **The digit point `u_c` of chunk `c`**: the coordinates of `a_bc`, `a_ram` or `x_s` that index
the chunk's digits, as the verifier slices them (`CycleRecord.digitPoints`).
Missing coordinates read as zero; on a layout of the verifier there are none.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror` -/
def digitPoint {L : StageLayout} (record : CycleRecord L)
    (c : Fin (Layout.constraintChunks L.widths).length) :
    Fin (digitWidth L.widths c) → F128 :=
  fun h => (record.digitPoints.getD c.val []).getD h.val 0

/-- **The weight of column `y` in the bits-reduction member**, with the coefficients `δ` and the
cycle factors `e₃`, `e₅` (the verifier's `Verifier.Stages.Reduce.columnWeight` at the slot point
`x_s`), zero on the columns that no column claim reads. On the row of cycle `j`
(`columnWeight_row`), with `p = x_{s,6:9}` and `q = x_{s,9:12}`:
`∑_y w_y Trace(j, y) = δ₀ e₃ VariantBits(x_{s,0:10}, j) + δ₁ e₃ (Pos₀(p, j) + eq(p, 0)) +
δ₂ e₃ (Pos₁(q, j) + eq(q, 0)) + δ₃ e₃ ShouldBranch(j) + δ₄ e₅ Inc(x_{s,0:6}, j)`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs::BitsReduction` -/
def bitsColumnWeight {L : StageLayout} (record : CycleRecord L) (δ : Fin 5 → F128)
    (e₃ e₅ : F128) (y : ℕ) : F128 :=
  Verifier.Stages.Reduce.columnWeight record.x.toArray
    (Exec.Widths.ofChunkWidths L.widths).variantEnd (Vector.ofFn δ) e₃ e₅ y

/-! ## The records -/

variable {L : StageLayout} {O : OracleBundle}

/-- **A column claim added to the bits reduction**: IncLink, the bridge claim or a straddle claim.
It claims `∑_j eq(r₃, j) ∑_y w_y Trace(j, y) = value` over the `width` trace columns.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs::BitsReduction` -/
structure AddedColumnClaim (width : ℕ) where
  /-- The weight `w_y` of each trace column. -/
  columnWeight : Fin width → F128
  /-- The claimed value. -/
  value : F128

/-- **A tensor claim** over the committed table: the cell weights `ω(j, z)` at every cycle `j`
and committed column `z`, and the claimed value `∑_j ∑_z ω(j, z) Cells(j, z)`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorClaim` -/
structure TensorClaim {logT : ℕ} (view : SizedTable logT O) where
  /-- The cell weight `ω(j, z)`. -/
  weight : Fin (2 ^ logT) → Fin (256 * 2 ^ view.logCommittedSheets) → F128
  /-- The claimed value. -/
  value : F128

/-- **The shape of the batch**: the mirror set, the number of added column claims and, when a
family record is live, the number of tensor claims (`none` when none is live). -/
structure CycleBatchShape (L : StageLayout) where
  /-- The mirror set. -/
  mirror : MirrorSet L.widths
  /-- The number of added column claims. -/
  addedCount : ℕ
  /-- The number of tensor claims, when a family record is live. -/
  familyCount : Option ℕ

/-- The number of tensor claims, zero without a family. -/
def familySize (shape : CycleBatchShape L) : ℕ := shape.familyCount.getD 0

/-- The family member is present and defers: a family record is live and the table grows.
`FamilyMember::defers_columns` at
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:176-178` -/
def familyDeferred (view : TableView L O) (shape : CycleBatchShape L) : Bool :=
  shape.familyCount.isSome && view.grows

/-- **The input record of `reduce.cycles`**: the RV64I record, the added column claims (IncLink,
bridge, straddle, in that order) and the tensor claims of the family member.
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream` -/
structure CycleInput (view : TableView L O) (shape : CycleBatchShape L) where
  /-- The RV64I record: the claims, the points and the folds. -/
  base : CycleRecord L
  /-- The added column claims. -/
  added : Fin shape.addedCount → AddedColumnClaim view.traceColumns
  /-- The tensor claims of the family member. -/
  family : Fin (familySize shape) → TensorClaim view

/-- **The family endpoint** that `open.columns` closes when the family defers: the tensor claims,
their coefficients `γ_F`, the family's weight `β_F` and the residual.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::Deferred` -/
structure CycleFamilyEndpoint (view : TableView L O) (count : ℕ) where
  /-- The tensor claims. -/
  claims : Fin count → TensorClaim view
  /-- Their coefficients `γ_F`. -/
  gammas : Fin count → F128
  /-- The family's weight `β_F`. -/
  weight : F128
  /-- The residual. -/
  residual : F128

/-- **The output record of `reduce.cycles`**: the cycle point `r₆`, the trace column values `C`
and the family endpoint when the family defers.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Reduced` -/
structure CycleOutput (view : TableView L O) (shape : CycleBatchShape L) where
  /-- The cycle point `r₆`. -/
  point : Fin L.logT → F128
  /-- The trace column values that the prover claims at `r₆`. -/
  columns : Fin view.traceColumns → F128
  /-- The family endpoint, present exactly when the family defers. -/
  endpoint : Option (CycleFamilyEndpoint view (familySize shape))

/-! ## Values -/

/-- A table over `2^n` indices and `2^logT` cycles read at `(u, r)`:
`T(u, r) = ∑_v ∑_j eq(u, v) eq(r, j) T(v, j)`. -/
def tableAt {n logT : ℕ} (u : Fin n → F128) (r : Fin logT → F128)
    (table : Fin (2 ^ n) → Fin (2 ^ logT) → F128) : F128 :=
  ∑ v, ∑ j, Protocol.eq u (Protocol.bits v) * Protocol.eq r (Protocol.bits j) * table v j

/-- **The family's term** at `r₆` from the trace column values `C`:
`∑_i γ_i ∑_y ω̂_i(r₆, y) C_y` over the trace columns, `ω̂_i(r₆, y) = ∑_j eq(r₆, j) ω_i(j, y)`.
`FamilyMember::trace_terminal_in` at
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:251-274` -/
def familyTerm {logT : ℕ} (view : SizedTable logT O) {count : ℕ}
    (claims : Fin count → TensorClaim view) (γ : Fin count → F128) (r : Fin logT → F128)
    (C : Fin view.traceColumns → F128) : F128 :=
  ∑ i, γ i * ∑ y : Fin view.traceColumns,
    EvalContext.mleAt r (fun j => (claims i).weight j (view.traceColumn y)) * C y

/-- **The family's value at `r₆`** over all committed columns, growth sheets included:
`∑_i γ_i ∑_z ω̂_i(r₆, z) Cells(r₆, z)`; `open.columns` proves the endpoint's residual equal to
`β_F` times it.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::Deferred` -/
def familyGrowthValue {logT : ℕ} (view : SizedTable logT O) {count : ℕ}
    (claims : Fin count → TensorClaim view) (γ : Fin count → F128) (r : Fin logT → F128)
    (data : O.Data) : F128 :=
  ∑ i, γ i * ∑ z : Fin (256 * 2 ^ view.logCommittedSheets),
    EvalContext.mleAt r (fun j => (claims i).weight j z) * committedValuesAt view r data z

end BinaryJoltQed.Piop.Stages
