import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Opening

/-!
# The early reads as Rust computes their block weights

`Opening.lean` takes each early read as given blocks of weights. This file builds those reads
the way Rust does, from a read's weights on the pointer layout.

## What Rust does

`link_reads` gives each cycle, mirrored or padding output one aux read: a weight on each layout
column of the cycle pointer and a public constant
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads`).
`link_claims` translates that read to each committed block of the cycle segment
(`stages/link/keccak_port/link/claims.rs::KeccakPortShape::link_claims`, `:52`). Local column
`l` of a block is committed indicator `start + l`. If that indicator lies in a committed chunk,
its weight is the read's weight on the matching layout column; otherwise it is zero
(`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with`).
Rust keeps a block when one of its local weights is not zero
(`stages/link/keccak_port/link/claims.rs::KeccakPortShape::link_claims`, `:53`).

A flag is read with weight one on its column of the two-column flag segment
(`stages/link/keccak_port/link/claims.rs::KeccakPortShape::link_claims`, `:38`).

`tensor_claims_with` then lifts a block's local weights to the committed cells and adds a public
correction to the claimed value
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`).
Both are linear in the local weights. This file takes the lift as a pair of linear maps per block.

## How to read the model

* The read's layout weights are a function `aux : ℕ → F128`, zero off the layout.
  Rust stores a single-digit read only on its digit's chunk
  (`crates/binary-jolt-verifier/src/stages/link/pointer.rs::digit_weights`). Its dense form
  is zero on the other chunks (`pointer.rs::weight_storage`). So both paths give the
  weights of this file. This agreement is a Rust-side remark; the model does not prove it.
* A committed indicator is matched to the first chunk that holds it, as `layout_column` does.
  Rust copies every chunk's overlap with the block (`copiedColumnWeights`). The two agree when
  the chunks are disjoint (`copiedColumnWeights_eq`).
* The lifts depend on the record endpoint; the layout weights do not. A record column takes, at
  a record vertex, the read at that vertex. The lifts are equality combinations of their vertex
  values, so the column's extension at any endpoint is the read there.

## Main definitions

* `PointerChunkPlace`, `layoutColumn?`: where a committed indicator sits on the layout.
* `blockColumnWeights`: Rust's local weights of a read on one block.
* `ChunksDisjoint`, `copiedColumnWeights`: Rust's copy path, for disjoint chunks.
* `PointerBlockPlace`, `PointerBlockPlace.read`: a block, its lift, and the read on it.
* `EarlyAuxRead`, `EarlyLinkOutput`: an aux read, and one early output with its read.
* `earlyFlagRead`, `earlyPointerRead`, `earlyReadOf`: the model's reads built from Rust's weights.
* `IsEqCombination`, `RecordBlockPlace`: the lifts at every endpoint, as equality combinations.
* `KeccakEarlyLink`, `KeccakEarlyLink.reads`, `KeccakEarlyLink.column`: a partition's link and
  reads, and its record columns as the reads at the record vertices.
* `keccakEarlyPartition`: the early partition with Rust's product lists and these columns.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **One chunk of a committed pointer**: its committed indicators and its layout columns.

The chunk holds committed indicators `committedStart` to `committedStart + width - 1`. Its layout
columns start at `layoutStart`, in the same order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegments` -/
structure PointerChunkPlace where
  /-- The first committed indicator of the chunk. -/
  committedStart : ℕ
  /-- The number of indicators of the chunk. -/
  width : ℕ
  /-- The first layout column of the chunk. -/
  layoutStart : ℕ

/-- **The layout column of a committed indicator**, if a chunk holds it.

The first chunk that holds `column` decides. The column keeps its offset in the chunk.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::layout_column` -/
def layoutColumn? (chunks : List PointerChunkPlace) (column : ℕ) : Option ℕ :=
  (chunks.find? fun chunk =>
      decide (chunk.committedStart ≤ column ∧ column < chunk.committedStart + chunk.width)).map
    fun chunk => chunk.layoutStart + (column - chunk.committedStart)

/-- **Rust's local weights of a read on one block.**

The block holds committed indicators `start` to `start + width - 1`. Local column `l` reads the
layout weight of indicator `start + l`, or zero if no chunk holds it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with` -/
def blockColumnWeights (chunks : List PointerChunkPlace) (start width : ℕ) (aux : ℕ → F128) :
    Fin width → F128 :=
  fun column => ((layoutColumn? chunks (start + column.val)).map aux).getD 0

/-- **A chunk holds a committed indicator** when the indicator lies in its committed range. -/
def PointerChunkPlace.Holds (chunk : PointerChunkPlace) (column : ℕ) : Prop :=
  chunk.committedStart ≤ column ∧ column < chunk.committedStart + chunk.width

/-- **The chunks are disjoint**: no committed indicator lies in two chunks.

Rust's copy path relies on this (`block_weights`: "The chunks are disjoint").

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights` -/
def ChunksDisjoint (chunks : List PointerChunkPlace) : Prop :=
  chunks.Pairwise fun first second => ∀ column, first.Holds column → ¬ second.Holds column

open Classical in
/-- **Rust's copy of one chunk's overlap with a block.** Local column `l` takes the layout
weight of indicator `start + l` if the chunk holds it, and keeps `weights l` otherwise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with` -/
def copyChunk (start width : ℕ) (aux : ℕ → F128) (weights : Fin width → F128)
    (chunk : PointerChunkPlace) : Fin width → F128 :=
  fun column => if chunk.Holds (start + column.val)
    then aux (chunk.layoutStart + (start + column.val - chunk.committedStart)) else weights column

/-- **Rust's local weights on the copy path**: zero weights, then each chunk's overlap copied in
chunk order. `copiedColumnWeights_eq` proves that this equals `blockColumnWeights` for disjoint
chunks.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with` -/
def copiedColumnWeights (chunks : List PointerChunkPlace) (start width : ℕ) (aux : ℕ → F128) :
    Fin width → F128 :=
  chunks.foldl (copyChunk start width aux) 0

/-- **One committed block of the cycle segment**, and how its local weights reach the cells.

`lift` places local weights on the committed cells: the record equality at the endpoint, on the
block's rectangles, times the weight of each column. `correction` is what the lift adds to the
claimed value, for public zero records that store indicators. Both are linear.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegment`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
`:111` (lift), `:117` (correction) -/
structure PointerBlockPlace (cycles columns : ℕ) where
  /-- The first committed indicator of the block. -/
  start : ℕ
  /-- The number of local columns of the block. -/
  width : ℕ
  /-- The lift of local weights to cell weights. -/
  lift : (Fin width → F128) →ₗ[F128] (Fin cycles → Fin columns → F128)
  /-- The correction the lift adds to the claimed value. -/
  correction : (Fin width → F128) →ₗ[F128] F128

/-- **A read on one block**, with Rust's local weights and their lift. -/
def PointerBlockPlace.read {cycles columns : ℕ} (block : PointerBlockPlace cycles columns)
    (chunks : List PointerChunkPlace) (aux : ℕ → F128) : EarlyBlockRead cycles columns where
  width := block.width
  columnWeights := blockColumnWeights chunks block.start block.width aux
  cellWeights := block.lift (blockColumnWeights chunks block.start block.width aux)
  offset := block.correction (blockColumnWeights chunks block.start block.width aux)
  lift_zero := fun zero => by simp only [zero, map_zero, and_self]

/-- **An aux read**: a weight on each layout column of the cycle pointer, and a public constant.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead` -/
structure EarlyAuxRead where
  /-- The weight on each layout column, zero off the layout. -/
  weights : ℕ → F128
  /-- The public constant. -/
  constant : F128

/-- **One early output and its read.** A flag names its column of the flag segment. A cycle,
mirrored or padding output carries its aux read.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads` -/
inductive EarlyLinkOutput where
  /-- A flag, with its column of the flag segment. -/
  | flag (column : Fin 2)
  /-- A cycle, mirrored or padding output, with its aux read. -/
  | pointer (read : EarlyAuxRead)

/-- **A flag's read**: weight one on its column of the flag segment, lifted to the cells.

`lift` places the flag segment's two column weights on the committed cells.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
def earlyFlagRead {cycles columns : ℕ}
    (lift : (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128)) (column : Fin 2) :
    EarlyOutputRead cycles columns :=
  .flag (lift (Pi.single column 1))

/-- **A pointer output's read**: the read on each block of the cycle segment, in block order,
and the aux read's constant.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
def earlyPointerRead {cycles columns : ℕ} (chunks : List PointerChunkPlace)
    (blocks : List (PointerBlockPlace cycles columns)) (aux : EarlyAuxRead) :
    EarlyOutputRead cycles columns :=
  .pointer (blocks.map fun block => block.read chunks aux.weights) aux.constant

/-- **The model's read of one early output**, built from Rust's weights.

`flagLift` lifts the flag segment. `chunks` and `blocks` place the cycle segment.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
def earlyReadOf {cycles columns : ℕ}
    (flagLift : (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128))
    (chunks : List PointerChunkPlace) (blocks : List (PointerBlockPlace cycles columns)) :
    EarlyLinkOutput → EarlyOutputRead cycles columns
  | .flag column => earlyFlagRead flagLift column
  | .pointer aux => earlyPointerRead chunks blocks aux

/-! ### The reads at every record endpoint -/

/-- **A value that is the equality combination of its vertex values.**

At every record point $r$, `f r` is $\sum_x \mathrm{eq}(r, x) \cdot f(x)$ over the record
vertices $x$. So `f` is the multilinear extension of its values on the cube.

Why Rust's lifts have this form. `tensor_claims_with` weighs each committed record by the endpoint's
equality weight at that record. The correction is the endpoint's equality mass on the public zero
records, times the read's weight on their stored indicators.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
`:111` (record weights), `:117` (correction) -/
def IsEqCombination {n : ℕ} {M : Type} [AddCommGroup M] [Module F128 M]
    (f : (Fin n → F128) → M) : Prop :=
  ∀ point, f point = ∑ x : Vertex n, equalityWeight point (vertexPoint x) • f (vertexPoint x)

/-- **A committed block of the cycle segment, at every record endpoint.**

`lift r` and `correction r` are the block's lift and correction at the endpoint `r`, as in
`PointerBlockPlace`.

Why the two laws are there. Rust builds both from the endpoint's equality weights on the
records. So each is the equality combination of its values at the record vertices.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegment`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
`:111` (lift), `:117` (correction) -/
structure RecordBlockPlace (recordBits cycles columns : ℕ) where
  /-- The first committed indicator of the block. -/
  start : ℕ
  /-- The number of local columns of the block. -/
  width : ℕ
  /-- The lift of local weights to cell weights, at each endpoint. -/
  lift : (Fin recordBits → F128) → (Fin width → F128) →ₗ[F128] (Fin cycles → Fin columns → F128)
  /-- The correction the lift adds to the claimed value, at each endpoint. -/
  correction : (Fin recordBits → F128) → (Fin width → F128) →ₗ[F128] F128
  /-- The lift is the equality combination of its vertex lifts. -/
  lift_combination : IsEqCombination lift
  /-- The correction is the equality combination of its vertex corrections. -/
  correction_combination : IsEqCombination correction

/-- **The block at one endpoint**: its lift and correction there. -/
def RecordBlockPlace.atPoint {recordBits cycles columns : ℕ}
    (block : RecordBlockPlace recordBits cycles columns) (point : Fin recordBits → F128) :
    PointerBlockPlace cycles columns :=
  ⟨block.start, block.width, block.lift point, block.correction point⟩

variable {O : OracleBundle}

/-- **The router's flag link and the early inputs of a Keccak partition**, over `wire` outputs.

The committed table has `cycles` rows and `columns` committed columns. The fields are those of
`EarlyPartition` that the shape and draws do not fix, and the reads of the outputs.

How to read the read fields. `cells data` is the committed table of `data`. `outputs o` is
output `o` with its aux read at the cycle point, as `link_reads` gives it. `flagLift r` lifts
the flag segment at the endpoint `r`. `chunks` and `blocks` place the cycle segment.

Why `flagLift_combination` is there. Rust lifts the flag weights with the endpoint's equality
weights too, as for each block.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::early_members`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
structure KeccakEarlyLink (O : OracleBundle) (wire cycles columns : ℕ) where
  /-- The number of record bits of the partition. -/
  recordBits : ℕ
  /-- The record point $r_{\rm link}$ of the router's flag link. -/
  linkPoint : Fin recordBits → F128
  /-- The flag link's lane value. -/
  lane : F128
  /-- The committed table of the data. -/
  cells : O.Data → Fin cycles → Fin columns → F128
  /-- Each early output, with its aux read if it is a pointer output. -/
  outputs : Fin wire → EarlyLinkOutput
  /-- The mirror certificate's public constant $c = \sum_u \beta_u c_u$ at the cycle point. -/
  mirrorConstant : F128
  /-- The lift of the flag segment's two column weights, at each endpoint. -/
  flagLift : (Fin recordBits → F128) → (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128)
  /-- The flag lift is the equality combination of its vertex lifts. -/
  flagLift_combination : IsEqCombination flagLift
  /-- The chunks of the cycle pointer. -/
  chunks : List PointerChunkPlace
  /-- The committed blocks of the cycle segment, in block order. -/
  blocks : List (RecordBlockPlace recordBits cycles columns)
  /-- The two weight values that `LinkWeights` combines with $\rho_0, \rho_1$. -/
  weightInputs : Fin 2 → F128
  /-- The count that `LinkCount` claims. -/
  count : F128
  /-- The router's link value $z_{\rm link}$. -/
  linkValue : F128
  /-- The bound address that the prover sends after the draws. -/
  address : F128

namespace KeccakEarlyLink

variable {wire cycles columns : ℕ} (link : KeccakEarlyLink O wire cycles columns)

/-- **The verifier's reads of the early outputs at the endpoint `point`**, built from Rust's
weights.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
def reads (point : Fin link.recordBits → F128) : Fin wire → EarlyOutputRead cycles columns :=
  fun o => earlyReadOf (link.flagLift point) link.chunks
    (link.blocks.map fun block => block.atPoint point) (link.outputs o)

/-- **The record column of output `o`**: at the record vertex `x`, the read of `o` there.

This is the honest column: its multilinear extension at any endpoint is the read there
(`keccakEarlyPartition_columnsAreReads`). -/
def column (data : O.Data) (o : Fin wire) (x : Vertex link.recordBits) : F128 :=
  (link.reads (vertexPoint x) o).value (link.cells data)

end KeccakEarlyLink

/-- **A Keccak partition's early members with Rust's product lists.**

The flags sit at wire positions 0 and 1. Each cycle path reads its chunks' wire positions.
`OneHot` takes the mirror certificate's products. The record columns are the reads of the
committed cells (`KeccakEarlyLink.column`). The other fields come from the link.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
`:153` (`LinkWeights`), `:164` (`LinkCount`), `:172` (`LinkTable`), `:178` (`OneHot`),
`:204` (`GroupFlags`) -/
def keccakEarlyPartition {cycles columns : ℕ} (shape : KeccakEarlyShape)
    (draws : KeccakEarlyDraws shape) (link : KeccakEarlyLink O shape.wire cycles columns) :
    EarlyPartition O where
  recordBits := link.recordBits
  wire := shape.wire
  flag := shape.flagPosition
  paths := shape.paths.map (List.map shape.cyclePosition)
  oneHotTerms := shape.oneHotTerms draws.mirror link.mirrorConstant
  linkPoint := link.linkPoint
  rho := draws.rho
  prefixCoefficient := draws.prefixCoefficient
  lane := link.lane
  column := link.column
  weightInputs := link.weightInputs
  count := link.count
  linkValue := link.linkValue
  address := link.address

end BinaryJoltQed.Piop.Reduce.Ports.Ported
