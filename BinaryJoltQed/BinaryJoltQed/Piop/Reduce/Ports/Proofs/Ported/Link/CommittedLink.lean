import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.RoutedClaims
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.AffineChunks
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.WordProofs

/-!
# The Keccak early link over the committed table

`KeccakEarlyLink` leaves its committed table, its outputs, its flag lift and its chunks free.
This file builds the link Rust builds over a committed table view. The table, the chunks, the
outputs and the flag lift are fixed here. The values the prover sends or the verifier draws, the
aux reads of the cycle certificate and the lifts of the cycle blocks are fields of
`KeccakLinkInputs`.

## What Rust does

* The outputs are two flags, the cycle reads, the mirrored reads and the padding pieces, in that
  order (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_output_iter`).
* Each pointer output carries the aux read that `link_reads` returns
  (`keccak_port/link.rs::KeccakPortShape::link_reads`).
* The cycle chunks are those of the cycle pointer
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_segments`).
* A flag is read with weight one on its column of the flag segment
  (`stages/link/keccak_port/link/claims.rs::KeccakPortShape::link_claims`, `:38`).
  `tensor_claims_with` lifts it with the endpoint's equality weight on each record's flag cell
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`).

## Where the inputs are built

* The aux reads (`KeccakLinkInputs.reads`). Rust computes them from the one-slot cycle factor and
  the mirror certificate at the cycle point. `CycleReads.lean` computes them
  (`keccakCycleReads`).
* The block lifts (`KeccakLinkInputs.blocks`). Rust builds them from the record pieces of the
  port geometry, with a correction for public zero records that is empty for a Keccak
  partition. The module
  `Composition.Full.KeccakLink.BlockLifts` builds them from a Keccak corner's committed cells.
* The flag cells (`KeccakLinkInputs.flagCell`). The module
  `Composition.Full.KeccakLink.CommittedFlags` builds them from the committed cells of a Keccak
  corner.

## Main definitions

* `cellIndicator`, `cellValue`: one committed cell as a weight grid, and its value.
* `vertexFlagLift`, `recordFlagLift`: the flag lift at a record vertex, and at any endpoint.
* `KeccakCycleReads`, `KeccakCycleReads.output`: the aux reads, and the outputs in Rust's order.
* `KeccakLinkValues`: the values the prover sends or the verifier draws.
* `KeccakLinkInputs`, `KeccakLinkInputs.link`: the link over a committed table view.

## Main statements

* `recordFlagLift_combination`: the flag lift is an equality combination.
* `KeccakLinkInputs.link_cells`, `KeccakLinkInputs.link_chunks`: the table and the chunks.
* `KeccakLinkInputs.chunksDisjoint`: the link's chunks are disjoint.
* `KeccakLinkInputs.sentOutputsAreColumns`: the sent early outputs are the record columns.
* `KeccakLinkInputs.flagColumn_eq`: the flag column at a vertex is the value of its flag cell.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

/-! ### The flag lift -/

/-- **One committed cell as a weight grid**: weight one on the cell, zero elsewhere. A missing
cell gives the zero grid. -/
def cellIndicator {cycles columns : ℕ} :
    Option (Fin cycles × Fin columns) → Fin cycles → Fin columns → F128
  | none => 0
  | some (cycle, column) => fun j z => if j = cycle ∧ z = column then 1 else 0

/-- **The value of one committed cell**, zero for a missing cell. -/
def cellValue {cycles columns : ℕ} (cells : Fin cycles → Fin columns → F128) :
    Option (Fin cycles × Fin columns) → F128
  | none => 0
  | some (cycle, column) => cells cycle column

/-- **The flag lift at the record of rank `rank`**: flag weight `w f` on the cell of flag `f`.

How to read it. `flagCell rank f` is the committed cell of flag `f` of that record, or `none`
when the record has no cells.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::KeccakPortShape::cell` -/
def vertexFlagLift {cycles columns : ℕ} (flagCell : ℕ → Fin 2 → Option (Fin cycles × Fin columns))
    (rank : ℕ) : (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128) :=
  ∑ f : Fin 2, (LinearMap.proj f).smulRight (cellIndicator (flagCell rank f))

/-- **The flag lift at the endpoint `point`**: each record's flag lift, weighed by the equality
weight of the endpoint at the record's vertex.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def recordFlagLift {recordBits cycles columns : ℕ}
    (flagCell : ℕ → Fin 2 → Option (Fin cycles × Fin columns)) (point : Fin recordBits → F128) :
    (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128) :=
  ∑ x : Vertex recordBits, equalityWeight point (vertexPoint x) • vertexFlagLift flagCell
    (vertexIndex x)

/-- **The equality weight between two vertices** is one on the same vertex and zero otherwise. -/
theorem equalityWeight_vertexPoint {n : ℕ} (s x : Vertex n) :
    equalityWeight (vertexPoint s) (vertexPoint x) = if x = s then 1 else 0 := by
  simp only [equalityWeight, ← vertex_bits, Protocol.eq_bits, EmbeddingLike.apply_eq_iff_eq,
    eq_comm]

/-- **At a vertex, the flag lift is that record's flag lift.** -/
theorem recordFlagLift_vertexPoint {recordBits cycles columns : ℕ}
    (flagCell : ℕ → Fin 2 → Option (Fin cycles × Fin columns)) (s : Vertex recordBits) :
    recordFlagLift flagCell (vertexPoint s) = vertexFlagLift flagCell (vertexIndex s) := by
  simp only [recordFlagLift, equalityWeight_vertexPoint, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The flag lift is the equality combination of its vertex lifts**: the law
`flagLift_combination` of `KeccakEarlyLink`. -/
theorem recordFlagLift_combination {recordBits cycles columns : ℕ}
    (flagCell : ℕ → Fin 2 → Option (Fin cycles × Fin columns)) :
    IsEqCombination (recordFlagLift (recordBits := recordBits) flagCell) := by
  intro point
  simp only [recordFlagLift_vertexPoint]
  rfl

/-! ### The outputs in Rust's order -/

/-- **The aux reads of a partition's pointer outputs** at the cycle point, as `link_reads`
returns them: one per cycle read, mirrored read and padding piece. With them comes the public
constant of the mirror certificate that `link_reads` builds at the same point.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables` -/
structure KeccakCycleReads (shape : KeccakEarlyShape) where
  /-- The read of each cycle chunk. -/
  cycle : Fin shape.cycleChunks → EarlyAuxRead
  /-- The mirrored read of each certified chunk, in the order of `certified`. -/
  mirror : Fin shape.certified.length → EarlyAuxRead
  /-- The padding piece of each cycle block. -/
  padding : Fin shape.blocks → EarlyAuxRead
  /-- The mirror certificate's public constant $c = \sum_u \beta_u c_u$ at the cycle point. -/
  mirrorConstant : F128

/-- **The early outputs in Rust's order**: the two flags, then the cycle reads, the mirrored
reads and the padding pieces, each with its aux read.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_output_iter` -/
def KeccakCycleReads.output {shape : KeccakEarlyShape} (reads : KeccakCycleReads shape)
    (o : Fin shape.wire) : EarlyLinkOutput :=
  if flag : o.val < 2 then .flag ⟨o.val, flag⟩
  else if cycle : o.val < 2 + shape.cycleChunks then
    .pointer (reads.cycle ⟨o.val - 2, by omega⟩)
  else if mirror : o.val < 2 + shape.cycleChunks + shape.certified.length then
    .pointer (reads.mirror ⟨o.val - 2 - shape.cycleChunks, by omega⟩)
  else
    .pointer (reads.padding ⟨o.val - 2 - shape.cycleChunks - shape.certified.length, by
      have := o.isLt; unfold KeccakEarlyShape.wire at this; omega⟩)

/-- The output at the position of flag `f` is that flag. -/
theorem KeccakCycleReads.output_flagPosition {shape : KeccakEarlyShape}
    (reads : KeccakCycleReads shape) (f : Fin 2) :
    reads.output (shape.flagPosition f) = .flag f := by
  have := f.isLt
  simp [KeccakCycleReads.output, KeccakEarlyShape.flagPosition, this]

/-! ### The link -/

/-- **The values of the link that the prover sends or the verifier draws.**

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::early_members` -/
structure KeccakLinkValues (recordBits : ℕ) where
  /-- The record point $r_{\rm link}$ of the router's flag link. -/
  linkPoint : Fin recordBits → F128
  /-- The flag link's lane value. -/
  lane : F128
  /-- The two weight values that `LinkWeights` combines with $\rho_0, \rho_1$. -/
  weightInputs : Fin 2 → F128
  /-- The count that `LinkCount` claims. -/
  count : F128
  /-- The router's link value $z_{\rm link}$. -/
  linkValue : F128
  /-- The bound address that the prover sends after the draws. -/
  address : F128

variable {logT : ℕ} {O : OracleBundle}

/-- **What the Keccak early link takes besides the committed table view.**

How to read the fields. `recordBits` is the partition's record bits. `flagCell rank f` is the
committed cell of flag `f` of the record of rank `rank`. `reads` are the aux reads of the
pointer outputs. `blocks` are the committed blocks of the cycle segment with their lifts.
`values` are the sent and drawn values.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::finish_link` -/
structure KeccakLinkInputs (view : Cycles.SizedTable logT O) (shape : KeccakEarlyShape) where
  /-- The number of record bits of the partition. -/
  recordBits : ℕ
  /-- The committed cell of each record's flags, `none` for a record without cells. -/
  flagCell : ℕ → Fin 2 → Option (Fin (2 ^ logT) × Fin (256 * 2 ^ view.logCommittedSheets))
  /-- The aux reads of the pointer outputs. -/
  reads : KeccakCycleReads shape
  /-- The committed blocks of the cycle segment, in block order. -/
  blocks : List (RecordBlockPlace recordBits (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))
  /-- The values the prover sends or the verifier draws. -/
  values : KeccakLinkValues recordBits

namespace KeccakLinkInputs

variable {view : Cycles.SizedTable logT O} {shape : KeccakEarlyShape}
  (inputs : KeccakLinkInputs view shape)

/-- **The Keccak early link over the committed table view.** The cells are the view's. The
chunks are the cycle pointer's. The outputs follow Rust's order. The flag lift reads the flag
cells.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_output_iter`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_segments`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
def link : KeccakEarlyLink O shape.wire (2 ^ logT) (256 * 2 ^ view.logCommittedSheets) where
  recordBits := inputs.recordBits
  linkPoint := inputs.values.linkPoint
  lane := inputs.values.lane
  cells := view.cells
  outputs := inputs.reads.output
  mirrorConstant := inputs.reads.mirrorConstant
  flagLift := recordFlagLift inputs.flagCell
  flagLift_combination := recordFlagLift_combination inputs.flagCell
  chunks := keccakCycleChunkPlaces logT
  blocks := inputs.blocks
  weightInputs := inputs.values.weightInputs
  count := inputs.values.count
  linkValue := inputs.values.linkValue
  address := inputs.values.address

/-- **The link reads the view's committed table.** -/
theorem link_cells (data : O.Data) : inputs.link.cells data = view.cells data :=
  rfl

/-- **The link's chunks are the cycle pointer's.** -/
theorem link_chunks : inputs.link.chunks = keccakCycleChunkPlaces logT :=
  rfl

/-- **The link's chunks are disjoint.** This is `KeccakEarlyLink.chunksDisjoint` with its
placement premise met by definition. -/
theorem chunksDisjoint : ChunksDisjoint inputs.link.chunks :=
  inputs.link.chunksDisjoint logT inputs.link_chunks

/-- **The sent early outputs of the partition are its record columns.**

This is `keccakEarlyPartition_sentOutputsAreColumns` for the link over the view. Its table
premise holds by definition.

Why each premise is there. `member`: the partition is one of the routed partitions, with this
endpoint and these outputs. `passed`: the checks Rust makes at once pass. `holds`: the cycle
reduction's family claims are true of `data`. `inFamily`: each routed claim is a family claim.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::finish_link` -/
theorem sentOutputsAreColumns {n : ℕ} {family : Fin n → Cycles.TensorClaim view}
    (draws : KeccakEarlyDraws shape) (data : O.Data)
    (point : Fin inputs.recordBits → F128) (sent : List F128) (routed : KeccakRoutedClaims view)
    (member : (⟨shape.wire, inputs.link, point, sent⟩ : KeccakEarlyEndpoint view) ∈
      routed.partitions)
    (passed : ConstantChecksPass (inputs.link.reads point) sent)
    (holds : FamilyClaimsHold view family data)
    (inFamily : RoutedClaimsInFamily view family routed) :
    (keccakEarlyPartition shape draws inputs.link).SentOutputsAreColumns data point sent :=
  keccakEarlyPartition_sentOutputsAreColumns shape draws inputs.link data point sent routed member
    passed holds inFamily (inputs.link_cells data)

/-- **A grid with one cell sums to that cell's value.** -/
theorem cellSum_cellIndicator {cycles columns : ℕ} (cells : Fin cycles → Fin columns → F128)
    (cell : Option (Fin cycles × Fin columns)) :
    cellSum (cellIndicator cell) cells = cellValue cells cell := by
  rcases cell with _ | ⟨cycle, column⟩
  · simp [cellSum, cellIndicator, cellValue]
  · simp only [cellSum, cellIndicator, cellValue, ite_mul, one_mul, zero_mul]
    simp [ite_and, Finset.sum_ite_eq']

/-- **The flag lift of weight one on flag `f`** is the grid of that flag's cell. -/
theorem vertexFlagLift_single {cycles columns : ℕ}
    (flagCell : ℕ → Fin 2 → Option (Fin cycles × Fin columns)) (rank : ℕ) (f : Fin 2) :
    vertexFlagLift flagCell rank (Pi.single f 1) = cellIndicator (flagCell rank f) := by
  rw [vertexFlagLift, LinearMap.sum_apply, Fin.sum_univ_two]
  fin_cases f <;> simp

/-- **The flag column at a record vertex is the value of its flag cell.**

How to read it. The record column of flag `f` at the vertex `x` is the committed cell of flag
`f` of the record of rank `vertexIndex x`. It is zero when that record has no cells. -/
theorem flagColumn_eq (draws : KeccakEarlyDraws shape) (data : O.Data) (f : Fin 2)
    (x : Vertex inputs.recordBits) :
    (keccakEarlyPartition shape draws inputs.link).column data (shape.flagPosition f) x =
      cellValue (view.cells data) (inputs.flagCell (vertexIndex x) f) := by
  change (inputs.link.reads (vertexPoint x) (shape.flagPosition f)).value (view.cells data) = _
  simp only [KeccakEarlyLink.reads, link, KeccakCycleReads.output_flagPosition, earlyReadOf,
    earlyFlagRead_value, recordFlagLift_vertexPoint, vertexFlagLift_single,
    cellSum_cellIndicator]

end KeccakLinkInputs

end BinaryJoltQed.Piop.Reduce.Ports.Ported
