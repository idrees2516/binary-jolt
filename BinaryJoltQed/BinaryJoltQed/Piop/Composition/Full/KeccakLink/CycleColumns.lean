import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CornerLink
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PaddingSum

/-!
# The cycle and mirrored columns of the Keccak early link at a record vertex

`KeccakLinkInputs.flagColumn_eq` evaluates the early partition's flag columns at a record vertex.
This file does the same for the pointer outputs: the cycle reads, the mirrored reads and the
padding pieces. Each such output reads every committed block of the cycle segment, with the block
weights of its aux read, and subtracts the read's constant.

## What Rust does

* The blocks of the cycle pointer are the aligned spans of its packed cells, widest first
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:141`,
  `PackedPointer::segments`). They tile the pointer's committed indicators.
* On block `b`, local column `l` takes the layout weight of indicator `start + l`
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs:282`, `block_weights_with`).
* `tensor_claims_with` places local weight `l` on the record's cell of indicator `start + l`,
  weighed by the endpoint's equality weight at the record, with no correction for a Keccak partition
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:18`, `tensor_claims_with`).
* An affine pointer's layout columns are its committed indicators, after the three flag columns
  (`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:111`, `affine_digits`).

So at a record vertex, a pointer output is the read's constant plus the sum, over the record's
committed indicators $j$, of the read's weight on layout column $3 + j$ times the cell of $j$
(characteristic two). A cycle or mirrored read has weights on one chunk only. On a chunk whose
committed indicators are one-hot for the digit $v$, it gives $\mathrm{eq}(r_u, v)$ or the
equality weight at the reflected digit.

## Main definitions

* `cornerChunkIndicators`: the committed indicators of one chunk of a corner record.

## Main statements

* `keccakCycleBlocks_sum`: a sum over the blocks' local columns is a sum over the pointer's
  committed indicators.
* `cornerLinkInputs_pointerColumn`: a pointer output's column at a record vertex.
* `cornerLinkInputs_cycleColumn`, `cornerLinkInputs_mirrorColumn`: a cycle or mirrored column is
  its read on the record's indicators of its chunk.
* `cornerLinkInputs_cycleColumn_oneHot`, `cornerLinkInputs_mirrorColumn_oneHot`: on one-hot
  indicators of the digit $v$, the columns are the equality weights of $v$ and of its
  reflection.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Ledger.Full (KeccakShape)
open Integer (cubeWeight)
open _root_.BinaryJoltQed.Full (pointerCommittedBits)

/-! ### The block tiling -/

/-- **Consecutive ranges tile their span.** Summing `f` over the cells of each range
`(start, e)`, of width `2 ^ e`, sums `f` over the cells of the span once each. -/
theorem sum_consecutiveRanges_cells (f : ℕ → F128) (start : ℕ) (es : List ℕ) :
    ((_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges start es).map fun range =>
        ∑ l : Fin (2 ^ range.2), f (range.1 + l.val)).sum =
      ∑ j ∈ Finset.range (es.map (2 ^ ·)).sum, f (start + j) := by
  induction es generalizing start with
  | nil => simp [_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges]
  | cons e es ih =>
    simp only [_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges, List.map_cons, List.sum_cons,
      ih, Finset.sum_range_add, ← Finset.sum_range fun l => f (start + l), add_assoc]

/-- **The cycle blocks tile the pointer's committed indicators.** A sum over every block's local
columns, of `f` at the indicator each column reads, is the sum of `f` over the indicators. -/
theorem keccakCycleBlocks_sum (logT : ℕ) (f : ℕ → F128) :
    ((keccakCycleBlocks logT).map fun block => ∑ l : Fin (2 ^ block.2), f (block.1 + l.val)).sum =
      ∑ j ∈ Finset.range (pointerCommittedBits (keccakCycleWidths logT)), f j := by
  rw [keccakCycleBlocks, _root_.BinaryJoltQed.Full.Epoch1.wideBlocks,
    _root_.BinaryJoltQed.Piop.Binary.capacityRanges_eq_consecutiveRanges,
    sum_consecutiveRanges_cells, _root_.BinaryJoltQed.Full.capacitySpans_sum]
  simp only [Nat.zero_add]

/-! ### The layout of an affine pointer -/

/-- **The layout column of an indicator, one chunk at a time.** The first chunk decides when it
holds the indicator. -/
theorem layoutColumn?_cons (chunk : PointerChunkPlace) (chunks : List PointerChunkPlace)
    (column : ℕ) :
    layoutColumn? (chunk :: chunks) column =
      if chunk.committedStart ≤ column ∧ column < chunk.committedStart + chunk.width then
        some (chunk.layoutStart + (column - chunk.committedStart))
      else layoutColumn? chunks column := by
  by_cases inside : chunk.committedStart ≤ column ∧ column < chunk.committedStart + chunk.width
  · simp [layoutColumn?, inside]
  · simp only [layoutColumn?, List.find?_cons, inside, decide_false, ite_false]

/-- **An affine pointer lays indicator `j` on column `3 + j`.** The chunks start at indicator
`committed`, and the indicator lies among theirs. -/
theorem layoutColumn?_affineChunkPlacesFrom (committed : ℕ) (widths : List ℕ) {j : ℕ}
    (low : committed ≤ j) (high : j < committed + pointerCommittedBits widths) :
    layoutColumn? (affineChunkPlacesFrom committed widths) j = some (pointerFlagColumns + j) := by
  induction widths generalizing committed with
  | nil => simp [pointerCommittedBits] at high; omega
  | cons width rest ih =>
    simp only [pointerCommittedBits, List.map_cons, List.sum_cons] at high
    rw [affineChunkPlacesFrom, layoutColumn?_cons]
    simp only [Protocol.Layout.indicators]
    by_cases inside : committed ≤ j ∧ j < committed + (2 ^ width - 1)
    · simp only [inside, and_self, ↓reduceIte, Option.some.injEq]
      omega
    · simp only [inside, ↓reduceIte]
      refine ih _ (by omega) ?_
      simp only [pointerCommittedBits]
      omega

/-- **The place of a chunk of an affine pointer.** Its indicators lie among the pointer's, and its
layout columns are its indicators after the flag columns. -/
theorem mem_affineChunkPlacesFrom {committed : ℕ} {widths : List ℕ} {chunk : PointerChunkPlace}
    (mem : chunk ∈ affineChunkPlacesFrom committed widths) :
    committed ≤ chunk.committedStart ∧
      chunk.committedStart + chunk.width ≤ committed + pointerCommittedBits widths ∧
      chunk.layoutStart = pointerFlagColumns + chunk.committedStart := by
  induction widths generalizing committed with
  | nil => simp [affineChunkPlacesFrom] at mem
  | cons width rest ih =>
    simp only [pointerCommittedBits, List.map_cons, List.sum_cons]
    rw [affineChunkPlacesFrom, List.mem_cons] at mem
    rcases mem with rfl | mem
    · dsimp only [Protocol.Layout.indicators]
      exact ⟨le_rfl, by omega, rfl⟩
    · have := ih mem
      simp only [pointerCommittedBits, Protocol.Layout.indicators] at this ⊢
      omega

/-- **A read with weights on one chunk only reads that chunk's indicators.**

How to read it. `weight` is a read's weight on each layout column, zero off the layout columns of
cycle chunk `u`. `cell j` is the value of committed indicator `j`. The sum over the pointer's
indicators of the weight on column `3 + j` times `cell j` is the sum over the chunk's local
columns. -/
theorem sum_cycleIndicators_of_chunk (logT : ℕ) (u : Fin (keccakCycleWidths logT).length)
    (weight cell : ℕ → F128)
    (outside : ∀ column, ¬ ((keccakCycleChunk logT u).layoutStart ≤ column ∧
      column < (keccakCycleChunk logT u).layoutStart + (keccakCycleChunk logT u).width) →
        weight column = 0) :
    ∑ j ∈ Finset.range (pointerCommittedBits (keccakCycleWidths logT)),
        weight (pointerFlagColumns + j) * cell j =
      ∑ k : Fin (keccakCycleChunk logT u).width,
        weight ((keccakCycleChunk logT u).layoutStart + k.val) *
          cell ((keccakCycleChunk logT u).committedStart + k.val) := by
  have mem : keccakCycleChunk logT u ∈ affineChunkPlacesFrom 0 (keccakCycleWidths logT) := by
    unfold keccakCycleChunk keccakCycleChunkPlaces affineChunkPlaces
    exact List.getElem_mem _
  obtain ⟨-, high, layout⟩ := mem_affineChunkPlacesFrom mem
  generalize keccakCycleChunk logT u = chunk at outside high layout ⊢
  rw [Nat.zero_add] at high
  rw [← Finset.sum_subset (s₁ := Finset.Ico chunk.committedStart
      (chunk.committedStart + chunk.width)), Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, Finset.sum_range]
  · simp only [layout, add_assoc]
  · intro j mem
    simp only [Finset.mem_Ico, Finset.mem_range] at mem ⊢
    omega
  · intro j _ notIn
    simp only [Finset.mem_Ico] at notIn
    rw [outside _ (by omega), zero_mul]

/-! ### The columns at a record vertex -/

/-- **The cell sum of a record's lift**: each local weight times the record's cell. -/
theorem cellSumMap_vertexCellLift {width cycles columns : ℕ}
    (cellOf : ℕ → Fin width → Option (Fin cycles × Fin columns)) (rank : ℕ)
    (weights : Fin width → F128) (cells : Fin cycles → Fin columns → F128) :
    cellSumMap cells (vertexCellLift cellOf rank weights) =
      ∑ l, weights l * cellValue cells (cellOf rank l) := by
  simp only [vertexCellLift, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ =>
    congrArg (_ * ·) (KeccakLinkInputs.cellSum_cellIndicator _ _)

/-- **A cycle block's read at a record vertex**: each local column's weight times the record's
cell of the indicator it reads. -/
theorem cycleBlockPlace_read_value (s : Shape) (keccak : KeccakShape)
    (c : Fin keccak.partitions.length) (recordBits logT logSheets : ℕ) (block : ℕ × ℕ)
    (x : Vertex recordBits) (chunks : List PointerChunkPlace) (weight : ℕ → F128)
    (cells : Fin (2 ^ logT) → Fin (256 * 2 ^ logSheets) → F128) :
    (((cycleBlockPlace s keccak c recordBits logT logSheets block).atPoint (vertexPoint x)).read
        chunks weight).value cells =
      ∑ l : Fin (2 ^ block.2), ((layoutColumn? chunks (block.1 + l.val)).map weight).getD 0 *
        cellValue cells (cornerCycleCell s keccak c logT logSheets (vertexIndex x)
          (block.1 + l.val)) := by
  change cellSumMap cells ((cycleBlockPlace s keccak c recordBits logT logSheets block).lift
    (vertexPoint x) (blockColumnWeights chunks block.1 (2 ^ block.2) weight)) - 0 = _
  rw [cycleBlockPlace_lift_vertexPoint, sub_zero]
  exact cellSumMap_vertexCellLift _ _ _ _

variable {logT : ℕ} (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s)) (point : Fin logT → F128)
  (draws : KeccakEarlyDraws (keccakCycleShape logT))
  (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c)))

/-- **A pointer output's column at a record vertex.**

How to read it. Output `o` carries the aux read `aux`. At the vertex `x`, its record column is
the sum over the pointer's committed indicators `j` of the read's weight on layout column
`3 + j` times the cell of indicator `j` of the record of rank `vertexIndex x`, less the read's
constant.

Why it holds. The blocks tile the indicators (`keccakCycleBlocks_sum`). Each block's lift puts
local weight `l` on the record's cell of indicator `start + l`, and an affine pointer lays
indicator `j` on column `3 + j`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs:50` (in `link_claims`),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:18` (`tensor_claims_with`) -/
theorem cornerLinkInputs_pointerColumn (data : (committedBundle s).Data)
    {o : Fin (keccakCycleShape logT).wire} {aux : EarlyAuxRead}
    (output : (keccakCycleReads point draws).output o = .pointer aux)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data o x =
      ∑ j ∈ Finset.range (pointerCommittedBits (keccakCycleWidths logT)),
        aux.weights (pointerFlagColumns + j) * cellValue (view.cells data)
          (cornerCycleCell s keccak c logT view.logCommittedSheets (vertexIndex x) j) -
        aux.constant := by
  change (earlyReadOf _ (keccakCycleChunkPlaces logT)
    ((cornerCycleBlocks s keccak c _ logT view.logCommittedSheets).map
      fun block => block.atPoint (vertexPoint x))
    ((keccakCycleReads point draws).output o)).value (view.cells data) = _
  rw [output, earlyReadOf, earlyPointerRead, EarlyOutputRead.value, cornerCycleBlocks]
  simp only [List.map_map, Function.comp_def, cycleBlockPlace_read_value]
  have tiled := keccakCycleBlocks_sum logT fun j =>
    ((layoutColumn? (keccakCycleChunkPlaces logT) j).map aux.weights).getD 0 *
      cellValue (view.cells data) (cornerCycleCell s keccak c logT view.logCommittedSheets
        (vertexIndex x) j)
  beta_reduce at tiled
  rw [tiled]
  refine congrArg (· - aux.constant) (Finset.sum_congr rfl fun j mem => ?_)
  rw [keccakCycleChunkPlaces, affineChunkPlaces,
    layoutColumn?_affineChunkPlacesFrom 0 _ (Nat.zero_le j)
      (by rw [Nat.zero_add]; exact Finset.mem_range.1 mem),
    Option.map_some, Option.getD_some]

/-- **The committed indicators of one chunk of a corner record.** Local column `k` is the cell of
indicator `chunk.committedStart + k` of the record of rank `rank`, zero where the record has no
cell.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:519` (`KeccakPortShape::cell`) -/
def cornerChunkIndicators (logSheets : ℕ)
    (cells : Fin (2 ^ logT) → Fin (256 * 2 ^ logSheets) → F128) (rank : ℕ)
    (chunk : PointerChunkPlace) : Fin chunk.width → F128 :=
  fun k => cellValue cells
    (cornerCycleCell s keccak c logT logSheets rank (chunk.committedStart + k.val))

/-- **A read with weights on one chunk gives its value on the record's indicators of that
chunk.** The column of a pointer output whose aux read has weights only on chunk `u`'s layout
columns is the read's `chunkValue` there. -/
theorem cornerLinkInputs_chunkColumn (data : (committedBundle s).Data)
    {o : Fin (keccakCycleShape logT).wire} {aux : EarlyAuxRead}
    (output : (keccakCycleReads point draws).output o = .pointer aux)
    (u : Fin (keccakCycleWidths logT).length)
    (outside : ∀ column, ¬ ((keccakCycleChunk logT u).layoutStart ≤ column ∧
      column < (keccakCycleChunk logT u).layoutStart + (keccakCycleChunk logT u).width) →
        aux.weights column = 0)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data o x =
      aux.chunkValue (keccakCycleChunk logT u)
        (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
          (vertexIndex x) (keccakCycleChunk logT u)) := by
  rw [cornerLinkInputs_pointerColumn s keccak c view point draws values data output,
    sum_cycleIndicators_of_chunk logT u _ _ outside, CharTwo.sub_eq_add, add_comm]
  rfl

/-- **An affine digit read has weights on its chunk only.** -/
theorem affineDigitRead_weights_outside (chunk : PointerChunkPlace) (coefficient : ℕ → F128)
    (column : ℕ)
    (out : ¬ (chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width)) :
    (affineDigitRead chunk coefficient).weights column = 0 := by
  simp only [affineDigitRead, out, ite_false]

/-- **The output at the position of cycle read `u` is that read.** -/
theorem KeccakCycleReads.output_cyclePosition {shape : KeccakEarlyShape}
    (reads : KeccakCycleReads shape) (u : Fin shape.cycleChunks) :
    reads.output (shape.cyclePosition u) = .pointer (reads.cycle u) := by
  have low : ¬ (shape.cyclePosition u).val < 2 := by
    show ¬ 2 + u.val < 2
    omega
  have high : (shape.cyclePosition u).val < 2 + shape.cycleChunks := by
    show 2 + u.val < 2 + shape.cycleChunks
    omega
  rw [KeccakCycleReads.output, dite_eq_right_of_eq_false (eq_false low),
    dite_eq_left_of_eq_true (eq_true high)]
  exact congrArg (fun u => EarlyLinkOutput.pointer (reads.cycle u))
    (Fin.ext (show 2 + u.val - 2 = u.val by omega))

/-- **The output at the position of the `k`-th mirrored read is that read.** -/
theorem KeccakCycleReads.output_mirrorPosition {shape : KeccakEarlyShape}
    (reads : KeccakCycleReads shape) (k : Fin shape.certified.length) :
    reads.output (shape.mirrorPosition k) = .pointer (reads.mirror k) := by
  have flag : ¬ (shape.mirrorPosition k).val < 2 := by
    show ¬ 2 + shape.cycleChunks + k.val < 2
    omega
  have cycle : ¬ (shape.mirrorPosition k).val < 2 + shape.cycleChunks := by
    show ¬ 2 + shape.cycleChunks + k.val < 2 + shape.cycleChunks
    omega
  have mirror : (shape.mirrorPosition k).val < 2 + shape.cycleChunks + shape.certified.length := by
    show 2 + shape.cycleChunks + k.val < 2 + shape.cycleChunks + shape.certified.length
    omega
  rw [KeccakCycleReads.output, dite_eq_right_of_eq_false (eq_false flag),
    dite_eq_right_of_eq_false (eq_false cycle), dite_eq_left_of_eq_true (eq_true mirror)]
  exact congrArg (fun k => EarlyLinkOutput.pointer (reads.mirror k))
    (Fin.ext (show 2 + shape.cycleChunks + k.val - 2 - shape.cycleChunks = k.val by omega))

/-- **The cycle column of chunk `u` at a record vertex** is the direct read of `u` on the
record's committed indicators of that chunk.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs:270` (in `bind_with_tables`) -/
theorem cornerLinkInputs_cycleColumn (data : (committedBundle s).Data)
    (u : Fin (keccakCycleWidths logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).cyclePosition u) x =
      ((keccakCycleReads point draws).cycle u).chunkValue (keccakCycleChunk logT u)
        (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
          (vertexIndex x) (keccakCycleChunk logT u)) :=
  cornerLinkInputs_chunkColumn s keccak c view point draws values data
    ((keccakCycleReads point draws).output_cyclePosition u) u
    (affineDigitRead_weights_outside (keccakCycleChunk logT u)
      (cubeWeight (keccakCycleChunkPoint point u))) x

/-- **The mirrored column of the `k`-th certified chunk at a record vertex** is its mirrored read
on the record's committed indicators of that chunk.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs:518` (in `new_with_tables`) -/
theorem cornerLinkInputs_mirrorColumn (data : (committedBundle s).Data)
    (k : Fin (keccakCycleCertified logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).mirrorPosition k) x =
      ((keccakCycleReads point draws).mirror k).chunkValue
        (keccakCycleChunk logT ((keccakCycleCertified logT)[k]))
        (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
          (vertexIndex x) (keccakCycleChunk logT ((keccakCycleCertified logT)[k]))) :=
  cornerLinkInputs_chunkColumn s keccak c view point draws values data
    ((keccakCycleReads point draws).output_mirrorPosition k) ((keccakCycleCertified logT)[k])
    (affineDigitRead_weights_outside (keccakCycleChunk logT ((keccakCycleCertified logT)[k]))
      fun digit => cubeWeight (keccakCycleChunkPoint point ((keccakCycleCertified logT)[k]))
        (digit ^^^ (2 ^ (keccakCycleWidths logT)[(keccakCycleCertified logT)[k]] - 1))) x

/-- **On one-hot indicators, the cycle column is the equality weight of the digit.**

How to read it. At the record vertex `x`, the committed indicators of cycle chunk `u` are those of
the digit value `v` (`affineOneHot`). Then the cycle column of `u` is $\mathrm{eq}(r_u, v)$, for
$r_u$ chunk `u`'s coordinates in the cycle point $r_3$.

Why each premise is there. `hv`: a digit of a chunk of width $w$ is below $2^w$. `oneHot`: the
record's indicators are one-hot. The mirror check of a certified chunk at $r_3$ forces it except
on few points $r_3$ (`card_cornerMirrorHolds_le`), and a one-bit chunk whose cell is a bit is
one-hot (`exists_affineOneHot_of_width_one`). -/
theorem cornerLinkInputs_cycleColumn_oneHot (data : (committedBundle s).Data)
    (u : Fin (keccakCycleWidths logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) {v : ℕ}
    (hv : v ≤ (keccakCycleChunk logT u).width)
    (oneHot : cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
      (vertexIndex x) (keccakCycleChunk logT u) = affineOneHot _ v) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).cyclePosition u) x =
      cubeWeight (keccakCycleChunkPoint point u) v := by
  rw [cornerLinkInputs_cycleColumn, oneHot]
  exact keccakCycleReads_cycle_oneHot point draws u hv

/-- **On one-hot indicators, the mirrored column is the equality weight of the reflected digit.**

How to read it. At the record vertex `x`, the committed indicators of the `k`-th certified chunk
are those of the digit value `v`. Then its mirrored column is the equality weight at `v` with
every bit of the chunk flipped. The premises are those of `cornerLinkInputs_cycleColumn_oneHot`.
-/
theorem cornerLinkInputs_mirrorColumn_oneHot (data : (committedBundle s).Data)
    (k : Fin (keccakCycleCertified logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) {v : ℕ}
    (hv : v ≤ (keccakCycleChunk logT ((keccakCycleCertified logT)[k])).width)
    (oneHot : cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data)
      (vertexIndex x) (keccakCycleChunk logT ((keccakCycleCertified logT)[k])) =
        affineOneHot _ v) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).mirrorPosition k) x =
      cubeWeight (keccakCycleChunkPoint point ((keccakCycleCertified logT)[k]))
        (v ^^^ (2 ^ (keccakCycleWidths logT)[(keccakCycleCertified logT)[k]] - 1)) := by
  rw [cornerLinkInputs_mirrorColumn, oneHot]
  exact keccakCycleReads_mirror_oneHot point draws k hv

end BinaryJoltQed.Piop.Reduce.Ports.Ported
