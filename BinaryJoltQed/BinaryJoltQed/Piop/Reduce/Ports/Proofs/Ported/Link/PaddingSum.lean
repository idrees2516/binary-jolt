import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CycleReads
import BinaryJoltQed.Piop.Binary.Proofs.CapacityRanges
import BinaryJoltQed.Spec.Full.Proofs.Placement

/-!
# The padding pieces of the Keccak cycle blocks sum to the full padding read

The early Keccak link sends one padding output per block of the cycle pointer. Each output reads
the padding piece of its block (`cyclePaddingPiece`). This file proves that the pieces add up to
the full padding read $G$, the read the mirror certificate builds for the whole pointer.

## What Rust does

* The mirror certificate builds $G$ by adding $\beta''_u$ on every layout column of every chunk
  $u$ (`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables`).
* `padding_piece` adds the same weights, but only on the columns a predicate accepts
  (`pointer/port.rs::MirrorCertificate::padding_piece`).
* `link_reads` accepts a column for block $b$ when the column's committed indicator lies in the
  block (`keccak_port/link.rs::KeccakPortShape::link_reads`).

The blocks tile the committed indicators of the pointer, and every layout column of a chunk has
its indicator among them. So each column of a chunk lies in exactly one block.

## Main definitions

* `fullPaddingRead`, `cycleFullPaddingRead`: the read $G$, for any chunks and for the cycle
  pointer.

## Main statements

* `paddingPiece_weights`: a block's piece is $G$ on the columns the block holds, zero elsewhere.
* `committedColumn?_affineChunkPlacesFrom_lt`: an affine chunk's column has a committed indicator
  below the pointer's indicator count.
* `cyclePaddingPieces_weights_sum`, `cyclePaddingPieces_constant_sum`: the pieces of all cycle
  blocks sum to $G$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Verifier.Transcript (F128)

/-- **The full padding read $G$**: weight $\beta''_u$ on each layout column of chunk $u$, and
constant zero.

How to read it. `padding u` is the padding coefficient $\beta''_u$ of chunk `u`. The constant is
zero because the pointer is affine: the zero digit's coefficient cancels it.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::add_padding` (affine branch) -/
def fullPaddingRead (chunks : List PointerChunkPlace) (padding : ℕ → F128) : EarlyAuxRead where
  weights column :=
    (chunks.mapIdx fun u chunk =>
      if chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width then padding u
      else 0).sum
  constant := 0

/-- **The full padding read of the cycle pointer**, with the padding coefficients `padding`.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables` -/
def cycleFullPaddingRead (logT : ℕ) (padding : Fin (keccakCycleWidths logT).length → F128) :
    EarlyAuxRead :=
  fullPaddingRead (keccakCycleChunkPlaces logT)
    (fun u => if h : u < (keccakCycleWidths logT).length then padding ⟨u, h⟩ else 0)

/-- **A block's padding piece is $G$ on the columns the block holds**, and zero on the others. -/
theorem paddingPiece_weights (chunks : List PointerChunkPlace) (padding : ℕ → F128)
    (start width column : ℕ) :
    (paddingPiece chunks padding start width).weights column =
      if blockHoldsColumn chunks start width column then
        (fullPaddingRead chunks padding).weights column
      else 0 := by
  by_cases holds : blockHoldsColumn chunks start width column = true
  · simp only [paddingPiece, fullPaddingRead, holds, and_true, ite_true]
  · simp only [holds, paddingPiece]
    refine List.sum_eq_zero fun x mem => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 mem
    simp

/-- **A column outside every chunk has zero weight in $G$.** -/
theorem fullPaddingRead_weights_of_none (chunks : List PointerChunkPlace) (padding : ℕ → F128)
    {column : ℕ} (none : committedColumn? chunks column = none) :
    (fullPaddingRead chunks padding).weights column = 0 := by
  have outside := List.find?_eq_none.1 (Option.map_eq_none_iff.1 none)
  refine List.sum_eq_zero fun x mem => ?_
  obtain ⟨i, bound, rfl⟩ := List.mem_mapIdx.1 mem
  have := outside _ (List.getElem_mem bound)
  simp only [decide_eq_true_eq] at this
  simp [this]

/-- **The committed indicator of a column, one chunk at a time.** The first chunk decides when it
holds the column. -/
theorem committedColumn?_cons (chunk : PointerChunkPlace) (chunks : List PointerChunkPlace)
    (column : ℕ) :
    committedColumn? (chunk :: chunks) column =
      if chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width then
        some (chunk.committedStart + (column - chunk.layoutStart))
      else committedColumn? chunks column := by
  by_cases inside : chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width
  · simp [committedColumn?, inside]
  · simp only [committedColumn?, List.find?_cons, inside, decide_false, ite_false]

/-- **An affine chunk's column has a committed indicator below the pointer's count.** The chunks
start at indicator `committed`. They hold `pointerCommittedBits widths` indicators in all. -/
theorem committedColumn?_affineChunkPlacesFrom_lt (committed : ℕ) (widths : List ℕ)
    {column cell : ℕ} (found : committedColumn? (affineChunkPlacesFrom committed widths) column =
      some cell) :
    cell < committed + _root_.BinaryJoltQed.Full.pointerCommittedBits widths := by
  induction widths generalizing committed with
  | nil => simp [affineChunkPlacesFrom, committedColumn?] at found
  | cons width rest ih =>
    simp only [_root_.BinaryJoltQed.Full.pointerCommittedBits, List.map_cons, List.sum_cons]
    rw [affineChunkPlacesFrom, committedColumn?_cons] at found
    split_ifs at found with inside
    · simp only [Option.some.injEq] at found
      simp only [Protocol.Layout.indicators] at inside
      omega
    · have := ih _ found
      simp only [_root_.BinaryJoltQed.Full.pointerCommittedBits, Protocol.Layout.indicators]
        at this
      omega

/-- **Consecutive ranges hold a cell at most once.** Summing `value` over the ranges that hold
`cell` gives `value` when the ranges' span holds the cell, and zero otherwise. -/
theorem sum_consecutiveRanges_holds (value : F128) (cell : ℕ) (es : List ℕ) (start : ℕ) :
    ((_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges start es).map fun range =>
        if range.1 ≤ cell ∧ cell < range.1 + 2 ^ range.2 then value else 0).sum =
      if start ≤ cell ∧ cell < start + (es.map (2 ^ ·)).sum then value else 0 := by
  induction es generalizing start with
  | nil => simp [_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges]
  | cons e es ih =>
    simp only [_root_.BinaryJoltQed.Piop.Binary.consecutiveRanges, List.map_cons, List.sum_cons,
      ih]
    generalize 2 ^ e = size
    generalize (es.map (2 ^ ·)).sum = rest
    split_ifs <;> first | (exfalso; omega) | simp

/-- **The weight of the cycle blocks' pieces on one column is $G$'s weight there.**

How to read it. Block `b`'s padding output reads `cyclePaddingPiece logT padding b`. On every
layout column the weights of all blocks add up to the weight of the full read.

Why it holds. The blocks tile the pointer's committed indicators, widest first. A column of a
chunk has its indicator among them, so exactly one block holds it. A column outside every chunk
has weight zero in every piece. -/
theorem cyclePaddingPieces_weights_sum (logT : ℕ)
    (padding : Fin (keccakCycleWidths logT).length → F128) (column : ℕ) :
    ∑ b, (cyclePaddingPiece logT padding b).weights column =
      (cycleFullPaddingRead logT padding).weights column := by
  set full := (cycleFullPaddingRead logT padding).weights column
  have key := Fin.sum_univ_fun_getElem (keccakCycleBlocks logT) fun block =>
    if blockHoldsColumn (keccakCycleChunkPlaces logT) block.1 (2 ^ block.2) column then full
    else 0
  simp only [cyclePaddingPiece, paddingPiece_weights]
  refine Eq.trans key ?_
  rw [keccakCycleBlocks, _root_.BinaryJoltQed.Full.Epoch1.wideBlocks,
    _root_.BinaryJoltQed.Piop.Binary.capacityRanges_eq_consecutiveRanges]
  cases found : committedColumn? (keccakCycleChunkPlaces logT) column with
  | none =>
    have zero : full = 0 := fullPaddingRead_weights_of_none _ _ found
    simp [zero]
  | some cell =>
    have below := committedColumn?_affineChunkPlacesFrom_lt 0 _ found
    simp only [blockHoldsColumn, found, decide_eq_true_eq]
    rw [sum_consecutiveRanges_holds, _root_.BinaryJoltQed.Full.capacitySpans_sum]
    simp only [Nat.zero_le, Nat.zero_add, true_and] at below ⊢
    simp [below]

/-- **The constants of the cycle blocks' pieces sum to $G$'s constant**, which is zero. -/
theorem cyclePaddingPieces_constant_sum (logT : ℕ)
    (padding : Fin (keccakCycleWidths logT).length → F128) :
    ∑ b, (cyclePaddingPiece logT padding b).constant =
      (cycleFullPaddingRead logT padding).constant := by
  simp [cyclePaddingPiece, paddingPiece, cycleFullPaddingRead, fullPaddingRead]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
