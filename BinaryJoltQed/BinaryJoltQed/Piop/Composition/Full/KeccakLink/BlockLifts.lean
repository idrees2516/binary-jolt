import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CycleReads
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CommittedFlags

/-!
# The block lifts of the Keccak early link as Rust computes them

`KeccakLinkInputs.blocks` holds the committed blocks of the cycle segment, with their lifts.
This file builds them from a Keccak corner's committed cells, as `tensor_claims_with` does.

## What Rust does

* `tensor_claims_with` weighs each committed record by the endpoint's equality weight at that
  record.
  It puts the block's local weight `l` on the record's cell of committed indicator `start + l`
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:18`, `tensor_claims_with`;
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:35`, `RecordPieces::new`).
* It adds a correction only for public zero records that store indicators. Only a pointer that
  is not affine stores any
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::stored_zero_columns`,
  `:76`). Every pointer of a Keccak partition is affine. So the list of zero columns is empty, and
  no correction is added
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:50`, `:112-114`).

## Main definitions

* `recordCellLift`: local weights placed on each record's cells, weighed by the equality weights.
* `cornerCycleCell`: the committed cell of a corner record's cycle indicator.
* `cycleBlockPlace`, `cornerCycleBlocks`: the blocks of the cycle segment with their lifts.

## Main statements

* `recordCellLift_combination`: the lift is an equality combination of its vertex lifts.
* `cornerCycleBlocks_length`: there is one block per padding piece of the early shape.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (keccakCells)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity cornerPartition)
open Ledger.Full (KeccakShape)

/-- **The lift at the record of rank `rank`**: local weight `l` on the record's cell `cellOf rank
l`. A missing cell takes no weight.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:35` (`RecordPieces::new`) -/
def vertexCellLift {width cycles columns : ℕ}
    (cellOf : ℕ → Fin width → Option (Fin cycles × Fin columns)) (rank : ℕ) :
    (Fin width → F128) →ₗ[F128] (Fin cycles → Fin columns → F128) :=
  ∑ l : Fin width, (LinearMap.proj l).smulRight (cellIndicator (cellOf rank l))

/-- **The lift at the endpoint `point`**: each record's lift, weighed by the endpoint's equality
weight at the record's vertex.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:18` (`tensor_claims_with`) -/
def recordCellLift {recordBits width cycles columns : ℕ}
    (cellOf : ℕ → Fin width → Option (Fin cycles × Fin columns)) (point : Fin recordBits → F128) :
    (Fin width → F128) →ₗ[F128] (Fin cycles → Fin columns → F128) :=
  ∑ x : Vertex recordBits, equalityWeight point (vertexPoint x) • vertexCellLift cellOf
    (vertexIndex x)

/-- **At a vertex, the lift is that record's lift.** -/
theorem recordCellLift_vertexPoint {recordBits width cycles columns : ℕ}
    (cellOf : ℕ → Fin width → Option (Fin cycles × Fin columns)) (s : Vertex recordBits) :
    recordCellLift cellOf (vertexPoint s) = vertexCellLift cellOf (vertexIndex s) := by
  simp only [recordCellLift, equalityWeight_vertexPoint, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The lift is the equality combination of its vertex lifts.** -/
theorem recordCellLift_combination {recordBits width cycles columns : ℕ}
    (cellOf : ℕ → Fin width → Option (Fin cycles × Fin columns)) :
    IsEqCombination (recordCellLift (recordBits := recordBits) cellOf) := by
  intro point
  simp only [recordCellLift_vertexPoint]
  rfl

/-- **The zero correction is an equality combination.** -/
theorem zeroCorrection_combination {recordBits width : ℕ} :
    IsEqCombination (fun _ : Fin recordBits → F128 => (0 : (Fin width → F128) →ₗ[F128] F128)) := by
  intro point
  simp

/-- **The committed cell of indicator `index` of corner `c`'s cycle pointer, at rank `rank`.** A
rank at or past the capacity has none, and so has a corner without cells.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:519` (`KeccakPortShape::cell`) -/
def cornerCycleCell (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (logT logSheets rank index : ℕ) : Option (Fin (2 ^ logT) × Fin (256 * 2 ^ logSheets)) :=
  if rank < cornerCapacity keccak s.records c then
    match keccakCells s (cornerPartition keccak c == .sponge) with
    | some cells => stackedCellPlace logT logSheets (cells.cell rank .cycle index)
    | none => none
  else none

/-- **One block of corner `c`'s cycle segment**: its first packed cell `start`, its width
`2 ^ log`, and its lift. The correction is zero, since the cycle pointer is affine.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs:213` (`PointerSegment`),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs:18` (`tensor_claims_with`) -/
def cycleBlockPlace (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (recordBits logT logSheets : ℕ) (block : ℕ × ℕ) :
    RecordBlockPlace recordBits (2 ^ logT) (256 * 2 ^ logSheets) where
  start := block.1
  width := 2 ^ block.2
  lift := recordCellLift fun rank l => cornerCycleCell s keccak c logT logSheets rank
    (block.1 + l.val)
  correction _ := 0
  lift_combination := recordCellLift_combination _
  correction_combination := zeroCorrection_combination

/-- **The blocks of corner `c`'s cycle segment**, in block order, widest first.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_segments` -/
def cornerCycleBlocks (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (recordBits logT logSheets : ℕ) :
    List (RecordBlockPlace recordBits (2 ^ logT) (256 * 2 ^ logSheets)) :=
  (keccakCycleBlocks logT).map (cycleBlockPlace s keccak c recordBits logT logSheets)

/-- **There is one block per padding piece of the early shape.** -/
theorem cornerCycleBlocks_length (s : Shape) (keccak : KeccakShape)
    (c : Fin keccak.partitions.length) (recordBits logT logSheets : ℕ) :
    (cornerCycleBlocks s keccak c recordBits logT logSheets).length =
      (keccakCycleShape logT).blocks := by
  simp [cornerCycleBlocks, keccakCycleShape]

/-- **Each block's lift at a record vertex puts weight `l` on the record's cycle cell.** -/
theorem cycleBlockPlace_lift_vertexPoint (s : Shape) (keccak : KeccakShape)
    (c : Fin keccak.partitions.length) (recordBits logT logSheets : ℕ) (block : ℕ × ℕ)
    (x : Vertex recordBits) :
    (cycleBlockPlace s keccak c recordBits logT logSheets block).lift (vertexPoint x) =
      vertexCellLift (fun rank l => cornerCycleCell s keccak c logT logSheets rank
        (block.1 + l.val)) (vertexIndex x) :=
  recordCellLift_vertexPoint _ x

end BinaryJoltQed.Piop.Reduce.Ports.Ported
