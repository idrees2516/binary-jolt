import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.BlockReads
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Opening
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Terminals

/-!
# The early reads built from Rust's block weights

This file states what the reads of `BlockReads.lean` compute. A pointer output's read is the sum,
over the cycle blocks, of the lifted local weights read on the cells, less the corrections and
the constant. Rust's test keeps exactly the blocks on which the read has a nonzero layout weight.

## Rust's test and the cell test

Rust tests a block's local column weights for zero, and so does the model;
`outputCheck_holds_iff` holds with this test. A test on the lifted cell weights agrees with it
when the lift is injective (`cellWeights_eq_zero_iff`). The lift need not be injective: the
record equality can vanish on a block's rectangle.

## Main statements

* `blockColumnWeights_eq_zero_iff`: Rust's test on a block, in terms of the layout weights.
* `copiedColumnWeights_eq`: Rust's copy path gives the first-match weights for disjoint chunks.
* `earlyPointerRead_value`, `earlyFlagRead_value`: the value of each read.
* `keptBlocks_earlyPointerRead`: the kept blocks are the reads of the blocks Rust keeps.
* `outputCheck_earlyReadOf_holds_iff`: each output's check, with Rust's reads.
* `eval_recordColumn_of_isEqCombination`: an equality combination is its own extension.
* `keccakEarlyPartition_columnsAreReads`: a Keccak partition's record columns are the reads.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **Rust's test on a block, in layout terms.** The local weights are all zero exactly when
every indicator of the block that a chunk holds has layout weight zero. -/
theorem blockColumnWeights_eq_zero_iff (chunks : List PointerChunkPlace) (start width : ℕ)
    (aux : ℕ → F128) :
    blockColumnWeights chunks start width aux = 0 ↔
      ∀ column : Fin width, ∀ layout ∈ layoutColumn? chunks (start + column.val), aux layout = 0 := by
  rw [funext_iff]
  refine forall_congr' fun column => ?_
  simp only [blockColumnWeights, Pi.zero_apply]
  cases layoutColumn? chunks (start + column.val) <;> simp

/-- **Copying the chunks in order, from any start weights.** For disjoint chunks, local column
`l` ends with the layout weight of the chunk that holds it, or its start weight if none does. -/
theorem foldl_copyChunk (chunks : List PointerChunkPlace) (disjoint : ChunksDisjoint chunks)
    (start width : ℕ) (aux : ℕ → F128) (weights : Fin width → F128) (column : Fin width) :
    chunks.foldl (copyChunk start width aux) weights column =
      ((layoutColumn? chunks (start + column.val)).map aux).getD (weights column) := by
  induction chunks generalizing weights with
  | nil => simp [layoutColumn?]
  | cons chunk rest ih =>
    rw [List.foldl_cons, ih (List.pairwise_cons.1 disjoint).2]
    by_cases holds : chunk.Holds (start + column.val)
    · have none : layoutColumn? rest (start + column.val) = none := by
        simp only [layoutColumn?, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
        exact fun other member => (List.pairwise_cons.1 disjoint).1 other member _ holds
      have first : layoutColumn? (chunk :: rest) (start + column.val) =
          some (chunk.layoutStart + (start + column.val - chunk.committedStart)) := by
        have range : chunk.committedStart ≤ start + column.val ∧
            start + column.val < chunk.committedStart + chunk.width := holds
        simp only [layoutColumn?, List.find?_cons, range, and_self, decide_true, Option.map_some]
      rw [none, first]
      simp [copyChunk, holds]
    · have skip : layoutColumn? (chunk :: rest) (start + column.val) =
          layoutColumn? rest (start + column.val) := by
        have range : ¬(chunk.committedStart ≤ start + column.val ∧
            start + column.val < chunk.committedStart + chunk.width) := holds
        simp only [layoutColumn?, List.find?_cons, range, decide_false]
      rw [skip]
      simp [copyChunk, holds]

/-- **Rust's copy path gives the first-match weights** when the chunks are disjoint. Rust copies
every chunk's overlap with the block; `blockColumnWeights` reads the first chunk that holds each
indicator.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with` -/
theorem copiedColumnWeights_eq (chunks : List PointerChunkPlace) (disjoint : ChunksDisjoint chunks)
    (start width : ℕ) (aux : ℕ → F128) :
    copiedColumnWeights chunks start width aux = blockColumnWeights chunks start width aux := by
  funext column
  rw [copiedColumnWeights, foldl_copyChunk chunks disjoint]
  rfl

/-- **A block's read on the cells**: the lifted local weights read on the cells, less the
correction. -/
theorem PointerBlockPlace.read_value {cycles columns : ℕ} (block : PointerBlockPlace cycles columns)
    (chunks : List PointerChunkPlace) (aux : ℕ → F128) (cells : Fin cycles → Fin columns → F128) :
    (block.read chunks aux).value cells =
      cellSum (block.lift (blockColumnWeights chunks block.start block.width aux)) cells -
        block.correction (blockColumnWeights chunks block.start block.width aux) :=
  rfl

/-- **A pointer output's value**: the sum over the cycle blocks of each block's read, less the
aux read's constant. -/
theorem earlyPointerRead_value {cycles columns : ℕ} (chunks : List PointerChunkPlace)
    (blocks : List (PointerBlockPlace cycles columns)) (aux : EarlyAuxRead)
    (cells : Fin cycles → Fin columns → F128) :
    (earlyPointerRead chunks blocks aux).value cells =
      (blocks.map fun block =>
        cellSum (block.lift (blockColumnWeights chunks block.start block.width aux.weights)) cells -
          block.correction (blockColumnWeights chunks block.start block.width aux.weights)).sum -
        aux.constant := by
  simp only [earlyPointerRead, EarlyOutputRead.value, List.map_map, Function.comp_def,
    PointerBlockPlace.read_value]

/-- **A flag's value**: the cells read with the lift of weight one on the flag's column. -/
theorem earlyFlagRead_value {cycles columns : ℕ}
    (lift : (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128)) (column : Fin 2)
    (cells : Fin cycles → Fin columns → F128) :
    (earlyFlagRead lift column).value cells = cellSum (lift (Pi.single column 1)) cells :=
  rfl

/-- **The kept blocks are the reads of the blocks Rust keeps**: those with a nonzero local
weight, in block order. -/
theorem keptBlocks_earlyPointerRead {cycles columns : ℕ} (chunks : List PointerChunkPlace)
    (blocks : List (PointerBlockPlace cycles columns)) (aux : ℕ → F128) :
    keptBlocks (blocks.map fun block => block.read chunks aux) =
      (blocks.filter fun block => blockColumnWeights chunks block.start block.width aux ≠ 0).map
        fun block => block.read chunks aux := by
  simp only [keptBlocks, List.filter_map, Function.comp_def, PointerBlockPlace.read]

/-- **Rust's test and the cell test agree for an injective lift.** Then a block's cell weights
are zero exactly when its local weights are. -/
theorem cellWeights_eq_zero_iff {cycles columns : ℕ} (block : PointerBlockPlace cycles columns)
    (chunks : List PointerChunkPlace) (aux : ℕ → F128) (injective : Function.Injective block.lift) :
    (block.read chunks aux).cellWeights = 0 ↔ (block.read chunks aux).columnWeights = 0 := by
  simp only [PointerBlockPlace.read]
  refine ⟨fun zero => injective ?_, fun zero => ?_⟩
  · rw [zero]
    exact (LinearMap.map_zero _).symm
  · rw [zero]
    exact LinearMap.map_zero _

/-- **Each output's check, with Rust's reads**: it holds exactly when the sent value is the
read's value on the cells. For a pointer output that value is `earlyPointerRead_value`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims` -/
theorem outputCheck_earlyReadOf_holds_iff {cycles columns : ℕ}
    (flagLift : (Fin 2 → F128) →ₗ[F128] (Fin cycles → Fin columns → F128))
    (chunks : List PointerChunkPlace) (blocks : List (PointerBlockPlace cycles columns))
    (output : EarlyLinkOutput) (value : F128) (cells : Fin cycles → Fin columns → F128) :
    (outputCheck (earlyReadOf flagLift chunks blocks output) value).Holds cells ↔
      value = (earlyReadOf flagLift chunks blocks output).value cells :=
  outputCheck_holds_iff _ value cells

/-! ### The record columns are the reads -/

section Combination

variable {n : ℕ} {M N : Type} [AddCommGroup M] [Module F128 M] [AddCommGroup N] [Module F128 N]

/-- **A constant is an equality combination**, because the equality weights sum to one. -/
theorem IsEqCombination.const (value : M) : IsEqCombination fun _ : Fin n → F128 => value := by
  intro point
  rw [← Finset.sum_smul, Terminal.weights_sum, one_smul]

/-- **A linear image of an equality combination is one.** -/
theorem IsEqCombination.map {f : (Fin n → F128) → M} (combination : IsEqCombination f)
    (g : M →ₗ[F128] N) : IsEqCombination fun point => g (f point) := by
  intro point
  dsimp only
  rw [combination point, map_sum]
  simp only [map_smul]

/-- **Applying an equality combination of linear maps to a fixed argument gives one.** -/
theorem IsEqCombination.apply {f : (Fin n → F128) → M →ₗ[F128] N}
    (combination : IsEqCombination f) (argument : M) :
    IsEqCombination fun point => f point argument := by
  intro point
  dsimp only
  rw [combination point, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- **A difference of equality combinations is one.** -/
theorem IsEqCombination.sub {f g : (Fin n → F128) → M} (hf : IsEqCombination f)
    (hg : IsEqCombination g) : IsEqCombination fun point => f point - g point := by
  intro point
  dsimp only
  rw [hf point, hg point, ← Finset.sum_sub_distrib]
  simp only [smul_sub]

/-- **A list sum of equality combinations is one.** -/
theorem IsEqCombination.list_sum {α : Type} (items : List α) (f : α → (Fin n → F128) → M)
    (combination : ∀ item ∈ items, IsEqCombination (f item)) :
    IsEqCombination fun point => (items.map fun item => f item point).sum := by
  induction items with
  | nil => simpa using IsEqCombination.const (n := n) (0 : M)
  | cons item rest ih =>
    intro point
    have head := combination item List.mem_cons_self point
    have tail := ih (fun other member => combination other (List.mem_cons_of_mem _ member)) point
    dsimp only at tail ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [head, tail, ← Finset.sum_add_distrib]
    simp only [smul_add]

end Combination

/-- **The cell sum as a linear map** of the weights, for fixed cells. -/
def cellSumMap {cycles columns : ℕ} (cells : Fin cycles → Fin columns → F128) :
    (Fin cycles → Fin columns → F128) →ₗ[F128] F128 where
  toFun weight := cellSum weight cells
  map_add' a b := by simp only [cellSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [cellSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- **An equality combination is the extension of its vertex values.** At any point, the
multilinear extension of `f` on the cube is `f` itself. -/
theorem eval_recordColumn_of_isEqCombination {n : ℕ} {f : (Fin n → F128) → F128}
    (combination : IsEqCombination f) (point : Fin n → F128) :
    MvPolynomial.eval point (recordColumn fun x => f (vertexPoint x)) = f point := by
  rw [Terminal.row_sum, combination point]
  simp only [smul_eq_mul]

variable {O : OracleBundle}

/-- **A pointer output's value at the endpoint `point`**, from the blocks at every endpoint. -/
theorem KeccakEarlyLink.pointer_value {wire cycles columns : ℕ}
    (link : KeccakEarlyLink O wire cycles columns) (aux : EarlyAuxRead)
    (point : Fin link.recordBits → F128) (cells : Fin cycles → Fin columns → F128) :
    (earlyPointerRead link.chunks (link.blocks.map fun block => block.atPoint point) aux).value
        cells =
      (link.blocks.map fun block =>
        cellSum (block.lift point (blockColumnWeights link.chunks block.start block.width
          aux.weights)) cells -
        block.correction point (blockColumnWeights link.chunks block.start block.width
          aux.weights)).sum - aux.constant := by
  rw [earlyPointerRead_value, List.map_map]
  rfl

/-- **Each read's value is an equality combination of the endpoint.** The layout weights and
the constant do not depend on the endpoint; the lifts and corrections are combinations. -/
theorem KeccakEarlyLink.read_value_isEqCombination {wire cycles columns : ℕ}
    (link : KeccakEarlyLink O wire cycles columns) (data : O.Data) (o : Fin wire) :
    IsEqCombination fun point => (link.reads point o).value (link.cells data) := by
  simp only [KeccakEarlyLink.reads]
  cases link.outputs o with
  | flag column =>
    exact (link.flagLift_combination.apply (Pi.single column 1)).map (cellSumMap _)
  | pointer aux =>
    simp only [earlyReadOf, KeccakEarlyLink.pointer_value]
    refine IsEqCombination.sub ?_ (IsEqCombination.const _)
    refine IsEqCombination.list_sum link.blocks _ fun block _ => ?_
    exact ((block.lift_combination.apply _).map (cellSumMap _)).sub
      (block.correction_combination.apply _)

/-- **A Keccak partition's record columns are the reads of the committed cells.** At every
endpoint, each output's honest value is what the verifier's read computes there.

This discharges `EarlyPartition.ColumnsAreReads` for `keccakEarlyPartition`. The proof is
multilinearity: the column is the read at each vertex, and the read is an equality combination.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
`:111` (lift), `:117` (correction) -/
theorem keccakEarlyPartition_columnsAreReads {cycles columns : ℕ} (shape : KeccakEarlyShape)
    (draws : KeccakEarlyDraws shape) (link : KeccakEarlyLink O shape.wire cycles columns)
    (data : O.Data) (point : Fin link.recordBits → F128) :
    (keccakEarlyPartition shape draws link).ColumnsAreReads data point (link.reads point)
      (link.cells data) := fun o =>
  eval_recordColumn_of_isEqCombination (link.read_value_isEqCombination data o) point

end BinaryJoltQed.Piop.Reduce.Ports.Ported
