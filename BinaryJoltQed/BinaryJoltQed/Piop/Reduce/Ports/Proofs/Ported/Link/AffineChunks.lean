import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.AffineChunks
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.BlockReads

/-!
# The chunks of an affine pointer are disjoint

Rust's copy path for a block's weights relies on disjoint chunks. Rust states this only in a
comment (`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights`).
It holds by construction: `affine_digits` places each chunk right after the one before it. This
file proves it for `affineChunkPlaces`, for any widths. So the copy path gives the first-match
weights of `blockColumnWeights` on every affine pointer, the Keccak cycle pointer included.

## Main statements

* `affineChunkPlaces_disjoint`: the chunks of an affine pointer are disjoint.
* `copiedColumnWeights_affine`: on an affine pointer, Rust's copy path is the first-match path.
* `KeccakEarlyLink.chunksDisjoint`: a Keccak link on the cycle pointer has disjoint chunks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **Every chunk starts at or after the start indicator.** -/
theorem le_committedStart_of_mem_affineChunkPlacesFrom (committed : ℕ) (widths : List ℕ)
    (chunk : PointerChunkPlace) (member : chunk ∈ affineChunkPlacesFrom committed widths) :
    committed ≤ chunk.committedStart := by
  induction widths generalizing committed with
  | nil => simp [affineChunkPlacesFrom] at member
  | cons width rest ih =>
    simp only [affineChunkPlacesFrom, List.mem_cons] at member
    rcases member with same | later
    · subst same
      exact le_rfl
    · exact le_trans (Nat.le_add_right _ _) (ih _ later)

/-- **The chunks of affine digits are disjoint**, from any start indicator. Each chunk ends where
the chunks after it begin. -/
theorem affineChunkPlacesFrom_disjoint (committed : ℕ) (widths : List ℕ) :
    ChunksDisjoint (affineChunkPlacesFrom committed widths) := by
  induction widths generalizing committed with
  | nil => exact List.Pairwise.nil
  | cons width rest ih =>
    unfold ChunksDisjoint at ih ⊢
    rw [affineChunkPlacesFrom]
    refine List.pairwise_cons.2 ⟨fun second member column first later => ?_, ih _⟩
    have after := le_committedStart_of_mem_affineChunkPlacesFrom _ rest second member
    simp only [PointerChunkPlace.Holds] at first later
    omega

/-- **The chunks of an affine pointer are disjoint**, for any digit widths.

Rust admits no affine header whose chunks overlap: `affine_digits` places them one after another.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::affine_digits` (the
running column),
`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights` -/
theorem affineChunkPlaces_disjoint (widths : List ℕ) :
    ChunksDisjoint (affineChunkPlaces widths) :=
  affineChunkPlacesFrom_disjoint 0 widths

/-- **On an affine pointer, Rust's copy path gives the first-match weights.** This is
`copiedColumnWeights_eq` with its disjointness premise discharged.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::block_weights_with` -/
theorem copiedColumnWeights_affine (widths : List ℕ) (start width : ℕ) (aux : ℕ → F128) :
    copiedColumnWeights (affineChunkPlaces widths) start width aux =
      blockColumnWeights (affineChunkPlaces widths) start width aux :=
  copiedColumnWeights_eq _ (affineChunkPlaces_disjoint widths) start width aux

/-- **A Keccak link on the cycle pointer has disjoint chunks.**

`placed` says the link's chunks are those of the cycle pointer of a trace of $2^{\log T}$ cycles,
as `cycle_segments` builds them.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_segments` -/
theorem KeccakEarlyLink.chunksDisjoint {O : OracleBundle} {wire cycles columns : ℕ}
    (link : KeccakEarlyLink O wire cycles columns) (logT : ℕ)
    (placed : link.chunks = keccakCycleChunkPlaces logT) :
    ChunksDisjoint link.chunks := by
  rw [placed]
  exact affineChunkPlaces_disjoint _

end BinaryJoltQed.Piop.Reduce.Ports.Ported
