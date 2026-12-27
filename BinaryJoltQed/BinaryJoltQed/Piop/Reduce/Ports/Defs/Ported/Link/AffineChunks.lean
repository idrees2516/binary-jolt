import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.BlockReads
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.KeccakLayouts

/-!
# The chunk places of an affine pointer

`BlockReads.lean` takes a pointer's chunk places as given. This file builds them as Rust does for
an affine pointer, from its digit widths.

## What Rust does

`PointerLayout::affine_digits` lays the chunks out one after another, low digit first. A digit of
width $w$ takes $2^w - 1$ layout columns, after the three flag columns
(`binary/descriptor.rs::PointerLayout::affine_digits`).
`packed_chunks` shifts these ranges so that the first chunk starts at committed indicator zero
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::packed_chunks`).
`PackedPointer::segments` takes those shifted ranges as the committed chunks
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::segments`).

So the chunks are disjoint by construction, for any widths. Rust admits no header whose chunks
overlap. `affineChunkPlaces_disjoint` proves this.

## Main definitions

* `pointerFlagColumns`: the layout columns before the first chunk.
* `affineChunkPlacesFrom`, `affineChunkPlaces`: the chunk places of an affine pointer.
* `keccakCycleChunkPlaces`: the chunk places of a Keccak partition's cycle pointer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

/-- **The layout columns before the first chunk**: the three flag columns.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::FLAG_COLUMNS` -/
def pointerFlagColumns : ℕ := 3

/-- **The chunk places of affine digits, from committed indicator `committed` on.**

How to read it. The first digit of width $w$ takes the $2^w - 1$ indicators from `committed` on.
Its layout columns start `pointerFlagColumns` later. The rest follow from the next indicator.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::affine_digits` -/
def affineChunkPlacesFrom : ℕ → List ℕ → List PointerChunkPlace
  | _, [] => []
  | committed, width :: rest =>
    ⟨committed, Protocol.Layout.indicators width, pointerFlagColumns + committed⟩ ::
      affineChunkPlacesFrom (committed + Protocol.Layout.indicators width) rest

/-- **The chunk places of an affine pointer** with digit widths `widths`, low digit first. The
first chunk starts at committed indicator zero.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::packed_chunks`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::segments` -/
def affineChunkPlaces (widths : List ℕ) : List PointerChunkPlace :=
  affineChunkPlacesFrom 0 widths

/-- **The chunk places of a Keccak partition's cycle pointer**, for a trace of $2^{\log T}$
cycles.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::for_height`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_segments` -/
def keccakCycleChunkPlaces (logT : ℕ) : List PointerChunkPlace :=
  affineChunkPlaces (keccakCycleWidths logT)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
