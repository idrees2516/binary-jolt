import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CommittedLink
import BinaryJoltQed.Piop.Integer.Defs.Multilinear
import BinaryJoltQed.Piop.Integer.Records.Defs.Layout
import BinaryJoltQed.Spec.Full.Defs.Placement.RecordCells
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The aux reads of the Keccak early link as Rust computes them

`KeccakLinkInputs.reads` holds the aux reads of the cycle, mirrored and padding outputs. This
file computes them, and the mirror certificate's constant, from the trace height, the cycle
point $r_3$ and the partition's draw.

## What Rust does

* `link_reads` builds the one-slot cycle factor and the mirror certificate at $r_3$. It rejects a
  cycle chunk without a direct read
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_certificate`).
* A one-slot factor has one read per chunk, and that read is the chunk's direct read
  (`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new`). On an
  affine chunk it puts $\mathrm{eq}(r_u, d) + \mathrm{eq}(r_u, 0)$ on the column of digit $d$, with
  constant $\mathrm{eq}(r_u, 0)$
  (`stages/link/pointer/shifted.rs::PointerFactorPlan::bind_with_tables`, `:270`).
* The mirrored read of a certified chunk reads the equality table at the reflected digit
  (`stages/link/pointer.rs::MirrorCertificate::new_with_tables`, `:518`). Since no chunk lacks a
  direct read, the certificate's mirrored reads come first, in chunk order
  (`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirrored_read`).
* The padding piece of a block adds $\beta''_u$ on each column of chunk $u$ whose committed
  indicator lies in the block. Its constant is zero, since the pointer is affine
  (`crates/binary-jolt-verifier/src/stages/link/pointer/port.rs::padding_piece`;
  `crates/binary-jolt-verifier/src/stages/link/pointer.rs::add_padding`).
* The certificate's public constant is $\sum_u \beta_u \pi(r_u)$ over the chunks with a mirror
  coefficient, for the mirror target $\pi$
  (`stages/link/pointer.rs::MirrorCertificate::new_with_tables`, `:512-516`).
* The blocks are the aligned spans of the pointer's packed cells, widest first
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::segments`).

## Main definitions

* `keccakCycleShape`: the early shape of a Keccak partition, fixed by $\log T$.
* `affineDigitRead`: Rust's aux read of an affine digit, from its coefficient per digit value.
* `cycleDirectRead`, `cycleMirrorRead`, `cyclePaddingPiece`: the three kinds of aux read.
* `keccakMirrorConstant`: the mirror certificate's public constant at the cycle point.
* `keccakCycleReads`: the aux reads of every pointer output, with that constant.

## Main statements

* `affineDigitRead_oneHot`: on the stored indicators of digit $v$, the read gives the
  coefficient of $v$.
* `keccakCycleReads_cycle_oneHot`, `keccakCycleReads_mirror_oneHot`: a cycle read gives
  $\mathrm{eq}(r_u, v)$ and a mirrored read gives the equality weight at the reflected digit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Verifier.Transcript (F128)
open Integer (cubeWeight)

/-! ### The shape of the cycle pointer -/

/-- **The affine chunks are one per digit width.** -/
theorem affineChunkPlacesFrom_length (committed : ℕ) (widths : List ℕ) :
    (affineChunkPlacesFrom committed widths).length = widths.length := by
  induction widths generalizing committed with
  | nil => rfl
  | cons width rest ih => simp [affineChunkPlacesFrom, ih]

/-- **The cycle pointer has one chunk per digit.** -/
theorem keccakCycleChunkPlaces_length (logT : ℕ) :
    (keccakCycleChunkPlaces logT).length = (keccakCycleWidths logT).length :=
  affineChunkPlacesFrom_length 0 _

/-- **The blocks of the cycle pointer**: each block's first packed cell and the log of its
width. There is one block per set bit of the cell count, widest first.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::spans`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::segments` -/
def keccakCycleBlocks (logT : ℕ) : List (ℕ × ℕ) :=
  _root_.BinaryJoltQed.Full.Epoch1.wideBlocks
    (_root_.BinaryJoltQed.Full.pointerCommittedBits (keccakCycleWidths logT))

/-- **The certified chunks of the cycle pointer**: every chunk wider than one bit, in chunk
order. An affine one-bit digit is one-hot for every committed bit, so it needs no mirror.

`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::certified` -/
def keccakCycleCertified (logT : ℕ) : List (Fin (keccakCycleWidths logT).length) :=
  (List.finRange _).filter fun u => (keccakCycleWidths logT)[u] ≠ 1

/-- **The early shape of a Keccak partition**, fixed by $\log T$. The one-slot factor has a single
product, which reads every chunk in order.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_output_iter`,
`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::visit_products`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def keccakCycleShape (logT : ℕ) : KeccakEarlyShape where
  cycleChunks := (keccakCycleWidths logT).length
  certified := keccakCycleCertified logT
  blocks := (keccakCycleBlocks logT).length
  paths := [List.finRange _]

/-- **Chunk `u` of the cycle pointer**: its committed indicators and layout columns. -/
def keccakCycleChunk (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) : PointerChunkPlace :=
  (keccakCycleChunkPlaces logT)[u.val]'(by rw [keccakCycleChunkPlaces_length]; exact u.isLt)

/-- **The coordinates of chunk `u` in the cycle point**: the bits from the sum of the earlier
widths on, low bit first.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerChunk::point` -/
def keccakCycleChunkPoint {logT : ℕ} (point : Fin logT → F128)
    (u : Fin (keccakCycleWidths logT).length) : Fin (keccakCycleWidths logT)[u] → F128 :=
  Integer.Records.subPoint point ((keccakCycleWidths logT).take u.val).sum
    (keccakCycleWidths logT)[u]

/-! ### The reads -/

/-- **Rust's aux read of an affine digit**, from the coefficient `coefficient v` of each digit
value `v`. The column of digit `d ≥ 1` weighs `coefficient d + coefficient 0`. The constant is
`coefficient 0`.

Why digit zero moves. An affine chunk stores no indicator for digit zero. Its indicator is one
plus the sum of the others. So its coefficient joins every stored column and the constant.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def affineDigitRead (chunk : PointerChunkPlace) (coefficient : ℕ → F128) : EarlyAuxRead where
  weights column :=
    if chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width then
      coefficient (column - chunk.layoutStart + 1) + coefficient 0
    else 0
  constant := coefficient 0

/-- **The direct read of cycle chunk `u`** at the cycle point: the equality weight of each digit
value.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::bind_with_tables` -/
def cycleDirectRead {logT : ℕ} (point : Fin logT → F128)
    (u : Fin (keccakCycleWidths logT).length) : EarlyAuxRead :=
  affineDigitRead (keccakCycleChunk logT u) (cubeWeight (keccakCycleChunkPoint point u))

/-- **The mirrored read of cycle chunk `u`**: the equality weight of the reflected digit
value, all bits flipped.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables` -/
def cycleMirrorRead {logT : ℕ} (point : Fin logT → F128)
    (u : Fin (keccakCycleWidths logT).length) : EarlyAuxRead :=
  affineDigitRead (keccakCycleChunk logT u) fun digit =>
    cubeWeight (keccakCycleChunkPoint point u) (digit ^^^ (2 ^ (keccakCycleWidths logT)[u] - 1))

/-- **The committed indicator of a layout column**: the first chunk whose layout columns hold
it decides, and the column keeps its offset.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::committed_column` -/
def committedColumn? (chunks : List PointerChunkPlace) (column : ℕ) : Option ℕ :=
  (chunks.find? fun chunk =>
      decide (chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width)).map
    fun chunk => chunk.committedStart + (column - chunk.layoutStart)

/-- **A block holds a layout column** when the column's committed indicator lies in the block's
cells `start` to `start + width - 1`.

`keccak_port/link.rs::KeccakPortShape::link_reads` (`holds`, in `link_reads`) -/
def blockHoldsColumn (chunks : List PointerChunkPlace) (start width column : ℕ) : Bool :=
  match committedColumn? chunks column with
  | some cell => decide (start ≤ cell ∧ cell < start + width)
  | none => false

/-- **The padding piece of one block**: weight $\beta''_u$ on each layout column of chunk $u$ that
the block holds, and constant zero.

How to read it. `padding u` is the padding coefficient $\beta''_u$ of chunk `u`.

`crates/binary-jolt-verifier/src/stages/link/pointer/port.rs::padding_piece`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::add_padding` (affine branch) -/
def paddingPiece (chunks : List PointerChunkPlace) (padding : ℕ → F128) (start width : ℕ) :
    EarlyAuxRead where
  weights column :=
    (chunks.mapIdx fun u chunk =>
      if chunk.layoutStart ≤ column ∧ column < chunk.layoutStart + chunk.width ∧
          blockHoldsColumn chunks start width column then padding u else 0).sum
  constant := 0

/-- **The padding piece of cycle block `b`**, with the padding coefficients `padding`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads` -/
def cyclePaddingPiece (logT : ℕ) (padding : Fin (keccakCycleWidths logT).length → F128)
    (b : Fin (keccakCycleBlocks logT).length) : EarlyAuxRead :=
  let block := (keccakCycleBlocks logT)[b]
  paddingPiece (keccakCycleChunkPlaces logT)
    (fun u => if h : u < (keccakCycleWidths logT).length then padding ⟨u, h⟩ else 0)
    block.1 (2 ^ block.2)

/-- **The public constant of the cycle pointer's mirror certificate**:
$c = \sum_u \beta_u \pi(r_u)$ over the chunks with a mirror coefficient, where $r_u$ is chunk
`u`'s coordinates in the cycle point and $\pi$ the mirror target. A chunk without a mirror
coefficient reads $\beta_u = 0$.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::new_with_tables`,
`crates/binary-jolt-arith/src/mirror.rs::mirror_target` -/
def keccakMirrorConstant {logT : ℕ} (point : Fin logT → F128)
    (draws : KeccakEarlyDraws (keccakCycleShape logT)) : F128 :=
  ∑ u, draws.mirror u * Protocol.mirrorTarget (keccakCycleChunkPoint point u)

/-- **The aux reads of the Keccak early link**, as `link_reads` returns them, with the mirror
certificate's constant.

How to read it. `point` is the cycle point $r_3$. `draws` is the partition's draw in the link's
parameter block: its padding coefficients weigh the padding pieces, and its mirror coefficients
give the constant.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_reads`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::cycle_certificate` -/
def keccakCycleReads {logT : ℕ} (point : Fin logT → F128)
    (draws : KeccakEarlyDraws (keccakCycleShape logT)) :
    KeccakCycleReads (keccakCycleShape logT) where
  cycle u := cycleDirectRead point u
  mirror k := cycleMirrorRead point ((keccakCycleCertified logT)[k])
  padding b := cyclePaddingPiece logT draws.padding b
  mirrorConstant := keccakMirrorConstant point draws

/-! ### The reads on one-hot digits -/

/-- **The value of an aux read on one chunk's stored indicators**: the constant plus each
column's weight times its indicator. `stored i` is the indicator of digit value `i + 1`. -/
def EarlyAuxRead.chunkValue (read : EarlyAuxRead) (chunk : PointerChunkPlace)
    (stored : Fin chunk.width → F128) : F128 :=
  read.constant + ∑ i, read.weights (chunk.layoutStart + i.val) * stored i

/-- **The stored indicators of digit value `v`** on an affine chunk: indicator `i` is one when
`i + 1 = v`. Digit zero stores no indicator. -/
def affineOneHot (chunk : PointerChunkPlace) (v : ℕ) : Fin chunk.width → F128 :=
  fun i => if i.val + 1 = v then 1 else 0

/-- **On a one-hot affine digit, Rust's read gives the coefficient of its value.**

How to read it. The digit value `v` is at most the chunk's width, which is $2^w - 1$. Its stored
indicators are those of `affineOneHot`. The read's value is then `coefficient v`. This holds in
characteristic two, where `coefficient 0` cancels. -/
theorem affineDigitRead_oneHot (chunk : PointerChunkPlace) (coefficient : ℕ → F128) {v : ℕ}
    (hv : v ≤ chunk.width) :
    (affineDigitRead chunk coefficient).chunkValue chunk (affineOneHot chunk v) = coefficient v := by
  simp only [EarlyAuxRead.chunkValue, affineDigitRead, affineOneHot, Nat.le_add_right,
    add_lt_add_iff_left, Fin.is_lt, and_self, ite_true, Nat.add_sub_cancel_left, mul_ite, mul_one,
    mul_zero]
  rcases Nat.eq_zero_or_pos v with rfl | pos
  · simp
  · have key : ∀ i : Fin chunk.width, i.val + 1 = v ↔ i = ⟨v - 1, by omega⟩ := fun i => by
      rw [Fin.ext_iff]; simp only; omega
    simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Nat.sub_add_cancel pos, ← add_assoc, add_comm (coefficient 0), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

/-- **A cycle read gives the equality weight of the digit.** On the stored indicators of digit
value `v`, the direct read of chunk `u` is $\mathrm{eq}(r_u, v)$. -/
theorem keccakCycleReads_cycle_oneHot {logT : ℕ} (point : Fin logT → F128)
    (draws : KeccakEarlyDraws (keccakCycleShape logT))
    (u : Fin (keccakCycleWidths logT).length) {v : ℕ} (hv : v ≤ (keccakCycleChunk logT u).width) :
    ((keccakCycleReads point draws).cycle u).chunkValue (keccakCycleChunk logT u)
        (affineOneHot _ v) =
      cubeWeight (keccakCycleChunkPoint point u) v :=
  affineDigitRead_oneHot _ _ hv

/-- **A mirrored read gives the equality weight of the reflected digit.** On the stored
indicators of digit value `v`, the mirrored read of the `k`-th certified chunk is the equality
weight at `v` with every bit flipped. -/
theorem keccakCycleReads_mirror_oneHot {logT : ℕ} (point : Fin logT → F128)
    (draws : KeccakEarlyDraws (keccakCycleShape logT))
    (k : Fin (keccakCycleCertified logT).length) {v : ℕ}
    (hv : v ≤ (keccakCycleChunk logT ((keccakCycleCertified logT)[k])).width) :
    ((keccakCycleReads point draws).mirror k).chunkValue
        (keccakCycleChunk logT ((keccakCycleCertified logT)[k])) (affineOneHot _ v) =
      cubeWeight (keccakCycleChunkPoint point ((keccakCycleCertified logT)[k]))
        (v ^^^ (2 ^ (keccakCycleWidths logT)[(keccakCycleCertified logT)[k]] - 1)) :=
  affineDigitRead_oneHot (keccakCycleChunk logT ((keccakCycleCertified logT)[k]))
    (fun digit => cubeWeight (keccakCycleChunkPoint point ((keccakCycleCertified logT)[k]))
      (digit ^^^ (2 ^ (keccakCycleWidths logT)[(keccakCycleCertified logT)[k]] - 1))) hv

end BinaryJoltQed.Piop.Reduce.Ports.Ported
