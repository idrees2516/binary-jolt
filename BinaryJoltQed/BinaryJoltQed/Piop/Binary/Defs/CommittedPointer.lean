import BinaryJoltQed.Piop.Binary.Defs.Pointer
import BinaryJoltQed.Spec.Full.Defs.Placement.Epoch1

/-!
# The record pointer read from the Boolean commitment

A binary family stores each record's pointer in the auxiliary group of its retained placement.
Each digit of width $w$ owns $2^w$ consecutive auxiliary columns, and the record sets the column
of its digit's value. This file reads the stored indicators of a `DigitPointer` from those
committed cells.

The committed table is Boolean: its opening proves every cell is a bit. The model takes the
cells as `Bool`, as the integer pointer does (`Integer.Bridge.PointerLayout.cell`). A cell
outside the family's rectangles reads zero.

## Main definitions

* `CommittedPointer`: the digit layout, the retained placement and the committed cells.
* `CommittedPointer.column`: the auxiliary column of a digit value.
* `CommittedPointer.InSuffix`: the ranks past the capacity inside the logical cube.
* `CommittedPointer.cellBit`: the committed bit of an auxiliary column at a rank.
* `CommittedPointer.stored`: the stored indicator, a committed cell or the public suffix.
* `CommittedPointer.toDigitPointer`: the pointer the record reduction reads.
* `CommittedPointer.logicalRead`, `CommittedPointer.committedRead`: a linear read of the auxiliary
  group over the logical cube and over the committed cells.
* `CommittedPointer.suffixMass`, `CommittedPointer.deadWeight`: the two factors of the public
  correction.

## Implementation notes

Rust's retained pointer stores the indicator of digit value zero (`DigitZero::Stored`), and so
does `DigitPointer`. Every column of a digit is read, the column of value zero included.

## The ranks past the physical capacity

The record check runs over the logical cube of $2^n$ ranks, with $n = \lceil \log_2 B \rceil$
for the capacity $B$. Only the first $B$ ranks have committed cells. When $B$ is not a power of
two, ranks $B$ to $2^n - 1$ have none. Rust treats each of them as a record whose pointer names
cycle zero. Its stored indicators are one at value zero of every digit and zero elsewhere.

Rust makes this a public correction of each linear read of the auxiliary group. The read has
weight $w_c$ on auxiliary column $c$ and is taken at the record point $\rho$. The verifier forms

* the suffix mass $S = 1 + \sum_k \sigma_k$, where $\sigma_k$ is the mass of
  $\mathrm{eq}(\rho, \cdot)$ on capacity span $k$.
  In characteristic two, $S = \sum_{B \le i < 2^n} \mathrm{eq}(\rho, i)$.
* the dead weight $W = \sum_u w_{c(u, 0)}$, where $c(u, 0)$ is the column of value zero of digit
  $u$ (`PointerLayout::encoded_columns(0)`).

It adds $S \cdot W$ to the claimed read, after the public constant. The sum is the tensor claim
over the committed cells, which the cycle reduction then checks. Rust adds the correction only
for the auxiliary group, only for a stored pointer, and only when the capacity has more than one
span. With one span the capacity is $2^n$, so $S = 0$ and the correction would vanish anyway.

So `stored` returns the indicator of value zero at ranks $B$ to $2^n - 1$. The logical read over
all $2^n$ ranks is then the committed read plus $S \cdot W$
(`CommittedPointer.logicalRead_eq_committedRead_add`).
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims`,
`pieces.rs::RecordPieces::suffix_mass`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

/-- **The committed pointer of one binary family.**

How to read it: `layout` gives the digit widths. `family`, `aux` and `rects` are the family's
retained placement: its capacity, the auxiliary group width and the committed rectangles.
`cell data c` is the committed bit at cell `c`, a column and a row of the Boolean table.
`binary/descriptor.rs::BinaryRecordShape::encode_record_into` -/
structure CommittedPointer (O : OracleBundle) (logT : ℕ) where
  /-- The digit layout. -/
  layout : DigitLayout logT
  /-- The binary family and its capacity. -/
  family : Full.Epoch1.BinaryFamily
  /-- The width of the auxiliary group. -/
  aux : ℕ
  /-- The family's committed rectangles. -/
  rects : List Full.Rect
  /-- The committed bit of each cell, by column and row. -/
  cell : O.Data → ℕ × ℕ → Bool

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The auxiliary column of a digit value**: value $e$ of digit $u$ sits at column
$\sum_{v < u} 2^{w_v} + e$ of the auxiliary group.

How to read it: the digits sit side by side from column zero, $2^w$ columns for a digit of width
$w$. Column zero of each digit holds value zero.
`binary/descriptor.rs::PointerLayout::without_flags` -/
def column (digit : Fin pointer.layout.digitCount)
    (entry : Fin (2 ^ pointer.layout.width digit)) : ℕ :=
  (∑ earlier ∈ Finset.Iio digit, 2 ^ pointer.layout.width earlier) + entry.val

/-- **A rank of the public suffix**: past the capacity $B$ but inside the logical cube of
$2^{\lceil \log_2 B \rceil}$ ranks. Such a rank has no committed cell.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def InSuffix (record : ℕ) : Prop :=
  pointer.family.capacity ≤ record ∧ record < Full.domainHeight pointer.family.capacity

instance (record : ℕ) : Decidable (pointer.InSuffix record) := by
  unfold InSuffix; infer_instance

/-- **The committed bit of an auxiliary column at a family rank**, as the field element 0 or 1.
A rank or column outside the family's rectangles reads zero.

How to read it: `Full.Epoch1.BinaryFamily.cell` with group `1`, the auxiliary group, locates the
cell of a column at a family rank.
`binary/descriptor.rs::BinaryRecordShape::encode_record_into` -/
def cellBit (data : O.Data) (column record : ℕ) : F128 :=
  match pointer.family.cell pointer.aux pointer.rects 1 column record with
  | none => 0
  | some c => if pointer.cell data c then 1 else 0

/-- **A stored indicator**: the committed bit of its cell below the capacity. A rank of the
public suffix stores the indicator of value zero: one at value zero, zero elsewhere.

How to read it: the suffix branch is the record that Rust's public correction stands for. It
names cycle zero. Every other rank reads its committed cell through `cellBit`.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def stored (data : O.Data) (record : ℕ) (digit : Fin pointer.layout.digitCount)
    (entry : Fin (2 ^ pointer.layout.width digit)) : F128 :=
  if pointer.InSuffix record then (if entry.val = 0 then 1 else 0)
  else pointer.cellBit data (pointer.column digit entry) record

/-- **The record pointer that the record reduction reads**, with its stored indicators taken
from the commitment. -/
def toDigitPointer : DigitPointer O logT where
  layout := pointer.layout
  stored := pointer.stored

/-! ## A linear read of the auxiliary group -/

/-- **The read of one record**: $\sum_{u, v} w_{c(u, v)} \, s_{i, u, v}$, where $w_c$ weighs
auxiliary column $c$ and $s_{i, u, v}$ is the stored indicator of value $v$ of digit $u$.

How to read it: `weight c` is the weight of column `c`. Rust's `BinaryRead` holds the same
weights, indexed by column.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRead::evaluate` -/
def recordRead (data : O.Data) (weight : ℕ → F128) (record : ℕ) : F128 :=
  ∑ digit, ∑ entry, weight (pointer.column digit entry) * pointer.stored data record digit entry

/-- **The read of one record's committed cells**: as `recordRead`, with every indicator taken
from its committed cell. -/
def committedRecordRead (data : O.Data) (weight : ℕ → F128) (record : ℕ) : F128 :=
  ∑ digit, ∑ entry, weight (pointer.column digit entry) *
    pointer.cellBit data (pointer.column digit entry) record

/-- **The logical read** at the record point $\rho$: the record reads over the whole logical
cube, $\sum_{i < 2^n} \mathrm{eq}(\rho, i) \, R(i)$, without the public constant.

How to read it: the cube has `Full.domainHeight` ranks. This is the value the record check
claims for the read, less its constant. -/
def logicalRead {n : ℕ} (data : O.Data) (weight : ℕ → F128) (point : Fin n → F128) : F128 :=
  ∑ record ∈ Finset.range (Full.domainHeight pointer.family.capacity),
    Integer.cubeWeight point record * pointer.recordRead data weight record

/-- **The committed read** at the record point: $\sum_{i < B} \mathrm{eq}(\rho, i) \, C(i)$,
with $C$ the read of the committed cells and $B$ the capacity. Only committed cells enter it.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def committedRead {n : ℕ} (data : O.Data) (weight : ℕ → F128) (point : Fin n → F128) : F128 :=
  ∑ record ∈ Finset.range pointer.family.capacity,
    Integer.cubeWeight point record * pointer.committedRecordRead data weight record

/-- **The suffix mass** $S = \sum_{B \le i < 2^n} \mathrm{eq}(\rho, i)$: the weight of the
ranks past the capacity. Rust computes it as one plus the span masses
(`CommittedPointer.suffixMass_eq_one_add`).
`pieces.rs::RecordPieces::suffix_mass` -/
def suffixMass {n : ℕ} (point : Fin n → F128) : F128 :=
  ∑ record ∈ Finset.Ico pointer.family.capacity (Full.domainHeight pointer.family.capacity),
    Integer.cubeWeight point record

/-- **The dead weight** $W = \sum_u w_{c(u, 0)}$: the weights of the columns of value zero.
These are the columns that the encoding of cycle zero sets.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def deadWeight (weight : ℕ → F128) : F128 :=
  ∑ digit, weight (pointer.column digit ⟨0, Nat.two_pow_pos _⟩)

end CommittedPointer

end BinaryJoltQed.Piop.Binary
