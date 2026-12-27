import BinaryJoltQed.Piop.Composition.Full.Spine.AfterCycles
import BinaryJoltQed.Piop.Binary.Defs.Canonical
import BinaryJoltQed.Piop.Bigint.Defs.Records

/-!
# How many values each `reduce.cycles` endpoint carries

The endpoints that the add-ons leave for `reduce.cycles` hold lists (`ProductReduceEnd`,
`KeccakReduceEnd`, `BigintReduceEnd`). Rust reads each list with a length that it computes from
the layout. This file gives each length and a well-formedness predicate that asks for it.

* A binary product reads its pointer digits directly at $r_3$, then mirrored, then one padding
  read. Xgf128 adds the digits at $r_5$ and one word read. The full shape fixes the digit count
  (`Placement.pointerDigits`).
* A Keccak partition reads two flags, the cycle digits, the mirrored cycle digits and one
  padding read per aligned span of the cycle cells. The trace exponent fixes the cycle digits.
* An Xbigint record reads one value per call pointer digit, then one certificate read. The call
  pointer's widths come from the geometry mirrors (`Epoch1.Mirrors.bigintPointerWidths`), not
  from the shape.

How to read the choice of lists: the product and Keccak counts are fixed by the shape. A
length-indexed vector would do for them, but each count is an `Option`. It is `none` outside the
shapes Rust admits, so the vector type would need an admission premise in its index. The
Xbigint count needs the mirrors, which the record types do not take.

## Main definitions

* `productReadCount`, `ProductReduceEnd.WellFormed`: the product read count.
* `keccakLinkOutputCount`, `KeccakReduceEnd.WellFormed`: the Keccak partition value count.
* `bigintRecordOutputCount`, `BigintReduceEnd.WellFormed`: the Xbigint record output count.
* `readCount_eq_productReadCountOf`, `outputCount_eq_bigintRecordOutputCount`: the counts agree
  with the Lean record reductions.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (BinaryKind)

/-! ## Binary products -/

/-- **The read count of a binary product over `digits` pointer digits**: the direct digits at
$r_3$, the mirrored digits, the padding read, then for Xgf128 the direct digits at $r_5$ and the
word read.

Why every digit has a mirrored read: the binary pointer stores its digit zero, so every digit
needs a mirror.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables`,
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def productReadCountOf (kind : BinaryKind) (digits : ℕ) : ℕ :=
  digits + digits + 1 + if kind.writes then digits + 1 else 0

/-- **The read count of a binary product in a shape**: `productReadCountOf` at the digit count
of the binary pointer. It is `none` when the placement has no binary pointer.

Why one digit count for both products: Xgf128 and Zbc share the record pointer layout.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::ProductReduction::width`
(`read_count()`),
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs:250` (`RecordReduction::read_count`) -/
def productReadCount (s : Shape) (kind : BinaryKind) : Option ℕ :=
  s.placement.pointerDigits.map (productReadCountOf kind)

/-- **A product endpoint has the read count of its shape**: the placement has a binary pointer,
and the endpoint reports one value per read. -/
def ProductReduceEnd.WellFormed (s : Shape) (kind : BinaryKind) {logRecords : ℕ}
    (e : ProductReduceEnd logRecords) : Prop :=
  productReadCount s kind = some e.reads.length

/-- **The Lean record reduction reads `productReadCountOf` values.** Its read count is the same
sum, with every digit mirrored.

How to read the premise: the reduction's write flag is the kind's, as in
`BinaryView.canonicalRecords`. -/
theorem readCount_eq_productReadCountOf {O : Interactive.OracleBundle}
    (R : Piop.Binary.RecordReduction O) (kind : BinaryKind) (hWrites : R.writes = kind.writes) :
    R.readCount = productReadCountOf kind R.digitCount := by
  simp [Piop.Binary.RecordReduction.readCount, Piop.Binary.RecordReduction.mirrorCount,
    Piop.Binary.DigitLayout.mirrored, productReadCountOf, hWrites]

/-! ## Keccak partitions -/

/-- **The value count of a Keccak partition** over a cycle pointer of digit widths `widths` and
`cells` indicator cells: two flags, the direct cycle digits, the mirrored cycle digits, then one
padding read per aligned span of the cells.

Why a digit of width one has no mirror: the Keccak cycle pointer is affine. Its digit zero is
not stored, so a one-bit digit cannot hold two ones.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_outputs`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerLayout::certified`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::block_count` -/
def keccakLinkOutputCountOf (widths : List ℕ) (cells : ℕ) : ℕ :=
  2 + widths.length + (widths.filter (· != 1)).length +
    (_root_.BinaryJoltQed.Full.capacitySpans cells).length

/-- **The value count of a Keccak partition at trace exponent `logT`**. It is `none` where Rust
rejects the cycle pointer.

Why both partitions have the same count: the count reads only the cycle pointer, which depends
on $\log T$ alone.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::EarlyMembers::push` (the
partition's `link_outputs`, which the batch reads as its span),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::new` -/
def keccakLinkOutputCount (logT : ℕ) : Option ℕ := do
  let widths ← _root_.BinaryJoltQed.Full.keccakCycleWidths logT
  let cells ← _root_.BinaryJoltQed.Full.affineCells widths
  pure (keccakLinkOutputCountOf widths cells)

/-- **A Keccak endpoint has the value counts of its shape**: one value vector per present
partition, each of the partition value count. -/
def KeccakReduceEnd.WellFormed (s : Shape) (e : KeccakReduceEnd) : Prop :=
  e.partitionValues.length =
      (_root_.BinaryJoltQed.Full.Epoch1.keccakPartitions s.records).length ∧
    ∀ values ∈ e.partitionValues, keccakLinkOutputCount s.logT = some values.length

/-! ## Xbigint records -/

/-- **The output count of an Xbigint record**: one value per digit of the call pointer, then
one combined certificate read.

How to read the argument: `pointerWidths logT` is the call pointer's digit widths. Lean takes it
from the geometry mirrors, since the shape does not record it.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs:56` (`claim_count_for`),
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::geometry` -/
def bigintRecordOutputCount (pointerWidths : ℕ → List ℕ) (logT : ℕ) : ℕ :=
  (pointerWidths logT).length + 1

/-- **An Xbigint endpoint has the output count of its shape**: every record endpoint reports
one value per call pointer digit, plus one.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:749-755` (the Xbigint record
member sends `read_count()` fields) -/
def BigintReduceEnd.WellFormed (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (s : Shape) (e : BigintReduceEnd) : Prop :=
  ∀ m ∈ e.records, m.outputs.length = bigintRecordOutputCount mirrors.bigintPointerWidths s.logT

/-- **The Lean Xbigint record reduction has `bigintRecordOutputCount` outputs** when its pointer
has the call pointer's digit count. -/
theorem outputCount_eq_bigintRecordOutputCount {O : Interactive.OracleBundle}
    (R : Piop.Bigint.RecordReduction O) (pointerWidths : ℕ → List ℕ) (logT : ℕ)
    (hDigits : R.digitCount = (pointerWidths logT).length) :
    R.outputCount = bigintRecordOutputCount pointerWidths logT := by
  simp [Piop.Bigint.RecordReduction.outputCount, bigintRecordOutputCount, hDigits]

end BinaryJoltQed.Piop.Composition.Full.Spine
