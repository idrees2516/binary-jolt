import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Schedule

/-!
# The binary record counts of the full ledger

A binary product (Xgf128 or Zbc) stores each record's cycle pointer in digits. The verifier
draws the record phase of the product and later reduces the record's output claims. This file
gives the two counts the full ledger needs for that: the draw length and the output count.

## The stored pointer

The binary pointer is Rust's balanced layout, which stores digit zero. Every digit then needs
a mirror test, one-bit digits included, since both stored indicators of a one-bit digit could
be one. For $d$ digits the counts are as follows.

* The mirror draws: $2d$ coefficients, a mirror and a padding coefficient per digit.
* The record draw: the source coefficients, the count coefficient $\beta$, the write
  coefficient $\omega$ for Xgf128, the $m$ coordinates of the record point, then the $2d$
  mirror draws.
* The record reads: $d$ direct digit reads, then $d$ mirrored reads and one padding read.
  Xgf128 adds $d$ direct reads at its write point and one word read.
* The output claims of the record family: the record reads and one more for the count.

So Zbc has $d$ direct reads, $d + 1$ mirrored and padding reads and the count: $2d + 2$
outputs. Xgf128 has $2d$ direct reads, $d + 1$ mirrored and padding reads, one increment read
and the count: $3d + 3$ outputs. The increment read is the word read that Xgf128 opens at the
record endpoint.

## The affine counts

The epoch-1 schedule counts a product's mirrors with the affine rule
(`ReplayShape.productMirrors`, `ReplayShape.productOutputs`). An affine one-bit digit needs no
mirror test, so that rule skips the mirror of every one-bit digit. For one cycle bit and one
digit it gives one coefficient instead of two and omits one output. The epoch-1 shapes of
masks 0 to 3 have no retained binary product, so the affine counts never price an epoch-1
draw. They stay as they are, since the epoch-1 theorems read them.

## Main definitions

* `ProductShape.storedMirrors`: the $2d$ mirror draws.
* `ProductShape.storedOutputs`: the output claims of the record family.
* `ProductShape.storedRecordGroups`: the groups of the record draw.

Rust: `crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws`,
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror`,
`binary/descriptor.rs::BinaryRecordShape::record_outputs`.
-/

namespace BinaryJoltQed.Piop.Ledger.Epoch1

namespace ProductShape

variable (dims : ProductShape)

/-- **The mirror draws of a stored pointer**: two per digit, a mirror coefficient and then a
padding coefficient.

How to read it: `dims.digits` is the digit count $d$ of the product's record pointer. Every
stored digit carries a mirror, so no digit width enters the count.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws` -/
def storedMirrors : ℕ := 2 * dims.digits

/-- **The output claims of a product's record with a stored pointer**: the direct digit reads
(two per digit for Xgf128, one for Zbc), the $d$ mirrored reads and the padding read, the
Xgf128 word read, and the count.

How to read it: `gf` is 1 for the Xgf128 product and 0 for Zbc. The Xgf128 write term adds the
second set of direct reads and the word read, Rust's increment output. The total is $2d + 2$
for Zbc and $3d + 3$ for Xgf128.
`binary/descriptor.rs::BinaryRecordShape::output_count` -/
def storedOutputs (product : Product) : ℕ :=
  let gf := (decide (product = .gf)).toNat
  dims.digits * (1 + gf) + (dims.digits + 1) + gf + 1

/-- **The record groups of a product with a stored pointer**: its source and count
coefficients, its record point of $m$ coordinates, then its $2d$ mirror draws, all in one
relation.

How to read it: `product.recordCoefficients` counts the source coefficients, $\beta$ and the
Xgf128 write coefficient $\omega$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def storedRecordGroups (product : Product) : List ChallengeGroup :=
  group (.linear product.recordCoefficients) 0 ++ group (.point dims.recordBits) 0 ++
    group (.linear dims.storedMirrors) 0

end ProductShape

end BinaryJoltQed.Piop.Ledger.Epoch1
