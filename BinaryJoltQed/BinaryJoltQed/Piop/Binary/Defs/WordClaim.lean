import BinaryJoltQed.Piop.Binary.Defs.RecordReads

/-!
# The Xgf128 word read of a stored record table

An Xgf128 record commits one 64-bit word, the high increment, in group 0 of its family's
placement. The record reduction reads it at the word-bit point $r_{\mathrm{bit}}$ and the record
point $\rho$. `RecordReduction.ReadClaimsHold` states that read on the logical word
`RecordReduction.word`. This file names the committed word and the claim Rust forms on it.

* The placed word reads the committed bit of a word column at a family rank. A rank at or past
  the capacity has no cell, so it reads zero.
* The word claim is the tensor claim of Rust's group-0 read: the equality weights of
  $r_{\mathrm{bit}}$ on the 64 word columns, no constant and no suffix correction.
* `RecordReduction.StoredClaimsHold` is `ReadClaimsHold` with the word read replaced by the
  word claim, and the write term asked exactly for an Xgf128 family.

## Main definitions

* `CommittedPointer.placedWord`: the committed word bits of each family rank, zero past the
  capacity.
* `CommittedPointer.WordClaimHolds`: the tensor claim of the word read.
* `RecordReduction.StoredClaimsHold`: the verifier's tensor claims for a stored record table.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer.Bridge (wordBits)

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The committed word bits of each family rank**: bit `bit` of the word at rank `record`, as
the field element 0 or 1. A rank or bit outside the family's rectangles reads zero.

How to read it: `Full.Epoch1.BinaryFamily.cell` with group `0`, the word group, locates the cell
of a word column at a family rank. A rank at or past the capacity has no cell. So the word is
zero there, as the public suffix of the record cube needs.
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
def placedWord (data : O.Data) : ℕ → ℕ → F128 := fun record bit =>
  match pointer.family.cell pointer.aux pointer.rects 0 bit record with
  | none => 0
  | some c => if pointer.cell data c then 1 else 0

/-- **The tensor claim of the word read**: the committed word cells below the capacity, weighted
by $\mathrm{eq}(\rho, i)\,\mathrm{eq}(r_{\mathrm{bit}}, b)$, sum to the reported value.

How to read it: `bitPoint` is $r_{\mathrm{bit}}$, `point` is $\rho$ and `output` is the
reported word read. Rust's read of group 0 has the equality table of $r_{\mathrm{bit}}$ as its
weights and constant zero. Rust adds the suffix correction only to reads of the auxiliary group.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def WordClaimHolds {n : ℕ} (data : O.Data) (bitPoint : Fin wordBits → F128)
    (point : Fin n → F128) (output : F128) : Prop :=
  ∑ record ∈ Finset.range pointer.family.capacity, Integer.cubeWeight point record *
      RecordReduction.bitWeight (pointer.placedWord data) bitPoint record =
    output

end CommittedPointer

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The verifier's tensor claims for a stored record table**, in wire order. They are those of
`ReadClaimsHold`, except for the write term. An Xgf128 family adds the direct reads at $r_5$
and the word claim on the committed word group (`CommittedPointer.WordClaimHolds`).

How to read it: `ReadClaimsHold` reads the word through the logical word `R.word` and asks the
write term when `R.writes` holds. This definition reads the committed cells and asks the write
term for an Xgf128 family, as Rust's `reads` does.

Scope: the offsets come from `pointer.layout`, and the number of values from `R.pointer`. The
order is the wire order only when the two layouts agree. They agree for the reduction built
from the placement: see `ofPlacement_readsHold_iff_storedClaimsHold`.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
def StoredClaimsHold (pointer : CommittedPointer O R.logT) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) : Prop :=
  (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
    (pointer.directPointerRead cyclePoint digit) (valueAt values digit) point) ∧
  (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
    (pointer.mirroredPointerRead cyclePoint digit)
    (valueAt values (pointer.layout.digitCount + digit)) point) ∧
  pointer.ReadClaimHolds data
    (pointer.paddingPointerRead fun digit => paddingCoefficient draws digit)
    (valueAt values (pointer.layout.digitCount + pointer.layout.digitCount)) point ∧
  (pointer.family.gf = true →
    (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
      (pointer.directPointerRead writePoint digit)
      (valueAt values (pointer.layout.digitCount + pointer.layout.digitCount + 1 + digit))
      point) ∧
    pointer.WordClaimHolds data bitPoint point (valueAt values
      (pointer.layout.digitCount + pointer.layout.digitCount + 1 + pointer.layout.digitCount)))

end RecordReduction

end BinaryJoltQed.Piop.Binary
