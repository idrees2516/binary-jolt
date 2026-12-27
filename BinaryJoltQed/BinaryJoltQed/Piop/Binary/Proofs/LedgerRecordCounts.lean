import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Ledger.Defs.Full.BinaryRecords

/-!
# The full ledger's binary record counts match the record reduction

The full ledger prices each binary product's record draw by its groups
(`ProductShape.storedRecordGroups`). It sizes the product's family group in the cycle reduction
by its output count (`ProductShape.storedOutputs`). This file proves that both counts match
the record reduction that the binary component runs (`BinaryView.records`).

* The record draw has as many coordinates as the reduction draws
  (`records_drawCount_gf`, `records_drawCount_cl`).
* The output count is the reduction's reads and one more claim, the packed high read
  (`records_readCount_gf`, `records_readCount_cl`).

The packed high read is a claim on the family's committed word cells at the record endpoint. Its
value is the endpoint's high value. It is not the count. The count $C$ and its coefficient
$\beta$ enter only the input target $\beta C$, with the write term for Xgf128.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::ProductClaims::finish`

Both rest on two facts about any record reduction with a stored pointer: its draw length
(`drawCount_eq_coordinates`) and its read count (`readCount_add_one`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Ledger (group GroupKind)
open Ledger.Epoch1 (Product ProductShape coordinates)

variable {O : OracleBundle}

/-- The coordinates of two lists of groups add up. -/
private theorem coordinates_append (first second : List Ledger.ChallengeGroup) :
    coordinates (first ++ second) = coordinates first + coordinates second := by
  simp [coordinates]

/-- A group has its kind's length in coordinates, also when it is empty. -/
private theorem group_coordinates (kind : GroupKind) (relation : ℕ) :
    coordinates (group kind relation) = kind.len := by
  unfold group coordinates
  split <;> simp_all

/-- **The record groups have $k + m + 2d$ coordinates**: the $k$ record coefficients, the $m$
coordinates of the record point and the $2d$ mirror draws. -/
theorem storedRecordGroups_coordinates (product : Product) (dims : ProductShape) :
    coordinates (dims.storedRecordGroups product) =
      product.recordCoefficients + dims.recordBits + dims.storedMirrors := by
  rw [Ledger.Epoch1.ProductShape.storedRecordGroups, coordinates_append, coordinates_append,
    group_coordinates, group_coordinates, group_coordinates]
  rfl

/-- **A stored-pointer record reduction draws as many elements as the ledger's record groups.**

How to read the premises: the reduction's sources, count coefficient and write coefficient are
the product's $k$ record coefficients. Its record dimension is $m$ and its pointer has $d$
digits. The mirror draws are then $2d$ on both sides.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem drawCount_eq_coordinates (R : RecordReduction O) (product : Product) (dims : ProductShape)
    (hSources : R.sources.length + 1 + R.writeCount = product.recordCoefficients)
    (hRecords : R.logRecords = dims.recordBits) (hDigits : R.digitCount = dims.digits) :
    R.drawCount = coordinates (dims.storedRecordGroups product) := by
  have hD : R.pointer.layout.digitCount = dims.digits := hDigits
  simp only [storedRecordGroups_coordinates, RecordReduction.drawCount,
    DigitLayout.mirrorDrawCount, Ledger.Epoch1.ProductShape.storedMirrors]
  omega

/-- **The ledger's output count is the reduction's reads and the packed high read.** The reads are
$d$ direct, $d$ mirrored and one padding read, and with the write term $d + 1$ more.

How to read the premises: the reduction has the write term exactly for the Xgf128 product, and
its pointer has $d$ digits.
`binary/descriptor.rs::BinaryRecordShape::output_count` -/
theorem readCount_add_one (R : RecordReduction O) (product : Product) (dims : ProductShape)
    (hWrites : R.writes = decide (product = .gf)) (hDigits : R.digitCount = dims.digits) :
    R.readCount + 1 = dims.storedOutputs product := by
  have hMirror : R.mirrorCount = dims.digits := by
    simpa [RecordReduction.mirrorCount, DigitLayout.mirrored] using hDigits
  have hD : R.pointer.layout.digitCount = dims.digits := hDigits
  simp only [RecordReduction.readCount, Ledger.Epoch1.ProductShape.storedOutputs, hMirror, hD,
    hWrites]
  cases product <;> simp <;> omega

/-- **The Xgf128 record draw has the ledger's length.** Read `view` as the Xgf128 component,
whose record dimension is $m$ and whose committed pointer has $d$ digits. -/
theorem records_drawCount_gf (view : BinaryView O) (hKind : view.kind = .gf128)
    (digits : DigitPointer O view.logT) (dims : ProductShape)
    (hRecords : view.logRecords = dims.recordBits)
    (hDigits : digits.layout.digitCount = dims.digits)
    (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    (view.records digits true rho sigma lambdas).drawCount =
      coordinates (dims.storedRecordGroups .gf) :=
  drawCount_eq_coordinates _ .gf dims
    (by simp [BinaryView.records, hKind, BinaryKind.sources, RecordReduction.writeCount,
      Ledger.Epoch1.Product.recordCoefficients]) hRecords hDigits

/-- **The Zbc record draw has the ledger's length.** Read `view` as the Zbc component, whose
record dimension is $m$ and whose committed pointer has $d$ digits. -/
theorem records_drawCount_cl (view : BinaryView O) (hKind : view.kind = .carryless)
    (digits : DigitPointer O view.logT) (dims : ProductShape)
    (hRecords : view.logRecords = dims.recordBits)
    (hDigits : digits.layout.digitCount = dims.digits)
    (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    (view.records digits false rho sigma lambdas).drawCount =
      coordinates (dims.storedRecordGroups .cl) :=
  drawCount_eq_coordinates _ .cl dims
    (by simp [BinaryView.records, hKind, BinaryKind.sources, RecordReduction.writeCount,
      Ledger.Epoch1.Product.recordCoefficients]) hRecords hDigits

/-- **The Xgf128 output count is its record reads and the packed high read.** -/
theorem records_readCount_gf (view : BinaryView O) (digits : DigitPointer O view.logT)
    (dims : ProductShape) (hDigits : digits.layout.digitCount = dims.digits)
    (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    (view.records digits true rho sigma lambdas).readCount + 1 = dims.storedOutputs .gf :=
  readCount_add_one _ .gf dims (by simp [BinaryView.records]) hDigits

/-- **The Zbc output count is its record reads and the packed high read.** -/
theorem records_readCount_cl (view : BinaryView O) (digits : DigitPointer O view.logT)
    (dims : ProductShape) (hDigits : digits.layout.digitCount = dims.digits)
    (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    (view.records digits false rho sigma lambdas).readCount + 1 = dims.storedOutputs .cl :=
  readCount_add_one _ .cl dims (by simp [BinaryView.records]) hDigits

end BinaryJoltQed.Piop.Binary
