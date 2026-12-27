import BinaryJoltQed.Piop.Binary.Defs.ReadClaims
import BinaryJoltQed.Piop.Binary.Defs.Records

/-!
# The record reduction's pointer reads as linear reads of the stored pointer

The record reduction reads the stored pointer three ways (`RecordReduction.readTable`). Each
read is linear in the auxiliary columns, so each is a `PointerRead`: a weight per column and a
public constant.

* The direct read of digit $u$ at a cycle point $r$ weighs value $v$ by
  $\mathrm{eq}(r_u, v)$. Its constant is zero.
* The mirrored read of digit $u$ weighs value $v$ by $\mathrm{eq}(r_u, v \oplus (2^w - 1))$. Its
  constant is zero.
* The padding read $\sum_u \beta''_u (1 + s_{u,0})$ weighs the column of value zero of digit
  $u$ by $\beta''_u$. Its constant is $\sum_u \beta''_u$.

Rust builds the same three reads as `AuxRead`s and hands them to `BinaryRead` with the
auxiliary group. The Xgf128 write reads are direct reads at the write point. The word read of
Xgf128 is a read of the word group, not of the pointer, so it has no form here.

## Main definitions

* `CommittedPointer.digitWeight`: the column weights of a read of one digit.
* `CommittedPointer.directPointerRead`, `CommittedPointer.mirroredPointerRead`,
  `CommittedPointer.paddingPointerRead`: the three reads.
* `RecordReduction.paddingCoefficient`: the padding coefficient $\beta''_u$ of the record draw.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer.Bridge (wordBits)

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The column weights of a read of one digit**: weight `coefficient v` on the column of value
$v$ of digit `digit`, and zero on every other auxiliary column.

How to read it: the sum over the digit's values picks the one value whose column is `c`, if
any. Distinct values of distinct digits have distinct columns, so at most one term is nonzero.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def digitWeight (digit : Fin pointer.layout.digitCount) (coefficient : ℕ → F128) : ℕ → F128 :=
  fun c => ∑ entry : Fin (2 ^ pointer.layout.width digit),
    if pointer.column digit entry = c then coefficient entry.val else 0

/-- **The direct read of a digit as a pointer read**: weight $\mathrm{eq}(r_u, v)$ on the column
of value $v$ of digit $u$, at the cycle point $r$, and constant zero.

How to read it: this is `DigitPointer.directRead` with its weights placed on the auxiliary
columns. The stored pointer has no zero digit to eliminate, so the constant is zero.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def directPointerRead (point : Fin logT → F128) (digit : Fin pointer.layout.digitCount) :
    PointerRead where
  weight := pointer.digitWeight digit (Integer.cubeWeight (pointer.layout.chunkPoint point digit))
  constant := 0

/-- **The mirrored read of a digit as a pointer read**: weight
$\mathrm{eq}(r_u, v \oplus (2^w - 1))$ on the column of value $v$ of digit $u$, and constant
zero.

How to read it: this is `DigitPointer.mirroredRead` with its weights placed on the auxiliary
columns.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables` -/
def mirroredPointerRead (point : Fin logT → F128) (digit : Fin pointer.layout.digitCount) :
    PointerRead where
  weight := pointer.digitWeight digit fun value =>
    Integer.cubeWeight (pointer.layout.chunkPoint point digit)
      (value ^^^ (2 ^ pointer.layout.width digit - 1))
  constant := 0

/-- **The padding read as a pointer read**: weight $\beta''_u$ on the column of value zero of
each digit $u$, and constant $\sum_u \beta''_u$.

How to read it: `padding u` is $\beta''_u$. The read is $\sum_u \beta''_u (1 + s_{u,0})$, as
`DigitPointer.paddingRead` writes it. Rust starts from the zero read and, for each digit, adds
$\beta''_u$ to the constant and to the weight of the digit's first column.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding` -/
def paddingPointerRead (padding : Fin pointer.layout.digitCount → F128) : PointerRead where
  weight c := ∑ digit, pointer.digitWeight digit (fun value => if value = 0 then padding digit
    else 0) c
  constant := ∑ digit, padding digit

end CommittedPointer

namespace RecordReduction

variable {O : OracleBundle} {R : RecordReduction O}

/-- **The padding coefficient $\beta''_u$ of digit `digit`** in the record draw: mirror draw
$2u + 1$, and zero past the end.

How to read it: this is `DigitLayout.paddingOf` of the mirror draws, indexed by a plain number.
So it applies to any layout with the same digit count.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def paddingCoefficient (draws : Fin R.drawCount → F128) (digit : ℕ) : F128 :=
  DigitLayout.drawAt (mirrorDraws draws) (2 * digit + 1)

variable (R)

/-- **The tensor claims that the verifier forms from the reported reads**, for a stored pointer
`pointer`: one per read, in wire order. With $d$ digits the wire holds

* at position $u < d$ the direct read of digit $u$ at $r_3$;
* at position $d + u$ the mirrored read of digit $u$;
* at position $2d$ the padding read;
* with the write term, at position $2d + 1 + u$ the direct read of digit $u$ at $r_5$, and at
  position $3d + 1$ the word read.

Each pointer read gives a tensor claim on the committed cells (`ReadClaimHolds`). The word read
reads the word group, which has no public suffix. Its claim is the read itself.

Scope: the word read here is of the logical word `R.word`, and the write term follows `R.writes`.
Nothing here ties them to the committed word group or to the Xgf128 family.
`RecordReduction.readClaimsHold_iff_storedClaimsHold` does, under named premises.

How to read it: `cyclePoint` is $r_3$, `writePoint` is $r_5$ and `point` is the member's final
point $\rho$. `values` are the reported reads.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def ReadClaimsHold (pointer : CommittedPointer O R.logT) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) : Prop :=
  (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
    (pointer.directPointerRead cyclePoint digit) (valueAt values digit) point) ∧
  (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
    (pointer.mirroredPointerRead cyclePoint digit)
    (valueAt values (pointer.layout.digitCount + digit)) point) ∧
  pointer.ReadClaimHolds data (pointer.paddingPointerRead fun digit => paddingCoefficient draws digit)
    (valueAt values (pointer.layout.digitCount + pointer.layout.digitCount)) point ∧
  (R.writes = true →
    (∀ digit : Fin pointer.layout.digitCount, pointer.ReadClaimHolds data
      (pointer.directPointerRead writePoint digit)
      (valueAt values (pointer.layout.digitCount + pointer.layout.digitCount + 1 + digit)) point) ∧
    valueAt values (pointer.layout.digitCount + pointer.layout.digitCount + 1 +
        pointer.layout.digitCount) =
      Integer.multilinearAt point fun record : Fin (2 ^ R.logRecords) =>
        bitWeight (R.word data) bitPoint record)

end RecordReduction

end BinaryJoltQed.Piop.Binary
