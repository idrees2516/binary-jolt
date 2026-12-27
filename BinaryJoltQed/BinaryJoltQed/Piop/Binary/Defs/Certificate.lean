import BinaryJoltQed.Piop.Binary.Defs.Pointer

/-!
# Soundness of the mirror certificate: what it proves and its error

The record reduction checks the mirror certificate at the cycle point $r_3$ (`Certified`).
Completeness needs only that one-hot digits pass it (`certified_of_encodes`). Soundness needs
the converse: a certificate that holds at a random point forces one-hot digits, except with a
small probability over the point.

The converse rests on one polynomial fact. Write $D(X)$ for the multilinear extension of a
digit's stored indicator table. Then $D(X)\,D(1 + X) = \prod_h X_h (1 + X_h)$ holds as a
polynomial identity exactly when the table is the indicator of one value
(`OneHotMirror.mirror_iff`). Both sides have degree at most two in each of the $w$ digit
variables. So if the table is not one-hot, the identity holds on at most $2w q^{w-1}$ of the
$q^w$ digit points (Schwartz and Zippel).

Every digit has a mirror, one-bit digits included, so the converse does not need the stored
indicators to be bits. A dead record must also have a vanishing padding read, which forces
every digit to zero.

No union over the records is needed. Whether some record fails to decode depends only on the
committed data, so one failing record and digit can be fixed before $r_3$ is drawn. That digit's
residual is a nonzero polynomial in $r_3$ of degree at most two in each coordinate. So at most
$2\log T$ out of every $q$ cycle points are bad. This error belongs to the draw of $r_3$, which
the cycle join makes. None of the five draws of the binary component charges it.

## Main definitions

* `DigitPointer.DigitOneHot`, `DigitPointer.RecordOneHot`: one digit, or every digit of a record,
  selects exactly one value.
* `DigitPointer.Decodes`: the digits name cycles inside the trace, with cycle zero on dead
  records.
* `certificateError`: the error $2 \log T / q$ of the converse.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT : ℕ}

namespace DigitPointer

variable (pointer : DigitPointer O logT)

/-- **A digit of a record is one-hot**: some value below $2^w$ is the digit, and the stored
indicator of value $v$ is one exactly when $v$ is that value. -/
def DigitOneHot (data : O.Data) (record : ℕ) (digit : Fin pointer.layout.digitCount) : Prop :=
  ∃ value < 2 ^ pointer.layout.width digit, ∀ entry,
    pointer.stored data record digit entry = if entry.val = value then 1 else 0

/-- **Every digit of a record is one-hot.** -/
def RecordOneHot (data : O.Data) (record : ℕ) : Prop :=
  ∀ digit, pointer.DigitOneHot data record digit

/-- **The digits decode to trace cycles**: some cycle per record is encoded by the digits
(`Encodes`), and every dead record, at or past `live`, names cycle zero.

This is the conclusion that the record reduction's trace language needs (`traceLanguage`). -/
def Decodes (data : O.Data) (logRecords live : ℕ) : Prop :=
  ∃ cycle : ℕ → ℕ, pointer.Encodes data logRecords cycle ∧
    ∀ record, live ≤ record → cycle record = 0

end DigitPointer

/-- **The error of the certificate's converse**: $2 \log T / q$ for a trace of $2^{\log T}$
cycles and $q$ field elements, whatever the number of records.

It is not a union bound. One failing record and digit is fixed by the committed data. A digit of
width $w$ fails on at most $2w/q$ of the cycle points, and $w$ is at most $\log T$. The cycle
point is drawn by the cycle join, so this error is not one of the five draws of `binaryError`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def certificateError (logT : ℕ) : ℚ :=
  (2 * logT : ℚ) / Fintype.card F128

end BinaryJoltQed.Piop.Binary
