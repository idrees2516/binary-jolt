import BinaryJoltQed.Piop.Integer.Bridge.Defs.Pointer
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The affine pointer certificate of one pointer layout

A pointer stores, for each record, affine digit indicators of a cycle. Digit zero is one plus
the sum of the stored indicators. The certificate reads each digit at its cycle coordinates.
It reads each digit wider than one bit again at the reflected point. A last read combines the
stored indicators with one padding coefficient per digit. Every read is affine in the stored
indicators.

The M table's pointer and each Xbigint class pointer use this one certificate. Rust shares it
as `PointerRelation`. Only the live prefix differs between the two uses: the certificate is
stated for any live count.

## Main definitions

* `PointerLayout.mirrored`, `coefficient`: the wide digits and the draw order.
* `PointerLayout.valueWeight`, `readConstant`, `readWeight`, `readTable`: the affine reads.
* `PointerLayout.residual`, `mirrorConstant`: the mirror and padding residual.
* `PointerLayout.digitProduct`, `residualAt`, `Certified`: the identities on one record.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge.PointerLayout

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT logRecords : ℕ} (layout : PointerLayout O logT logRecords)

/-- **The digits that need a mirror**: those wider than one bit. A one-bit indicator and its
affine complement already form a one-hot pair.
`crates/binary-jolt-arith/src/mirror.rs:34` (`DigitZero::needs_mirror`) -/
def mirrored : List (Fin layout.digitCount) :=
  (List.finRange layout.digitCount).filter fun digit => layout.width digit != 1

/-- **The number of mirror coefficients**: a padding coefficient per digit and a mirror
coefficient per mirrored digit.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:258` (`MirrorCoefficients::affine_draws`) -/
abbrev mirrorCount : ℕ := layout.digitCount + layout.mirrored.length

/-- **The number of certificate reads**: the direct digits, the mirrored digits and one padding
read.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:59` (`PointerRelation::read_count`) -/
abbrev readCount : ℕ := layout.mirrorCount + 1

/-- The direct read of a digit. -/
def digit (index : Fin layout.digitCount) : Fin layout.readCount :=
  Fin.castAdd 1 (Fin.castAdd layout.mirrored.length index)

/-- The mirrored read of the mirrored digit at position `index`. -/
def reflected (index : Fin layout.mirrored.length) : Fin layout.readCount :=
  Fin.castAdd 1 (Fin.natAdd layout.digitCount index)

/-- The padding read, the last certificate read. -/
abbrev padding : Fin layout.readCount := Fin.last layout.mirrorCount

/-- **A mirror coefficient by digit**: the padding coefficient when `isPadding`. When not
`isPadding`, the digit's mirror coefficient, for a digit in `mirrored`. A digit's draws follow
those of the earlier digits. A wide digit's mirror draw comes before its padding draw.

How to read it: a one-bit digit has no mirror coefficient. For it, the function returns its
padding draw whatever `isPadding` is. The residual asks for mirrors of mirrored digits only.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:266` (`MirrorCoefficients::split`),
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:281-289` -/
def coefficient (draws : Fin layout.mirrorCount → F128) (index : Fin layout.digitCount)
    (isPadding : Bool) : F128 :=
  let before := (layout.mirrored.filter fun earlier => earlier < index).length
  let position := index.val + before + if isPadding && layout.width index != 1 then 1 else 0
  ∑ draw, if draw.val = position then draws draw else 0

/-- The coordinates of the cycle point that a digit reads. -/
def chunkPoint (point : Fin logT → F128) (index : Fin layout.digitCount) :
    Fin (layout.width index) → F128 :=
  Records.subPoint point (layout.start index) (layout.width index)

/-- **The weight of a digit value in a read**, before digit zero is eliminated. The direct read
weighs value $v$ by $\mathrm{eq}(r_u, v)$. The mirrored read weighs it by
$\mathrm{eq}(r_u, 2^w - 1 - v)$. The padding read weighs every nonzero value by the padding
coefficient. The complement $2^w - 1 - v$ is `v ^^^ (2 ^ w - 1)`, as Rust computes it.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:467` (`MirrorCertificate::new_with_tables`) -/
def valueWeight (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128)
    (read : Fin layout.readCount) (index : Fin layout.digitCount) (value : ℕ) : F128 :=
  let chunk := layout.chunkPoint point index
  if read = Fin.last layout.mirrorCount then
    if value = 0 then 0 else layout.coefficient draws index true
  else if read = layout.digit index then cubeWeight chunk value
  else ∑ mirror : Fin layout.mirrored.length,
    if read = layout.reflected mirror ∧ layout.mirrored.get mirror = index then
      cubeWeight chunk (2 ^ layout.width index - 1 - value)
    else 0

/-- **The public constant of a read**: the weights of the eliminated zero values.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:190` (`AuxRead::constant`) -/
def readConstant (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128)
    (read : Fin layout.readCount) : F128 :=
  ∑ index, layout.valueWeight point draws read index 0

/-- **The weight of a stored indicator in a read**: its value's weight plus the weight of the
eliminated zero value, since digit zero is one plus the sum of the stored indicators.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:54` (`AuxRead::digit`) -/
def readWeight (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128)
    (read : Fin layout.readCount) (index : Fin layout.digitCount)
    (entry : Fin (2 ^ layout.width index - 1)) : F128 :=
  layout.valueWeight point draws read index (entry.val + 1) +
    layout.valueWeight point draws read index 0

/-- **A certificate read of one record**: its constant plus the weighted stored indicators.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:194` (`AuxRead::evaluate`) -/
def readTable (data : O.Data) (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128)
    (read : Fin layout.readCount) (record : Fin (2 ^ logRecords)) : F128 :=
  layout.readConstant point draws read + ∑ index, ∑ entry,
    layout.readWeight point draws read index entry * layout.stored data record index entry

/-- **The certificate residual** as a polynomial in the reads and the live indicator `none`:
$\sum_u \beta_u (c_u + D_u M_u) + (1 + \ell) P$. Each mirrored digit times its mirror must
meet the target $c_u$. A dead record must read zero padding.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
def residual (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128) :
    MvPolynomial (Option (Fin layout.readCount)) F128 :=
  (1 + MvPolynomial.X none) * MvPolynomial.X (some (Fin.last layout.mirrorCount)) +
    ∑ mirror : Fin layout.mirrored.length,
      let index := layout.mirrored.get mirror
      MvPolynomial.C (layout.coefficient draws index false) *
        (MvPolynomial.C (Protocol.mirrorTarget (layout.chunkPoint point index)) +
          MvPolynomial.X (some (layout.digit index)) *
            MvPolynomial.X (some (layout.reflected mirror)))

/-- **The mirror constant** $c = \sum_u \beta_u c_u$, the residual's constant term.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:596` (`MirrorCertificate::constant`) -/
def mirrorConstant (point : Fin logT → F128) (draws : Fin layout.mirrorCount → F128) : F128 :=
  ∑ mirror : Fin layout.mirrored.length,
    layout.coefficient draws (layout.mirrored.get mirror) false *
      Protocol.mirrorTarget (layout.chunkPoint point (layout.mirrored.get mirror))

/-- **The direct digit product** of one record at a cycle point. Direct reads use no draws.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:37` (`PointerRelation::new`) -/
def digitProduct (data : O.Data) (point : Fin logT → F128) (record : Fin (2 ^ logRecords)) :
    F128 :=
  ∏ index, layout.readTable data point 0 (layout.digit index) record

/-- **The residual of one record**: the residual polynomial at the record's reads, with the
live indicator one exactly on the first `live` records.

How to read it: the residual and the padding read use the very same draws. -/
def residualAt (live : ℕ) (data : O.Data) (point : Fin logT → F128)
    (draws : Fin layout.mirrorCount → F128) (record : Fin (2 ^ logRecords)) : F128 :=
  MvPolynomial.eval
    (fun read : Option (Fin layout.readCount) => read.elim
      (if record.val < live then 1 else 0)
      fun index => layout.readTable data point draws index record)
    (layout.residual point draws)

/-- **The certificate identities at one cycle point**: every record's residual vanishes for
every choice of draws, before the verifier batches them. -/
def Certified (live : ℕ) (data : O.Data) (point : Fin logT → F128) : Prop :=
  ∀ draws record, layout.residualAt live data point draws record = 0

end BinaryJoltQed.Piop.Integer.Bridge.PointerLayout
