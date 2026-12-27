import BinaryJoltQed.Piop.Integer.Bridge.Defs.Tables
import BinaryJoltQed.Piop.Integer.Bridge.Defs.PointerRelation

/-!
# The M table's affine pointer certificate

The M table's pointer certificate is the shared affine pointer certificate
(`Defs/PointerRelation.lean`) at the M pointer. A digit occupies consecutive cycle
coordinates. The certificate reads it at those coordinates and, for a digit wider than one
bit, at the reflected point. The last read combines the stored indicators with one padding
coefficient per digit. All reads are affine in the committed cells.

## Main definitions

* `PointerCertificateView` checks the ranks and addresses of the placement.
* `readConstant`, `readWeight` and `readTable` name the shared affine reads at the M pointer.
* `residual` combines the mirror identities with the padding check on unused records.

## Main results

The bridge statements give the degree bounds and characterize vanishing at every cycle point.
-/
noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open Interactive Verifier.Transcript

variable {O : OracleBundle} {view : BridgeView O}

-- CHECK: crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::with_live_counts
-- keeps the allocated pointer cells even when fewer records are live.
/-- The placement allocates pointer cells for every reserved rank.
Each allocated indicator has a cell in the Boolean commitment. No unallocated rank has one.
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::record_rects` -/
structure PointerCertificateView (view : BridgeView O) where
  /-- Number of ranks with storage. -/
  ranks : ℕ
  /-- The certificate uses the same allocation as coverage registration. -/
  ranks_eq : ranks = view.registration.placement.ranks
  /-- The packed rectangles cover the allocated ranks and stay inside the commitment. -/
  placed : ∀ record digit entry,
    match view.pointer.address record digit entry with
    | none => ranks ≤ record.val
    | some (cycle, column) => record.val < ranks ∧ cycle < 2 ^ view.logT ∧
        column < 256 * 2 ^ view.pointer.committedSheetsLog

namespace PointerCertificateView

variable (certificate : PointerCertificateView view)

/-- The number of direct reads, one per chunk of cycle bits. -/
abbrev digitCount (_certificate : PointerCertificateView view) := view.pointer.digitCount

/-- Indices of the digits needing a mirror, in pointer order: `PointerLayout.mirrored` of the
M pointer.
`crates/binary-jolt-arith/src/mirror.rs:34` (`DigitZero::needs_mirror`) -/
def mirrored (certificate : PointerCertificateView view) : List (Fin certificate.digitCount) :=
  view.pointer.mirrored

/-- The M certificate's mirrored digits are those of the M pointer, by definition. -/
@[simp] theorem mirrored_eq : certificate.mirrored = view.pointer.mirrored := rfl

/-- Each digit has a padding coefficient, preceded by a mirror coefficient for a wide digit.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:258` (`MirrorCoefficients::affine_draws`) -/
abbrev mirrorCount (certificate : PointerCertificateView view) :=
  certificate.digitCount + certificate.mirrored.length

/-- The wire contains the direct digits, the mirrored digits and one padding read.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:59` (`PointerRelation::read_count`) -/
abbrev readCount (certificate : PointerCertificateView view) := certificate.mirrorCount + 1

/-- The direct read of a digit: `PointerLayout.digit` of the M pointer. -/
def digit (index : Fin certificate.digitCount) : Fin certificate.readCount :=
  view.pointer.digit index

/-- The reflected read following all direct digits: `PointerLayout.reflected`. -/
def reflected (index : Fin certificate.mirrored.length) : Fin certificate.readCount :=
  view.pointer.reflected index

/-- A coefficient by digit and kind, in Rust's draw order: `PointerLayout.coefficient`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:266` (`MirrorCoefficients::split`) -/
def coefficient (draws : Fin certificate.mirrorCount → F128)
    (index : Fin certificate.digitCount) (padding : Bool) : F128 :=
  view.pointer.coefficient draws index padding

/-- The coordinates of the cycle point used by this digit: `PointerLayout.chunkPoint`. -/
def chunkPoint (point : Fin view.logT → F128) (index : Fin certificate.digitCount) :
    Fin (view.pointer.width index) → F128 :=
  view.pointer.chunkPoint point index

/-- The coefficient of a digit value before eliminating zero: `PointerLayout.valueWeight`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:467` (`MirrorCertificate::new_with_tables`) -/
def valueWeight (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128)
    (read : Fin certificate.readCount) (index : Fin certificate.digitCount) (value : ℕ) : F128 :=
  view.pointer.valueWeight point draws read index value

/-- Eliminating digit zero leaves its coefficient as a public constant:
`PointerLayout.readConstant`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:190` (`AuxRead::constant`) -/
def readConstant (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128)
    (read : Fin certificate.readCount) : F128 :=
  view.pointer.readConstant point draws read

/-- Each stored entry also receives the coefficient of the omitted zero entry:
`PointerLayout.readWeight`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:54` (`AuxRead::digit`) -/
def readWeight (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128)
    (read : Fin certificate.readCount) (index : Fin certificate.digitCount)
    (entry : Fin (2 ^ view.pointer.width index - 1)) : F128 :=
  view.pointer.readWeight point draws read index entry

/-- One affine read over all record slots, including the sampled padding read:
`PointerLayout.readTable`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:194` (`AuxRead::evaluate`) -/
def readTable (data : O.Data) (point : Fin view.logT → F128)
    (draws : Fin certificate.mirrorCount → F128) (read : Fin certificate.readCount)
    (record : Fin (2 ^ view.logRecords)) : F128 :=
  view.pointer.readTable data point draws read record

/-- Each wide digit times its reflection must equal the public mirror target. Only unused
slots contribute the padding read. The variable `none` denotes the live mask:
`PointerLayout.residual`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
def residual (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128) :
    MvPolynomial (Option (Fin certificate.readCount)) F128 :=
  view.pointer.residual point draws

/-! ### Unfolding in the M names

Proofs about the M table rewrite with these lemmas to see the shared formula in the M names.
Each holds by `rfl`. -/

/-- **The direct read of a digit** in the M names. -/
theorem digit_eq (index : Fin certificate.digitCount) :
    certificate.digit index = Fin.castAdd 1 (Fin.castAdd certificate.mirrored.length index) := rfl

/-- **The weight of a digit value** in the M names. -/
theorem valueWeight_eq (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128)
    (read : Fin certificate.readCount) (index : Fin certificate.digitCount) (value : ℕ) :
    certificate.valueWeight point draws read index value =
      let chunk := certificate.chunkPoint point index
      if read = Fin.last certificate.mirrorCount then
        if value = 0 then 0 else certificate.coefficient draws index true
      else if read = certificate.digit index then cubeWeight chunk value
      else ∑ mirror : Fin certificate.mirrored.length,
        if read = certificate.reflected mirror ∧ certificate.mirrored.get mirror = index then
          cubeWeight chunk (2 ^ view.pointer.width index - 1 - value)
        else 0 := rfl

/-- **The constant of a read** in the M names. -/
theorem readConstant_eq (point : Fin view.logT → F128)
    (draws : Fin certificate.mirrorCount → F128) (read : Fin certificate.readCount) :
    certificate.readConstant point draws read =
      ∑ index, certificate.valueWeight point draws read index 0 := rfl

/-- **The weight of a stored indicator** in the M names. -/
theorem readWeight_eq (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128)
    (read : Fin certificate.readCount) (index : Fin certificate.digitCount)
    (entry : Fin (2 ^ view.pointer.width index - 1)) :
    certificate.readWeight point draws read index entry =
      certificate.valueWeight point draws read index (entry.val + 1) +
        certificate.valueWeight point draws read index 0 := rfl

/-- **A certificate read** in the M names. -/
theorem readTable_eq (data : O.Data) (point : Fin view.logT → F128)
    (draws : Fin certificate.mirrorCount → F128) (read : Fin certificate.readCount)
    (record : Fin (2 ^ view.logRecords)) :
    certificate.readTable data point draws read record =
      certificate.readConstant point draws read + ∑ index, ∑ entry,
        certificate.readWeight point draws read index entry *
          view.pointer.stored data record index entry := rfl

/-- **The certificate residual** in the M names. -/
theorem residual_eq (point : Fin view.logT → F128) (draws : Fin certificate.mirrorCount → F128) :
    certificate.residual point draws =
      (1 + MvPolynomial.X none) * MvPolynomial.X (some (Fin.last certificate.mirrorCount)) +
        ∑ mirror : Fin certificate.mirrored.length,
          let index := certificate.mirrored.get mirror
          MvPolynomial.C (certificate.coefficient draws index false) *
            (MvPolynomial.C (Protocol.mirrorTarget (certificate.chunkPoint point index)) +
              MvPolynomial.X (some (certificate.digit index)) *
                MvPolynomial.X (some (certificate.reflected mirror))) := rfl

end PointerCertificateView

/-- The direct digit product at the cycle point. Direct reads use no random coefficients. -/
def digitProduct (certificate : PointerCertificateView view) (data : O.Data)
    (cyclePoint : Fin view.logT → F128) (record : Fin (2 ^ view.logRecords)) : F128 :=
  ∏ digit, certificate.readTable data cyclePoint 0 (certificate.digit digit) record

/-- The partition of cycle coordinates makes the product the extension of the indicator,
even before establishing one-hotness. -/
def DigitsMatchPointer (certificate : PointerCertificateView view) (data : O.Data)
    (cyclePoint : Fin view.logT → F128) : Prop :=
  ∀ record : Fin (2 ^ view.logRecords), (record : ℕ) < view.live →
    digitProduct certificate data cyclePoint record =
      multilinearAt cyclePoint (view.pointerIndicator data record)

/-- Evaluate the certificate with the very same draws in the residual and the padding read. -/
def pointerResidual (certificate : PointerCertificateView view) (data : O.Data)
    (cyclePoint : Fin view.logT → F128) (mirror : Fin certificate.mirrorCount → F128)
    (record : Fin (2 ^ view.logRecords)) : F128 :=
  MvPolynomial.eval
    (fun read : Option (Fin certificate.readCount) => read.elim
      (if record.val < view.live then 1 else 0)
      fun index => certificate.readTable data cyclePoint mirror index record)
    (certificate.residual cyclePoint mirror)

/-- The certificate identities at one point, before the verifier batches them. -/
def PointerCertified (certificate : PointerCertificateView view) (data : O.Data)
    (cyclePoint : Fin view.logT → F128) : Prop :=
  ∀ mirror record, pointerResidual certificate data cyclePoint mirror record = 0

end BinaryJoltQed.Piop.Integer.Bridge
