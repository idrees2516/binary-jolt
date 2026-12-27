import BinaryJoltQed.Piop.Bigint.Defs.Registration
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Defs.PointerRelation

/-!
# The record reduction of one Xbigint class

Each registered Xbigint class has a call pointer: for each record, the cycle of its call. The
pointer is committed as affine digit indicators, as the M table's pointer is. Its digits split
the $\log T$ cycle bits. Each digit stores one indicator per nonzero value. Digit zero is one
plus the sum of the stored indicators.

The record reduction reads the pointer at the cycle point $r_3$. It opens one value per digit
and one combined value for the mirrored digits and the padding read. The verifier turns each
opened value into a linear claim on the stored indicators at the member's final point $\rho$.

Rust items and their Lean names:

* `BigintClassPlacement`, `BigintPointer`: `RecordReduction`, with `capacity`, `live`,
  `pointer`.
* `BigintRecordReduction::record_log`: `RecordReduction.logRecords`.
* `PointerRelation::new`: the shared certificate `Integer.Bridge.PointerLayout` at `pointer`,
  named here `mirrored`, `readTable`, `residual`.
* `MirrorCertificate::constant`: `mirrorConstant`.
* `BigintRecordReduction::claim_count_for`: `outputCount`, one per digit plus one.
* `PhaseSite::BigintRecord` draws: `ClassDraws`.
* `bigint_claims_with`: `digitClaimValue`, `combinedWeight`, `combinedClaimValue`,
  `ReadClaimsHold`.
* `bigint_outputs`: `honestDigit`, `honestCombined`, `ReadsHold`.

## Main definitions

* `RecordReduction`: one class's capacity, live count and committed pointer.
* `ClassDraws`: the class's draws in the record phase.
* `RegisteredClass.recordReduction`: the record reduction of a registered class and a pointer.
* `MembershipTensor.registration`, `RecordReduction.registrationMass`: what the registration
  draw gives a class.
* `RecordReduction.readTable`, `residual`, `mirrorConstant`: the affine certificate reads.
* `RecordReduction.ReadClaimsHold`: the linear claims that the verifier forms.
* `RecordReduction.ReadsHold`: the opened values are the honest folded reads.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (PointerLayout)

/-- **The record reduction of one registered Xbigint class**: its capacity, its live count and
its committed call pointer.

How to read the fields: the record space has $2^m$ slots with $m = \lceil \log_2 B \rceil$ for
the capacity $B$. `pointer` stores the affine digits of each record's call cycle.

Why the premises: Rust's `check_capacity` rejects a zero capacity and more live records than
the capacity.
`crates/binary-jolt-verifier/src/bitz/bigint.rs::BigintClassPlacement`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::record_log`,
`crates/binary-jolt-arith/src/family/capacity.rs::check_capacity` -/
structure RecordReduction (O : OracleBundle) where
  /-- The trace exponent $\log T$. -/
  logT : ℕ
  /-- The capacity $B$ of the class. -/
  capacity : ℕ
  /-- The number of live records. -/
  live : ℕ
  /-- The capacity is positive. -/
  capacity_pos : 0 < capacity
  /-- The live records fit in the capacity. -/
  live_le : live ≤ capacity
  /-- The committed call pointer, over $\lceil \log_2 B \rceil$ record variables. -/
  pointer : PointerLayout O logT (Full.clog2 capacity)

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The record exponent** $m = \lceil \log_2 B \rceil$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::record_log` -/
abbrev logRecords : ℕ := Full.clog2 R.capacity

/-- The number of pointer digits. -/
abbrev digitCount : ℕ := R.pointer.digitCount

/-- **The digits that need a mirror**: `PointerLayout.mirrored` of the class pointer.
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def mirrored : List (Fin R.digitCount) := R.pointer.mirrored

/-- **The number of mirror coefficients**: a padding coefficient per digit and a mirror
coefficient per mirrored digit.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::affine_draws` -/
abbrev mirrorCount : ℕ := R.digitCount + R.mirrored.length

/-- The certificate's reads: the direct digits, the mirrored digits and the padding read. -/
abbrev certificateReadCount : ℕ := R.mirrorCount + 1

/-- The direct read of a digit: `PointerLayout.digit`. -/
def digit (index : Fin R.digitCount) : Fin R.certificateReadCount := R.pointer.digit index

/-- The mirrored read of the mirrored digit at position `index`: `PointerLayout.reflected`. -/
def reflected (index : Fin R.mirrored.length) : Fin R.certificateReadCount :=
  R.pointer.reflected index

/-- The padding read, the last certificate read: `PointerLayout.padding`. -/
def padding : Fin R.certificateReadCount := R.pointer.padding

/-- **A mirror coefficient by digit**, in Rust's draw order: `PointerLayout.coefficient`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def coefficient (draws : Fin R.mirrorCount → F128) (index : Fin R.digitCount)
    (isPadding : Bool) : F128 :=
  R.pointer.coefficient draws index isPadding

/-- The coordinates of the cycle point that a digit reads: `PointerLayout.chunkPoint`. -/
def chunkPoint (point : Fin R.logT → F128) (index : Fin R.digitCount) :
    Fin (R.pointer.width index) → F128 :=
  R.pointer.chunkPoint point index

/-- **The weight of a digit value in a read**, before digit zero is eliminated. The direct read
weighs value $v$ by $\mathrm{eq}(r_u, v)$. The mirrored read weighs it by
$\mathrm{eq}(r_u, 2^w - 1 - v)$. The padding read weighs every nonzero value by the padding
coefficient.

How to read it: this is `PointerLayout.valueWeight` of the class pointer, written in the class
names (`valueWeight_eq_pointer`). The packed-span proofs unfold it with `simp only`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables` -/
def valueWeight (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (read : Fin R.certificateReadCount) (index : Fin R.digitCount) (value : ℕ) : F128 :=
  let chunk := R.chunkPoint point index
  if read = R.padding then
    if value = 0 then 0 else R.coefficient draws index true
  else if read = R.digit index then cubeWeight chunk value
  else ∑ mirror : Fin R.mirrored.length,
    if read = R.reflected mirror ∧ R.mirrored.get mirror = index then
      cubeWeight chunk (2 ^ R.pointer.width index - 1 - value)
    else 0

/-- **The class weight is the shared weight**: both name the same formula. -/
theorem valueWeight_eq_pointer : R.valueWeight = R.pointer.valueWeight := rfl

/-- **The public constant of a read**: `PointerLayout.readConstant`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::constant` -/
def readConstant (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (read : Fin R.certificateReadCount) : F128 :=
  R.pointer.readConstant point draws read

/-- **The weight of a stored indicator in a read**: its value's weight plus the weight of the
eliminated zero value. This is `PointerLayout.readWeight` (`readWeight_eq_pointer`).
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def readWeight (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (read : Fin R.certificateReadCount) (index : Fin R.digitCount)
    (entry : Fin (2 ^ R.pointer.width index - 1)) : F128 :=
  R.valueWeight point draws read index (entry.val + 1) +
    R.valueWeight point draws read index 0

/-- **The class indicator weight is the shared weight.** -/
theorem readWeight_eq_pointer : R.readWeight = R.pointer.readWeight := rfl

/-- **A linear read of the stored indicators** of one record: $\sum_{u, v} w_{u,v} s_{u,v}$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::evaluate` -/
def linearRead (data : O.Data) (weight : ∀ index : Fin R.digitCount,
    Fin (2 ^ R.pointer.width index - 1) → F128) (record : Fin (2 ^ R.logRecords)) : F128 :=
  ∑ index, ∑ entry, weight index entry * R.pointer.stored data record index entry

/-- **A certificate read of one record**: its constant plus its linear read,
`PointerLayout.readTable`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::evaluate` -/
def readTable (data : O.Data) (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (read : Fin R.certificateReadCount) (record : Fin (2 ^ R.logRecords)) : F128 :=
  R.pointer.readTable data point draws read record

/-- **The certificate residual** as a polynomial in the reads and the live indicator `none`:
`PointerLayout.residual`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def residual (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128) :
    MvPolynomial (Option (Fin R.certificateReadCount)) F128 :=
  R.pointer.residual point draws

/-- **The mirror constant** $c = \sum_u \beta_u c_u$, the residual's constant term:
`PointerLayout.mirrorConstant`.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::constant` -/
def mirrorConstant (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128) : F128 :=
  R.pointer.mirrorConstant point draws

/-! ### Unfolding in the class names

Proofs about the class rewrite with these lemmas to see the shared formula in the class names.
Each holds by `rfl`. -/

/-- **A certificate read** is its constant plus its linear read. -/
theorem readTable_eq (data : O.Data) (point : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (read : Fin R.certificateReadCount)
    (record : Fin (2 ^ R.logRecords)) :
    R.readTable data point draws read record =
      R.readConstant point draws read + R.linearRead data (R.readWeight point draws read) record :=
  rfl

/-- **The certificate residual** in the class names. -/
theorem residual_eq (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128) :
    R.residual point draws =
      (1 + MvPolynomial.X none) * MvPolynomial.X (some R.padding) +
        ∑ mirror : Fin R.mirrored.length,
          let index := R.mirrored.get mirror
          MvPolynomial.C (R.coefficient draws index false) *
            (MvPolynomial.C (Protocol.mirrorTarget (R.chunkPoint point index)) +
              MvPolynomial.X (some (R.digit index)) *
                MvPolynomial.X (some (R.reflected mirror))) := rfl

/-- **The mirror constant** in the class names. -/
theorem mirrorConstant_eq (point : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128) :
    R.mirrorConstant point draws =
      ∑ mirror : Fin R.mirrored.length,
        R.coefficient draws (R.mirrored.get mirror) false *
          Protocol.mirrorTarget (R.chunkPoint point (R.mirrored.get mirror)) := rfl

/-- **The number of opened values**: one per digit and one combined value.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::claim_count_for` -/
abbrev outputCount : ℕ := R.digitCount + 1

end RecordReduction

/-- **The record reduction of a registered class**, rebound to its live count, with the given
committed pointer.

How to read it: the reduction takes the class's declared capacity, its flavour's live count and
`pointer`. Its record exponent is the class's, so a draw of the class's length is a point of it.
The types do not say which draw. Two classes of equal capacity have points of the same length.
The caller pairs each placed class with its own draw, in registration order.

Why the premises: a reduction needs a positive capacity and a live count within it. For a
registered class `capacity_pos_of_mem` and `live_le_capacity_of_mem` supply them.
`crates/binary-jolt-verifier/src/statement/bigint.rs::ClassShape::placed`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::bind_bigint_counts` -/
def RegisteredClass.recordReduction {O : OracleBundle} (c : RegisteredClass) (lives : Fin 10 → ℕ)
    (hPos : 0 < c.capacity) (hLive : c.live lives ≤ c.capacity) {logT : ℕ}
    (pointer : PointerLayout O logT c.logRecords) : RecordReduction O :=
  ⟨logT, c.capacity, c.live lives, hPos, hLive, pointer⟩

/-- **A gather weight on the class's records**: a scalar times the equality weight of a point
over the full record space.

How to read it: Rust keeps the scalar as a membership factor at the word-bit point. Lean takes
the scalar as given. Rust rejects any tensor that is not over the full record space.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
structure MembershipTensor (logRecords : ℕ) where
  /-- The scalar of the tensor. -/
  scalar : F128
  /-- The point of the tensor in the record space. -/
  point : Fin logRecords → F128

/-- **The registration tensor of a class**: scalar one at the point $\tau$ that the
`BigintRegistration` phase draws for the class.

How to read it: `tau` is an input of the caller, a point of the class's record exponent. The
caller passes the class's own draw. Rust pairs the placed classes with the draws in order.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def MembershipTensor.registration {logRecords : ℕ} (tau : Fin logRecords → F128) :
    MembershipTensor logRecords :=
  ⟨1, tau⟩

/-- **The registration mass of a class**: the live mass $\sum_{i < \mathit{live}}
\mathrm{eq}(\tau, i)$ at its registration draw $\tau$. Rust pushes it for the `Advice` source,
and the class code times it for the `Imm` source.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def RecordReduction.registrationMass {O : OracleBundle} (R : RecordReduction O)
    (tau : Fin R.logRecords → F128) : F128 :=
  Integer.Bridge.liveMass tau R.live

/-- **The draws of one class in the `BigintRecord` phase**, in Rust's order.

How to read the fields: `advice` and `imm` are the class's two coefficients of the shared
pushed group. Then the class draws its coverage coefficient $\beta$, its certificate point
$\tau$ and its mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare` -/
structure ClassDraws {O : OracleBundle} (R : RecordReduction O) where
  /-- The coefficient of the `Advice` pushed weight. -/
  advice : F128
  /-- The coefficient of the `Imm` pushed weight. -/
  imm : F128
  /-- The coverage coefficient $\beta$. -/
  coverage : F128
  /-- The certificate point $\tau$. -/
  tau : Fin R.logRecords → F128
  /-- The mirror and padding coefficients. -/
  mirror : Fin R.mirrorCount → F128

/-! ## The opened values and their claims -/

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- The opened value of a digit: the first values are the digits, in digit order.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::split_bigint` -/
def openedDigit (values : Fin R.outputCount → F128) (index : Fin R.digitCount) : F128 :=
  values (Fin.castSucc index)

/-- The opened combined value $J$, the last value.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::split_bigint` -/
def openedCombined (values : Fin R.outputCount → F128) : F128 :=
  values (Fin.last R.digitCount)

/-- **The mass of the dead record slots** at the point $\rho$: $1 + \ell(\rho)$. In
characteristic two this is the mass of the slots from the live count on.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def deadMass (point : Fin R.logRecords → F128) : F128 :=
  1 + Integer.Bridge.liveMass point R.live

/-- **A tensor claim on the stored indicators holds**: the linear read's extension at $\rho$ is
the claimed value.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
def TensorClaimHolds (data : O.Data) (point : Fin R.logRecords → F128)
    (weight : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128)
    (value : F128) : Prop :=
  multilinearAt point (R.linearRead data weight) = value

/-- **The value of a digit's claim**: the opened digit plus its read's constant.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def digitClaimValue (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (values : Fin R.outputCount → F128) (index : Fin R.digitCount) : F128 :=
  R.openedDigit values index + R.readConstant cycle draws (R.digit index)

/-- **The weights of the combined claim**: the dead mass times the padding weights, plus
$\beta_u D_u$ times the mirror weights of each mirrored digit $u$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def combinedWeight (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128 :=
  fun index entry => R.deadMass point * R.readWeight cycle draws R.padding index entry +
    ∑ mirror : Fin R.mirrored.length,
      R.coefficient draws (R.mirrored.get mirror) false *
        R.openedDigit values (R.mirrored.get mirror) *
          R.readWeight cycle draws (R.reflected mirror) index entry

/-- **The value of the combined claim**: $J + (1 + \ell(\rho)) k_P + \sum_u \beta_u D_u k_u$,
for the constants $k_P$ of the padding read and $k_u$ of the mirror reads.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def combinedClaimValue (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) : F128 :=
  R.openedCombined values + R.deadMass point * R.readConstant cycle draws R.padding +
    ∑ mirror : Fin R.mirrored.length,
      R.coefficient draws (R.mirrored.get mirror) false *
        R.openedDigit values (R.mirrored.get mirror) *
          R.readConstant cycle draws (R.reflected mirror)

/-- **The claims that the verifier forms from the opened values**: one per digit, then the
combined claim.

How to read it: `cycle` is $r_3$, `draws` are the mirror coefficients, `point` is the member's
final point $\rho$ and `values` are the opened values. Lean states each claim on the logical
record table. Rust splits it over the packed rank spans.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def ReadClaimsHold (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) : Prop :=
  (∀ index, R.TensorClaimHolds data point (R.readWeight cycle draws (R.digit index))
    (R.digitClaimValue cycle draws values index)) ∧
  R.TensorClaimHolds data point (R.combinedWeight cycle draws point values)
    (R.combinedClaimValue cycle draws point values)

/-- **The honest value of a digit**: its direct read's extension at $\rho$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
def honestDigit (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (index : Fin R.digitCount) : F128 :=
  multilinearAt point (R.readTable data cycle draws (R.digit index))

/-- **The folded residual**: the certificate residual at the reads' extensions and the live
mass at $\rho$.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerRelation::residual` -/
def foldedResidual (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) : F128 :=
  MvPolynomial.eval
    (fun read : Option (Fin R.certificateReadCount) => read.elim
      (Integer.Bridge.liveMass point R.live)
      fun k => multilinearAt point (R.readTable data cycle draws k))
    (R.residual cycle draws)

/-- **The honest combined value**: the folded residual plus the mirror constant.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
def honestCombined (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) : F128 :=
  R.foldedResidual data cycle draws point + R.mirrorConstant cycle draws

/-- **The opened values are the honest ones**: each digit is its direct read's extension, and
the combined value is the folded residual plus the mirror constant.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
def ReadsHold (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) : Prop :=
  (∀ index, R.openedDigit values index = R.honestDigit data cycle draws point index) ∧
  R.openedCombined values = R.honestCombined data cycle draws point

end RecordReduction

end BinaryJoltQed.Piop.Bigint
