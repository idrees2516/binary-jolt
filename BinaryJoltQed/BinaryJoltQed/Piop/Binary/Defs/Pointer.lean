import BinaryJoltQed.Piop.Hosted.Defs.Summand
import BinaryJoltQed.Piop.Integer.Defs.Multilinear
import BinaryJoltQed.Piop.Integer.Records.Defs.Layout
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The binary record pointer: stored digits and the mirror certificate

Each binary record names a cycle $p_i < 2^{\log T}$. The prover does not commit $p_i$ as a
number. It splits the cycle bits into digits, low digit first, and commits one indicator row per
digit. A digit of width $w$ has $2^w$ values, and the prover stores all $2^w$ indicators, value
zero included.

This is Rust's balanced layout, `PointerLayout::balanced`, which stores digit zero
(`DigitZero::Stored`). The epoch-1 verifier picks the binary pointer among these layouts
(`PointerLayout::balanced_for_trace`). Rust's affine layout, `PointerLayout::affine`, omits
digit zero. It is not used for the binary pointer at epoch 1.

The verifier reads the digits at a cycle point $r$ of $\log T$ coordinates. The direct read of a
digit evaluates its indicator table at the digit's coordinates of $r$. For one-hot digits the
product of the direct reads is $\mathrm{eq}(r, p_i)$, the pointer factor of the record.

The mirror certificate checks that the digits are one-hot. For every digit, one-bit digits
included, it also reads the indicator table at the reflected value, and checks
$D \cdot \bar D = \prod_h r_h (1 + r_h)$. The padding read is $\sum_u \beta''_u (1 + s_{u,0})$,
with $s_{u,0}$ the stored indicator of value zero. It must vanish on every record past the live
prefix, so a dead record names cycle zero.

The binary records and the M table share this Rust code: `PointerFactor::one_slot`,
`MirrorCertificate::new`, `AuxRead::digit` and `MirrorCertificate::residual`. The binary pointer
drops the three flag columns, so its stored indicators start at column zero.

## Main definitions

* `DigitLayout`: the digit widths of the pointer.
* `DigitLayout.chunkPoint`, `DigitLayout.digitOf`, `DigitLayout.mirrored`: the digit coordinates,
  the digits of a cycle and the digits that carry a mirror.
* `DigitLayout.mirrorDrawCount`, `DigitLayout.mirrorOf`, `DigitLayout.paddingOf`: the mirror
  coefficients and their draw order.
* `storedRead`: a linear read of a digit's stored indicator table.
* `DigitPointer`: the committed indicators, with `directRead`, `mirroredRead`, `paddingRead`,
  `digitProduct` and `residual`.
* `DigitPointer.Encodes`: the digits are one-hot and name the given cycles.
* `DigitPointer.Certified`: the certificate residual vanishes at a point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)

/-! ## The digit layout -/

/-- **The digit layout of the record pointer**: the widths of the digits, low digit first.

The widths partition the $\log T$ cycle bits (`covers`). Rust admits between
$\lceil \log T / 5 \rceil$ and twelve digits; the model needs only the partition.
`binary/descriptor.rs::PointerLayout::balanced_for_trace` -/
structure DigitLayout (logT : ℕ) where
  /-- The number of digits. -/
  digitCount : ℕ
  /-- The number of cycle bits of each digit, low digit first. -/
  width : Fin digitCount → ℕ
  /-- No digit is empty. -/
  width_pos : ∀ digit, 0 < width digit
  /-- Every cycle bit belongs to exactly one digit. -/
  covers : ∑ digit, width digit = logT

namespace DigitLayout

variable {logT : ℕ} (layout : DigitLayout logT)

/-- **The first cycle bit of a digit**: the sum of the earlier widths. -/
def start (digit : Fin layout.digitCount) : ℕ :=
  ∑ earlier ∈ Finset.Iio digit, layout.width earlier

/-- **The coordinates of a digit** in a point of $\log T$ coordinates.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerChunk` (its `bits`
field) -/
def chunkPoint (point : Fin logT → F128) (digit : Fin layout.digitCount) :
    Fin (layout.width digit) → F128 :=
  Integer.Records.subPoint point (layout.start digit) (layout.width digit)

/-- **The value of digit `digit` of a cycle**: its bits from `start digit` on. -/
def digitOf (cycle : ℕ) (digit : Fin layout.digitCount) : ℕ :=
  (cycle / 2 ^ layout.start digit) % 2 ^ layout.width digit

/-- **The digits that carry a mirror**, in digit order: every digit. A stored digit needs a
mirror even at width one, since its two stored indicators could both be one.
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def mirrored : List (Fin layout.digitCount) :=
  List.finRange layout.digitCount

/-- **The number of mirror coefficients** that the verifier draws: two per digit, a mirror
coefficient and then a padding coefficient.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws` -/
def mirrorDrawCount : ℕ :=
  2 * layout.digitCount

/-- Entry `position` of a vector, and zero past its end. -/
def drawAt {n : ℕ} (draws : Fin n → F128) (position : ℕ) : F128 :=
  if h : position < n then draws ⟨position, h⟩ else 0

/-- **The mirror coefficient $\beta_u$ of a digit**: draw $2u$, the first of the digit's two.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def mirrorOf (draws : Fin layout.mirrorDrawCount → F128) (digit : Fin layout.digitCount) : F128 :=
  drawAt draws (2 * digit.val)

/-- **The padding coefficient $\beta''_u$ of a digit**: draw $2u + 1$, the second of the
digit's two.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def paddingOf (draws : Fin layout.mirrorDrawCount → F128) (digit : Fin layout.digitCount) : F128 :=
  drawAt draws (2 * digit.val + 1)

end DigitLayout

/-! ## Stored reads -/

/-- **A read of one stored digit**: $\sum_v c_v s_v$, where `coefficient v` weighs digit value
$v$ and `stored v` is its stored indicator.

How to read it: a stored digit has no public constant, and value zero has its own column.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def storedRead {width : ℕ} (coefficient : ℕ → F128) (stored : Fin (2 ^ width) → F128) : F128 :=
  ∑ value, coefficient value.val * stored value

/-! ## The committed indicators -/

variable {O : OracleBundle}

/-- **The committed pointer of a record table.**

How to read it: `stored data i u v` is the stored indicator of value $v$ of digit $u$ of
record $i$. The entries are field elements. The certificate does not need them to be bits.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::BinaryRecordShape` -/
structure DigitPointer (O : OracleBundle) (logT : ℕ) where
  /-- The digit layout. -/
  layout : DigitLayout logT
  /-- The stored indicators, indexed by record, digit and value. -/
  stored : O.Data → ℕ → (digit : Fin layout.digitCount) → Fin (2 ^ layout.width digit) → F128

namespace DigitPointer

variable {logT : ℕ} (pointer : DigitPointer O logT)

/-- **The direct read of a digit** at a cycle point $r$: the indicator table of the digit at
the digit's coordinates of $r$.
`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactor::one_slot` -/
def directRead (data : O.Data) (point : Fin logT → F128) (digit : Fin pointer.layout.digitCount)
    (record : ℕ) : F128 :=
  storedRead (cubeWeight (pointer.layout.chunkPoint point digit))
    (pointer.stored data record digit)

/-- **The mirrored read of a digit**: the indicator table at the reflected value. Value $v$ is
weighed by $\mathrm{eq}(r_u, v \oplus (2^w - 1))$. For $v < 2^w$ the reflected value is
$2^w - 1 - v$, as the integer bridge writes it (`xor_two_pow_sub_one`).
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables` -/
def mirroredRead (data : O.Data) (point : Fin logT → F128) (digit : Fin pointer.layout.digitCount)
    (record : ℕ) : F128 :=
  storedRead (fun value => cubeWeight (pointer.layout.chunkPoint point digit)
      (value ^^^ (2 ^ pointer.layout.width digit - 1)))
    (pointer.stored data record digit)

/-- **The padding read** $G(i) = \sum_u \beta''_u (1 + s_{i,u,0})$, with $s_{i,u,0}$ the stored
indicator of value zero. It vanishes when every digit of record $i$ is zero.

How to read it: Rust adds $\beta''_u$ to the public constant and to the weight of the zero
column of digit $u$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding` -/
def paddingRead (data : O.Data) (padding : Fin pointer.layout.digitCount → F128) (record : ℕ) :
    F128 :=
  ∑ digit, padding digit * (1 + pointer.stored data record digit ⟨0, Nat.two_pow_pos _⟩)

/-- **The pointer factor** of a record at a cycle point: the product of its direct reads. For
one-hot digits it is $\mathrm{eq}(r, p_i)$.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
def digitProduct (data : O.Data) (point : Fin logT → F128) (record : ℕ) : F128 :=
  ∏ digit, pointer.directRead data point digit record

/-- **The certificate residual** of a record, without its equality factor:
$\sum_u \beta_u \bigl(c_u + D_u \bar D_u\bigr) + (1 + \ell_i) G(i)$, with
$c_u = \prod_h r_{u,h}(1 + r_{u,h})$ and $\ell_i$ the live indicator.

How to read it: `mirror` and `padding` give $\beta_u$ and $\beta''_u$. The sum runs over the
positions of the mirrored digits, in digit order, which is the order of their reads.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def residual (data : O.Data) (point : Fin logT → F128)
    (mirror padding : Fin pointer.layout.digitCount → F128) (live : F128) (record : ℕ) : F128 :=
  ∑ position : Fin pointer.layout.mirrored.length,
      mirror (pointer.layout.mirrored.get position) *
        (Protocol.mirrorTarget
            (pointer.layout.chunkPoint point (pointer.layout.mirrored.get position)) +
          pointer.directRead data point (pointer.layout.mirrored.get position) record *
            pointer.mirroredRead data point (pointer.layout.mirrored.get position) record) +
    (1 + live) * pointer.paddingRead data padding record

/-- **The certificate holds at a cycle point** for the first $2^m$ records: the residual
vanishes for every vector of mirror draws.

How to read it: `live` is the live prefix. A record past it has live indicator zero, so its
padding read must vanish as well. -/
def Certified (data : O.Data) (point : Fin logT → F128) (logRecords live : ℕ) : Prop :=
  ∀ (draws : Fin pointer.layout.mirrorDrawCount → F128) (record : Fin (2 ^ logRecords)),
    pointer.residual data point (pointer.layout.mirrorOf draws) (pointer.layout.paddingOf draws)
      (if record.val < live then 1 else 0) record = 0

/-- **The digits name the given cycles**: for each of the first $2^m$ records, every digit is
one-hot, it selects the digit of `cycle i`, and `cycle i` lies inside the trace.

How to read it: the stored indicator of value $v$ is one exactly when $v$ is the digit. The
caller sets `cycle i` to zero for a dead record, which the padding read requires. -/
def Encodes (data : O.Data) (logRecords : ℕ) (cycle : ℕ → ℕ) : Prop :=
  ∀ record < 2 ^ logRecords, cycle record < 2 ^ logT ∧
    ∀ digit value, pointer.stored data record digit value =
      if value.val = pointer.layout.digitOf (cycle record) digit then 1 else 0

end DigitPointer

end BinaryJoltQed.Piop.Binary
