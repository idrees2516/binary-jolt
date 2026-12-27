import BinaryJoltQed.Piop.Bigint.Defs.Terminal
import BinaryJoltQed.Piop.Binary.Defs.SuccinctWeight

/-!
# The registered gather weight of an Xbigint class

The record member of a class weighs each live record by a sum of gather tensors. This file
says which tensors the verifier registers, so the membership weight is no longer a free input.

## What Rust registers

`RegisteredBigint::register` draws one registration point $\tau$ per class in the
`BigintRegistration` phase. For each class it builds two weights with `membership_weights`:
$\mathrm{eq}(\tau, i)\, \mathrm{eq}(0, b)$ for the `Advice` source and
$\mathrm{eq}(\tau, i)\, X^b$ for the `Imm` source. Here $i$ is a record and $b$ a word bit.
It pushes the claimed values $\ell(\tau)$ and $c\, \ell(\tau)$, for the live mass $\ell$ and the
class code $c$.

After the endpoint coefficients it draws, class by class, one coefficient $\gamma_A$ for
`Advice` and then one $\gamma_I$ for `Imm`. It scales each weight by its coefficient and appends
it to the source's gather.

`RegisteredBigint::prepare` then draws the pushed coefficients $\mu_A$, $\mu_I$ of the class. It
mixes the two registered weights into one weight $\mu_A \gamma_A \omega_A + \mu_I \gamma_I
\omega_I$. That weight is the record member's membership weight.

At the final point `bigint_terminal` reads each tensor's scalar at the cycle's word-bit point.
The `Advice` scalar is $\mu_A \gamma_A \prod_j (1 - r_j)$. The `Imm` scalar is $\mu_I \gamma_I
\prod_j (1 + r_j (1 + X^{2^j}))$, Rust's closed form of the packed word row.

Rust items and their Lean names:

* `RegisteredBigint::register`: `GatherDraws`, `RecordReduction.adviceGatherWeight`,
  `RecordReduction.immGatherWeight`.
* `RegisteredBigint::prepare`: `RecordReduction.registeredWeight`.
* `OmegaTensor::membership_factor`: `packingProduct`,
  `RecordReduction.registeredMembership`.

## Main definitions

* `GatherDraws`: the registration point and the two gather coefficients of one class.
* `packingProduct`: Rust's product form of the packed word row.
* `RecordReduction.adviceGatherWeight`, `RecordReduction.immGatherWeight`: the two registered
  weights over records and word bits.
* `RecordReduction.registeredWeight`: the two weights mixed by the pushed coefficients.
* `RecordReduction.registeredMembership`: the tensors that the terminal reads.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Bridge (rawField wordBits)
open VirtualOperands (Weight)
open Binary (bitZeroAt)

/-- **The draws that register one class's gather weights.**

How to read the fields: `tau` is the class's point from the `BigintRegistration` phase. Its
length is the class's record exponent. `advice` and `imm` are the class's two gather
coefficients $\gamma_A$ and $\gamma_I$, drawn in this order after the endpoint coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure GatherDraws {O : OracleBundle} (R : RecordReduction O) where
  /-- The registration point $\tau$ of the class. -/
  tau : Fin R.logRecords → F128
  /-- The gather coefficient $\gamma_A$ of the `Advice` weight. -/
  advice : F128
  /-- The gather coefficient $\gamma_I$ of the `Imm` weight. -/
  imm : F128

/-- **The packed word row in Rust's product form**: $\prod_j (1 + r_j (1 + X^{2^j}))$ over the
six coordinates of the word-bit point.

How to read it: `rawField (2 ^ 2 ^ j)` is the field element $X^{2^j}$. Over a field of
characteristic two this product is $\sum_b \mathrm{eq}(r, b) X^b$ (`packingProduct_eq`).
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::membership_factor` -/
def packingProduct (bitPoint : Fin wordBits → F128) : F128 :=
  ∏ coordinate : Fin wordBits,
    (1 + bitPoint coordinate * (1 + rawField (2 ^ 2 ^ coordinate.val)))

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The registered `Advice` weight**: $\mathrm{eq}(\tau, i)$ at bit 0 of each live record
$i$, and zero elsewhere.

Why the live cut: Rust's tensor covers the whole record space. The record member reads it only
through the live mass, so the dead records never count.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::scalar_window` -/
def adviceGatherWeight (tau : Fin R.logRecords → F128) : Weight F128 :=
  fun record bit => if record < R.live ∧ bit = 0 then cubeWeight tau record else 0

/-- **The registered `Imm` weight**: $\mathrm{eq}(\tau, i) X^b$ at word bit $b < 64$ of each
live record $i$, and zero elsewhere.

Why the live cut: as for `adviceGatherWeight`, the member reads only the live records.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::packed_word_window` -/
def immGatherWeight (tau : Fin R.logRecords → F128) : Weight F128 :=
  fun record bit =>
    if record < R.live ∧ bit < 64 then cubeWeight tau record * rawField (2 ^ bit) else 0

/-- **The registered weight of a class**: $\mu_A \gamma_A \omega_A + \mu_I \gamma_I \omega_I$,
the two registered weights mixed by the gather and pushed coefficients.

How to read it: `gather` holds $\tau$, $\gamma_A$ and $\gamma_I$. `draws.advice` and
`draws.imm` are the pushed coefficients $\mu_A$ and $\mu_I$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def registeredWeight (gather : GatherDraws R) (draws : ClassDraws R) : Weight F128 :=
  fun record bit =>
    draws.advice * gather.advice * R.adviceGatherWeight gather.tau record bit +
      draws.imm * gather.imm * R.immGatherWeight gather.tau record bit

/-- **The membership tensors that the record member reads**: the `Advice` tensor, then the
`Imm` tensor, both at $\tau$.

How to read it: each scalar is the pushed coefficient times the gather coefficient times the
bit factor at the word-bit point. The `Advice` factor is the bit-zero selector. The `Imm`
factor is Rust's product form of the packed word row.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::membership_factor`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def registeredMembership (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) : List (MembershipTensor R.logRecords) :=
  [⟨draws.advice * gather.advice * bitZeroAt bitPoint, gather.tau⟩,
    ⟨draws.imm * gather.imm * packingProduct bitPoint, gather.tau⟩]

/-- **The record weight with the registered tensors**: $\beta$ on each live record, plus the
registered weight read at the word-bit point.

How to read it: `Binary.RecordReduction.bitWeight` reads a weight over records and word bits
at the word-bit point, as $\sum_b \mathrm{eq}(r, b) W(i, b)$. `draws.coverage` is $\beta$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def registeredRecordWeight (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) (record : Fin (2 ^ R.logRecords)) : F128 :=
  (if record.val < R.live then draws.coverage else 0) +
    Binary.RecordReduction.bitWeight (R.registeredWeight gather draws) bitPoint record

end RecordReduction

end BinaryJoltQed.Piop.Bigint
