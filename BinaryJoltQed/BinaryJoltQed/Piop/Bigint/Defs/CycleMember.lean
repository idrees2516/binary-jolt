import BinaryJoltQed.Piop.Bigint.Defs.GatherWeight
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# The cycle side of the Xbigint membership gathers

Rust registers two membership gathers for Xbigint, one on the `Advice` source and one on the
`Imm` source. Each holds one weight per class: the class's registered weight, scaled by its
gather coefficient. The gather's value is the sum over classes of the coefficient times the
claimed value.

The cycle member of the join reads these gathers. For each gather it takes one pushed weight
per class from the prover. Its terminal adds $\alpha$ times the sum of the group times the
source's native value at the common point.

The record member of each class takes the same pushed weights in its input claim
$\mu_A P_A + \mu_I P_I + \beta\, \mathrm{count}$. This file names the honest pushed weight of a
class, so `Proofs/CycleMember.lean` can show that both members read the same registered weight.

Rust items and their Lean names:

* `RegisteredBigint::register`, membership part: `MemberClass`, `adviceGather`, `immGather`.
* `RegisteredBigint::cycle_pairs`: `gatherTerm`, `MemberClass.pushedAt`.
* `RegisteredBigint::prepare`, the record input: `MemberClass.membershipAt`.

## Main definitions

* `ClassRecords`, `MemberClass`: one class's records, then with its registration draws.
* `MemberClass.adviceWeight`, `MemberClass.immWeight`: the weights that the gathers hold.
* `adviceGather`, `immGather`: the two membership gathers of the slot prefix.
* `MemberClass.pushedAt`: the honest pushed weight of a class at the common point.
* `MemberClass.membershipAt`: the registered part of the record member's sum.
* `gatherTerm`: the cycle member's term of one gather.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (Weight Route RecordTable)
open Router.Slots.Virtual (Product RoutedGather)
open Router.Cycles.Join (atBit)

/-- **The records of one Xbigint class**, fixed before the registration draws.

How to read the fields: `reduction` is the class's record reduction. `pointer` sends each
record to the cycle of its call. `code` is the class code that the `Imm` source must hold.

Why each field is there: the gather pushes each record's weight to its cycle, so it needs the
pointer. The `Imm` claim is the code times the live mass, so it needs the code.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure ClassRecords (O : OracleBundle) where
  /-- The class's record reduction. -/
  reduction : RecordReduction O
  /-- The cycle of each record's call. -/
  pointer : ℕ → ℕ
  /-- The class code, `PortCall::Bigint(flavour).advice_code()` as a field element. -/
  code : F128

/-- The record table of a class: its live records and the cycle of each. -/
def ClassRecords.table {O : OracleBundle} (c : ClassRecords O) : RecordTable :=
  ⟨c.reduction.logRecords, c.reduction.live, c.pointer⟩

/-- **One Xbigint class as the membership gathers see it**: its records and its registration
draws.

How to read it: `gather` holds the registration point $\tau$ and the two gather coefficients
$\gamma_A$, $\gamma_I$ of the class.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure MemberClass (O : OracleBundle) extends ClassRecords O where
  /-- The registration point and the two gather coefficients of the class. -/
  gather : GatherDraws reduction

namespace MemberClass

variable {O : OracleBundle} (k : MemberClass O)

/-- The record table of the class. -/
abbrev table : RecordTable :=
  k.toClassRecords.table

/-- **The weight of the class in the `Advice` gather**: $\gamma_A\, \omega_A$, the registered
`Advice` weight scaled by its gather coefficient.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def adviceWeight : Weight F128 :=
  fun record bit => k.gather.advice * k.reduction.adviceGatherWeight k.gather.tau record bit

/-- **The weight of the class in the `Imm` gather**: $\gamma_I\, \omega_I$, the registered
`Imm` weight scaled by its gather coefficient.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def immWeight : Weight F128 :=
  fun record bit => k.gather.imm * k.reduction.immGatherWeight k.gather.tau record bit

/-- **The share of the class in the `Advice` gather's value**: $\gamma_A\, \ell(\tau)$, for the
live mass $\ell$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def adviceValue : F128 :=
  k.gather.advice * k.reduction.registrationMass k.gather.tau

/-- **The share of the class in the `Imm` gather's value**: $\gamma_I\, c\, \ell(\tau)$, for
the class code $c$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def immValue : F128 :=
  k.gather.imm * (k.code * k.reduction.registrationMass k.gather.tau)

/-- **The trace product of a class in a membership gather**: the weight pushed to the cycles,
read against the gather's source table.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def product (weight : Weight F128) (source : O.Data → Weight F128) : Product O :=
  ⟨Route.trace, k.table, weight, source, .cycles⟩

/-- **The honest pushed weight** of a record weight at the word-bit point and the cycle point:
the extension of the pushed weight, read first at the word-bit point.

How to read it: this is the term `Join.Provider.honestOutputs` gives a trace product of the
class. The prover sends it as one entry of `BigintCycleValues::pushed`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def pushedAt (logT : ℕ) (bitPoint : Fin wordBits → F128) (cyclePoint : Fin logT → F128)
    (weight : Weight F128) : F128 :=
  multilinearAt cyclePoint (atBit logT bitPoint (k.table.push weight))

/-- **The registered part of the record member's sum**: each live record's registered weight at
the word-bit point, times the equality weight of its cycle at the cycle point.

How to read it: `draws.advice` and `draws.imm` are the pushed coefficients $\mu_A$, $\mu_I$
of the record phase. `Binary.RecordReduction.bitWeight` reads a weight at the word-bit point.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def membershipAt {logT : ℕ} (draws : ClassDraws k.reduction) (bitPoint : Fin wordBits → F128)
    (cyclePoint : Fin logT → F128) : F128 :=
  ∑ record ∈ Finset.range k.reduction.live, cubeWeight cyclePoint (k.pointer record) *
    Binary.RecordReduction.bitWeight (k.reduction.registeredWeight k.gather draws) bitPoint record

end MemberClass

variable {O : OracleBundle}

/-- **The `Advice` membership gather**: its value is $\sum_k \gamma_{A,k}\, \ell_k(\tau_k)$, and
it holds one trace product per class, against the `Advice` table.

How to read it: `classes` lists the classes in placement order. `advice` is the `Advice`
source table on the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def adviceGather (classes : List (MemberClass O)) (advice : O.Data → Weight F128) :
    RoutedGather O :=
  ⟨(classes.map MemberClass.adviceValue).sum,
    classes.map fun k => k.product k.adviceWeight advice⟩

/-- **The `Imm` membership gather**: its value is $\sum_k \gamma_{I,k}\, c_k\, \ell_k(\tau_k)$,
and it holds one trace product per class, against the `Imm` table.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def immGather (classes : List (MemberClass O)) (imm : O.Data → Weight F128) : RoutedGather O :=
  ⟨(classes.map MemberClass.immValue).sum, classes.map fun k => k.product k.immWeight imm⟩

/-- **The cycle member's term of one gather**: $\alpha$ times the sum of the gather's pushed
weights times the source's value at the common point.

How to read it: `pushed` is the gather's group of `BigintCycleValues::pushed`. `source` is the
native value of the gather's source at the word-bit point and the cycle point. Rust returns the
term as the pair $(\sum \mathrm{pushed}, \alpha \cdot \mathrm{source})$, and the gather
member's terminal adds the product of each pair.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs` -/
def gatherTerm (alpha : F128) (pushed : List F128) (source : F128) : F128 :=
  alpha * pushed.sum * source

end BinaryJoltQed.Piop.Bigint
