import BinaryJoltQed.Piop.Bigint.Defs.Records

/-!
# The terminal claim of an Xbigint record member

The record member of one class proves, over the $m$ record variables,
$$\sum_i w(i) \prod_u D_u(i) + \mathrm{eq}(\tau, i)\, \mathrm{res}(i)
  = \mu_A P_A + \mu_I P_I + \beta\, \mathrm{count}.$$
Here $w(i)$ is the membership weight of a live record plus $\beta$, $D_u$ are the direct digit
reads at $r_3$ and $\mathrm{res}$ is the certificate residual. The right side is what the cycle
stage hands over: the `Advice` and `Imm` pushed weights and the class's coverage count. The
coverage counts of all classes also join the advice coverage equation of the ports.

At the final point $\rho$ the verifier computes $w(\rho) \prod_u D_u + \mathrm{eq}(\tau, \rho)
(c + J)$ from the opened values, for the mirror constant $c$.

Rust items and their Lean names:

* `BigintRecordReduction::terminal`, `bigint_terminal`: `terminal`, `terminalClaim`.
* `prefix_mass`, `weighted_prefix_mass`: `liveMass`, `weightedPrefixMass`.
* `BigintRecordReduction`, `planned_degrees`: `member`, `shape`.
* `RegisteredBigint::prepare`: `inputClaim`.
* `BigintCycleValues::class_counts`: `classCounts`.

## Main definitions

* `RecordReduction.terminalClaim`, `RecordReduction.terminal`: the expected final claim.
* `RecordReduction.membershipWeight`, `RecordReduction.weightTable`: the weight $w$.
* `RecordReduction.summand`, `RecordReduction.member`: the record member.
* `RecordReduction.inputClaim`, `classCounts`: what the bridge hands to the member and to
  the ports.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (tableExtension liveMass liveMask boundedPolynomial
  degreeOf_boundedPolynomial_le)

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The weighted digit product** $w \prod_u D_u$. Rust folds the opened digits into $w$ from
the left. The field is commutative, so the order does not matter.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def digitProduct (values : Fin R.outputCount → F128) (weight : F128) : F128 :=
  weight * ∏ index, R.openedDigit values index

/-- **The terminal claim** $w \prod_u D_u + e\,(c + J)$, for a weight $w$, an equality factor
$e$ and a mirror constant $c$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def terminalClaim (values : Fin R.outputCount → F128) (weight equality constant : F128) : F128 :=
  R.digitProduct values weight + equality * (constant + R.openedCombined values)

/-- **The weighted live mass** $\sum_{i < \mathit{live}} \mathrm{eq}(a, i)\, \mathrm{eq}(b, i)$.
Rust computes it by a recursion over the high coordinate.
`crates/binary-jolt-verifier/src/bitz/bridge/weights/tiles.rs::weighted_prefix_mass` -/
def weightedPrefixMass (a b : Fin R.logRecords → F128) : F128 :=
  ∑ record ∈ Finset.range R.live, cubeWeight a record * cubeWeight b record

/-- **The membership weight at the point $\rho$**: $\beta\, \ell(\rho)$ plus, for each gather
tensor, its scalar times its weighted live mass.

How to read it: `membership` lists the class's gather tensors, each already scaled by its pushed
coefficient. Rust rejects tensors that are not over the full record space.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def membershipWeight (draws : ClassDraws R) (membership : List (MembershipTensor R.logRecords))
    (point : Fin R.logRecords → F128) : F128 :=
  draws.coverage * liveMass point R.live +
    (membership.map fun t => t.scalar * R.weightedPrefixMass t.point point).sum

/-- **The weight of one record**: $\beta$ plus the gather tensors' weights on a live record, and
zero on a dead record. -/
def weightTable (draws : ClassDraws R) (membership : List (MembershipTensor R.logRecords))
    (record : Fin (2 ^ R.logRecords)) : F128 :=
  if record.val < R.live then
    draws.coverage + (membership.map fun t => t.scalar * cubeWeight t.point record).sum
  else 0

/-- **The expected final claim of the record member**, as Rust computes it from the opened
values at $\rho$.
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
def terminal (cycle : Fin R.logT → F128) (draws : ClassDraws R)
    (membership : List (MembershipTensor R.logRecords)) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) : F128 :=
  R.terminalClaim values (R.membershipWeight draws membership point)
    (Integer.Records.pointEq draws.tau point) (R.mirrorConstant cycle draws.mirror)

/-- **The summand of the record member**: $w(X) \prod_u D_u(X) + \mathrm{eq}(\tau, X)\,
\mathrm{res}(X)$, with the live mask in the residual.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
def summand (cycle : Fin R.logT → F128) (draws : ClassDraws R)
    (membership : List (MembershipTensor R.logRecords)) (data : O.Data) :
    MvPolynomial (Fin R.logRecords) F128 :=
  tableExtension (R.weightTable draws membership) *
      ∏ index, tableExtension (R.readTable data cycle draws.mirror (R.digit index)) +
    tableExtension (fun record => cubeWeight draws.tau record) *
      MvPolynomial.aeval
        (fun read : Option (Fin R.certificateReadCount) => read.elim
          (liveMask R.logRecords R.live)
          fun k => tableExtension (R.readTable data cycle draws.mirror k))
        (R.residual cycle draws.mirror)

/-- **The degree of the record member** in every round: $\max(d + 1, 3)$ for $d$ digits.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::degrees_for` -/
def degree : ℕ := max (R.digitCount + 1) 3

/-- **The shape of the record member**: $m$ rounds of degree $\max(d + 1, 3)$, one output per
digit plus the combined output, and no deferral.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::degrees` -/
def shape : MemberShape where
  windowLength := R.logRecords
  degrees := fun _ => R.degree
  degrees_pos := fun _ => lt_of_lt_of_le (by decide : 0 < 3) (le_max_right _ _)
  outputCount := R.outputCount
  defers := false

/-- **The honest opened values** at $\rho$: the digits' extensions, then the folded residual
plus the mirror constant.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
def honestValues (data : O.Data) (cycle : Fin R.logT → F128) (mirror : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) : Fin R.outputCount → F128 :=
  Fin.lastCases (R.honestCombined data cycle mirror point)
    fun index => R.honestDigit data cycle mirror point index

/-- **The record member of `memory.bytecode`** for one class. Its terminal is `terminal`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
def member (cycle : Fin R.logT → F128) (draws : ClassDraws R)
    (membership : List (MembershipTensor R.logRecords)) : HostedMember O R.shape where
  summand data := boundedPolynomial R.degree (R.summand cycle draws membership data)
  degreeOf_summand_le data round :=
    degreeOf_boundedPolynomial_le _ (R.summand cycle draws membership data) round
  outputs data point := R.honestValues data cycle draws.mirror point
  expectedFinalClaim host :=
    R.terminal cycle draws membership host.windowPoint host.ownOutputs

/-- **The input claim of the record member**: $\mu_A P_A + \mu_I P_I + \beta\, \mathrm{count}$,
from the class's pushed weights and its coverage count.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def inputClaim (draws : ClassDraws R) (pushedAdvice pushedImm count : F128) : F128 :=
  draws.advice * pushedAdvice + draws.imm * pushedImm + draws.coverage * count

end RecordReduction

/-! ## Standalone soundness and completeness -/

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The certificate holds at the cycle point** $r_3$: for every mirror draw, every record's
residual vanishes, with the live indicator for the live mask.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def PointerCertified (data : O.Data) (cycle : Fin R.logT → F128) : Prop :=
  ∀ (mirror : Fin R.mirrorCount → F128) (record : Fin (2 ^ R.logRecords)),
    MvPolynomial.eval
      (fun read : Option (Fin R.certificateReadCount) => read.elim
        (if record.val < R.live then 1 else 0)
        fun k => R.readTable data cycle mirror k record)
      (R.residual cycle mirror) = 0

/-- **The certificate error** $2 \log T / q$ with $q = 2^{128}$. A digit and its mirror give a
residual of degree at most two in each cycle coordinate. -/
def certificateError : ℚ := 2 * R.logT / 2 ^ 128

/-- **Completeness of the certificate**: a one-hot pointer, zero on dead records, passes the
certificate at every cycle point. `certificateComplete` proves it. -/
def CertificateComplete : Prop :=
  ∀ data cycle, R.pointer.OneHot R.live data → R.PointerCertified data cycle

/-- **Soundness of the certificate**: if the pointer is not one-hot, at most a
`certificateError` fraction of the cycle points pass the certificate. `certificateSound`
proves it. -/
def CertificateSound : Prop :=
  ∀ data, ¬ R.pointer.OneHot R.live data →
    (({cycle | R.PointerCertified data cycle} : Set (Fin R.logT → F128)).ncard : ℚ) ≤
      R.certificateError * (2 ^ 128 : ℚ) ^ R.logT

/-- **The record relation is the live arithmetic predicate of one class**: every live record
fits the widths of its views and satisfies the class's rank-one equations over $\mathbb{Z}$.

How to read it: `records i` holds the view values of record `i`. The views depend on the
operation (`viewKinds`). `MULMOD` has five views: $A$, $B$, $C$, the slack and the quotient.
`INVMOD` has four views: $B$, $C$, the slack and the quotient. Its field `a` is no view, so the
relation ignores it. Records at index `live` or above are dead and unconstrained.

What it leaves out: the relation takes the values as given. Recovering them is a separate
obligation. Record `i`'s values must be read from the ports at the call that its pointer names.
A one-hot pointer determines one cycle per live record, and nothing more. It does not say the
cycle holds a call of the class, or that two records name different calls. Call membership,
coverage and the recovery of the port values are the bridge's obligations. None is proved here.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` -/
def RecordRelation (call : Ext.Bigint.Call) (records : Fin (2 ^ R.logRecords) → RecordValues) :
    Prop :=
  ∀ record : Fin (2 ^ R.logRecords), record.val < R.live →
    Fits call (records record) ∧ EquationsHold call (records record)

end RecordReduction

/-- **The bridge's term of the advice coverage equation**: the sum of the coverage counts of the
classes, all of which are in port mode.
`bigint/link.rs::BigintCycleValues::class_counts` -/
def classCounts (coverage : List F128) : F128 := coverage.sum

end BinaryJoltQed.Piop.Bigint
