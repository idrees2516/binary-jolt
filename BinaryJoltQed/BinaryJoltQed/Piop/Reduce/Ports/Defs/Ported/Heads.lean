import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Formula

/-!
# The access and write members of a ported family

Both members run over the lane cube then the records. Each term multiplies some columns by a
cycle prefix $\Phi$ and the head $H_\pi = \sum_t \prod_k H_{\pi,t,k}$ of the port's address.

* `PortAccess_P`: $\sum_{(f,\pi)\ \text{used}} \gamma_{0,P}\,\omega_{{\rm In},\pi}
  [\ell < n_{f,\pi}]\, s_f\, \Phi_{r_4} H_\pi$, target $RA_P(a_{\rm ram}, r_4)$. Rust leaves out
  the mask when $n_{f,\pi} = 2^\nu$, and so does this file.
* `PortWrite_P` without the residual: $\sum_{(f,\pi)\ \text{routed}} s_f W_{f,\pi}
  (\Phi_{r_5} + \mu\,\Phi_{r_4}) H_\pi$, the $\mu$ term for a protected writer only. The
  target is $WA_P(a_{\rm ram}, b, r_5) + \mu\, WA_P(a_{\rm ram}, b, r_4)$.

Here $W_{f,\pi} = [\ell < n_{f,\pi}]\,\Delta_\pi$ is the committed word form of the increment.
A ported port has one increment form exactly when it has an output view, so a write term exists
exactly for a routed port.

## Main definitions

* `PortedDescriptor.GridRead`, `gridColumnOf`, `gridValue`: the committed columns of the grid.
* `accessFormula`, `accessMember`, `accessTarget`: the access member.
* `writeFormula`, `writeMember`, `writeTarget`: the write member without the residual term.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)

variable {O : OracleBundle} {S : Type}

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The committed columns that the access and write members read**: the selectors, the
increment word forms, the cycle digits at each endpoint and the head factors. -/
inductive GridRead : Type where
  /-- The selector $s_f$. -/
  | selector (f : Fin descriptor.flavours)
  /-- The word form $W_{f,\pi} = [\ell < n_{f,\pi}]\,\Delta_\pi$. -/
  | word (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
  /-- A digit of the cycle pointer at an endpoint. -/
  | cycle (point : CycleEndpoint) (chunk : Fin descriptor.cycleChunks)
  /-- Factor `factor` of product `term` of the head $H_\pi$. -/
  | head (π : Fin descriptor.ports) (term : Fin (descriptor.headTerms π))
      (factor : Fin (descriptor.headFactors π term))

/-- **The polynomial of a grid column**: the extension of its table over lanes then records.
A selector and a cycle digit are the same on every lane. -/
def gridColumnOf (data : O.Data) :
    descriptor.GridRead → MvPolynomial (Fin (descriptor.laneBits + descriptor.recordBits)) F128
  | .selector f => gridColumn (descriptor.selectorTable data f)
  | .word f π => gridColumn (laneMask (descriptor.words f π) (descriptor.increment data π))
  | .cycle point chunk => gridColumn fun _ record => descriptor.cycle data point chunk record
  | .head π term factor => gridColumn (descriptor.head data π term factor)

/-- **The terminal's value of a grid column**, read from the family's endpoint. -/
def gridValue (endpoint : PortedEnd) : descriptor.GridRead → F128
  | .selector f => descriptor.selectorValue endpoint f
  | .word f π => descriptor.wordValue endpoint f π
  | .cycle point chunk => descriptor.cycleValue endpoint point chunk
  | .head π term factor => descriptor.headValue endpoint π term factor

/-- The variables of the grid window, for the formulas below. -/
abbrev GridFormula : Type :=
  MvPolynomial (descriptor.GridRead ⊕ Fin (descriptor.laneBits + descriptor.recordBits)) F128

/-- **The cycle prefix $\Phi_r$**: the product of the cycle digits at endpoint `point`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::cycle_prefix` -/
def cyclePrefix (point : CycleEndpoint) : descriptor.GridFormula :=
  ∏ chunk, readVariable (.cycle point chunk)

/-- **The head $H_\pi$**: the sum of the products of its factors.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::head_terms` -/
def headSum (π : Fin descriptor.ports) : descriptor.GridFormula :=
  ∑ term, ∏ factor, readVariable (.head π term factor)

/-- **The public mask $[\ell < n]$**, left out when it is one on every lane, as Rust does.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_access` -/
def maskFactor (words : ℕ) : descriptor.GridFormula :=
  if words < 2 ^ descriptor.laneBits then
    publicFactor (gridColumn (laneMask (lanes := descriptor.laneBits)
      (records := descriptor.recordBits) words fun _ _ => 1))
  else 1

/-- **The access formula**: $\sum_{(f,\pi)} \gamma_{0,P}\,\omega_{{\rm In},\pi}
[\ell < n_{f,\pi}]\, s_f\,\Phi_{r_4} H_\pi$ over the used ports of each flavour.

How to read it. A port is used when $n_{f,\pi} > 0$. The weight $\omega_{{\rm In},\pi}$ is
public: the verifier evaluates it itself.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_access` -/
def accessFormula (statement : S) : descriptor.GridFormula :=
  ∑ f, ∑ π, if 0 < descriptor.words f π then
    C (descriptor.virtualFold statement) *
      publicFactor (gridColumn (descriptor.inWeight statement π)) *
      descriptor.maskFactor (descriptor.words f π) * readVariable (.selector f) *
      descriptor.cyclePrefix .read * descriptor.headSum π
  else 0

/-- **The write formula without the residual term**: $\sum_{(f,\pi)} s_f W_{f,\pi}
(\Phi_{r_5} + \mu\,\Phi_{r_4}) H_\pi$ over the routed ports, with $\mu$ read from the draws.

How to read it. The $\mu$ term is present only for a protected writer. A ported port has one
increment form when it has an output view, and none otherwise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::increment_forms` -/
def writeFormula (slice : descriptor.Draws) : descriptor.GridFormula :=
  ∑ f, ∑ π, if descriptor.routes f π then
    readVariable (.selector f) * readVariable (.word f π) *
      (descriptor.cyclePrefix .value +
        if descriptor.protects then
          C (slice descriptor.muIndex) * descriptor.cyclePrefix .read
        else 0) *
      descriptor.headSum π
  else 0

/-- **The access summand fits the access degrees**: a law of the descriptor.

The host needs a degree bound for every round. Rust computes it from the factors' scopes. -/
def AccessFits : Prop :=
  ∀ statement data round, (formulaPolynomial (descriptor.gridColumnOf data)
    (descriptor.accessFormula statement)).degreeOf round ≤ descriptor.accessDegrees round

/-- **The write summand fits the write degrees**, for every value of $\mu$: a law of the
descriptor. -/
def WriteFits : Prop :=
  ∀ slice data round, (formulaPolynomial (descriptor.gridColumnOf data)
    (descriptor.writeFormula slice)).degreeOf round ≤ descriptor.writeDegrees round

/-- **`PortAccess_P` of a ported family.** It is the family's first member, so it sends the
endpoint fields.

Read `first` as the index of this member among the host's members, and `slice` as the family's
draws. The honest padding fields read the padding draws in `slice`. The premises say the round
degrees are positive and fit the summand.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::access` -/
def accessMember (positive : ∀ round, 0 < descriptor.accessDegrees round)
    (fits : descriptor.AccessFits) (first : ℕ) (statement : S) (slice : descriptor.Draws) :
    HostedMember O ⟨_, descriptor.accessDegrees, positive, descriptor.fieldCount, false⟩ :=
  formulaMember descriptor.accessDegrees positive descriptor.fieldCount descriptor.gridColumnOf
    descriptor.gridValue first (descriptor.accessFormula statement)
    (fun data => descriptor.fieldValues data (descriptor.mirrorCoefficients slice))
    (fits statement)

/-- **The target of `PortAccess_P`**: $RA_P(a_{\rm ram}, r_4)$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
def accessTarget (statement : S) : F128 :=
  descriptor.accessClaim statement

/-- **`PortWrite_P` of a ported family without the residual term.**

Read `first` as the index of the family's first member. The premises say the round degrees are
positive and fit the summand.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::write` -/
def writeMember (positive : ∀ round, 0 < descriptor.writeDegrees round)
    (fits : descriptor.WriteFits) (first : ℕ) (slice : descriptor.Draws) :
    HostedMember O ⟨_, descriptor.writeDegrees, positive, 0, false⟩ :=
  formulaMember descriptor.writeDegrees positive 0 descriptor.gridColumnOf descriptor.gridValue
    first (descriptor.writeFormula slice) (fun _ _ => Fin.elim0) (fits slice)

/-- **The target of `PortWrite_P` without the residual**: $WA_P(a_{\rm ram}, b, r_5) +
\mu\,WA_P(a_{\rm ram}, b, r_4)$, the $\mu$ term for a protected writer only.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
def writeTarget (statement : S) (slice : descriptor.Draws) : F128 :=
  descriptor.writtenShare statement +
    if descriptor.protects then slice descriptor.muIndex * descriptor.protectedShare statement
    else 0

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
