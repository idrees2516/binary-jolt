import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Formula

/-!
# The bounds and one-hot members of a ported family

Both members run over the records only, with the equality factor $E_g = \mathrm{eq}(\tau_P, g)$
at the drawn record point. Both have target zero.

* `PortBounds_P`: $E_g \sum_\pi \eta_\pi \sum_{f\ \text{using}\ \pi} s_f \sum_j \prod_k
  \mathrm{Ovf}_{f,\pi,j,k}$, over the carry products of the bound for $n_{f,\pi}$ words.
* `PortOneHot_P`: per port, the mirror certificate of its base pointer,
  $E_g \bigl(\sum_u \beta_u A_u \bar A_u + c + G + \sum_f G\, s_f\bigr)$,
  over the certified digits $u$; the padding terms only when the base has a padding block.

## Main definitions

* `PortedDescriptor.RecordRead`, `recordColumnOf`, `recordValue`: the committed record columns.
* `boundsFormula`, `boundsMember`: the bounds member.
* `oneHotFormula`, `oneHotMember`: the one-hot member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)

variable {O : OracleBundle} {S : Type}

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The committed columns that the bounds and one-hot members read**: the selectors, the
carry factors, and the direct, mirrored and padding reads of the base pointers. -/
inductive RecordRead : Type where
  /-- The selector $s_f$. -/
  | selector (f : Fin descriptor.flavours)
  /-- Factor `factor` of carry product `product` of the bound on port `π` in flavour `f`. -/
  | carry (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
      (product : Fin (descriptor.boundProducts f π))
      (factor : Fin (descriptor.boundFactors f π product))
  /-- The direct read $A_u$ of digit `u` of the base of port `π`. -/
  | direct (π : Fin descriptor.ports) (u : Fin (descriptor.baseChunks π))
  /-- The mirrored read $\bar A_u$ of digit `u` of the base of port `π`. -/
  | mirror (π : Fin descriptor.ports) (u : Fin (descriptor.baseChunks π))
  /-- The padding read $G_\pi$ of the base of port `π`, weighed by the padding draws. -/
  | padding (π : Fin descriptor.ports)

/-- **The polynomial of a record column**: the extension of its table over the records. The
padding read weighs each digit by its padding draw, so it reads the family's draws. -/
def recordColumnOf (slice : descriptor.Draws) (data : O.Data) :
    descriptor.RecordRead → MvPolynomial (Fin descriptor.recordBits) F128
  | .selector f => recordColumn (descriptor.selector data f)
  | .carry f π product factor => recordColumn (descriptor.carry data f π product factor)
  | .direct π u => recordColumn (descriptor.baseDirect data π u)
  | .mirror π u => recordColumn (descriptor.baseMirror data π u)
  | .padding π =>
    recordColumn (descriptor.paddingTable (descriptor.mirrorCoefficients slice) data π)

/-- **The terminal's value of a record column**, read from the family's endpoint. -/
def recordValue (endpoint : PortedEnd) : descriptor.RecordRead → F128
  | .selector f => descriptor.selectorValue endpoint f
  | .carry f π product factor => descriptor.carryValue endpoint f π product factor
  | .direct π u => descriptor.directValue endpoint π u
  | .mirror π u => descriptor.mirrorValue endpoint π u
  | .padding π => descriptor.paddingValue endpoint π

/-- The variables of the record window, for the formulas below. -/
abbrev RecordFormula : Type :=
  MvPolynomial (descriptor.RecordRead ⊕ Fin descriptor.recordBits) F128

/-- The equality factor $E_g = \mathrm{eq}(\tau_P, g)$ at the drawn record point. -/
def recordEqualityFactor (slice : descriptor.Draws) : descriptor.RecordFormula :=
  publicFactor (equalityPolynomial (descriptor.recordPoint slice))

/-- **The bounds formula**: $E_g \sum_{(f,\pi)} \eta_\pi\, s_f \sum_j \prod_k
\mathrm{Ovf}_{f,\pi,j,k}$ over the used ports of each flavour.

How to read it. A port is used when $n_{f,\pi} > 0$. Each carry product is one Rust term. A
bound with no carry product adds nothing.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_bounds` -/
def boundsFormula (slice : descriptor.Draws) : descriptor.RecordFormula :=
  ∑ f, ∑ π, if 0 < descriptor.words f π then
    ∑ product, C (slice (descriptor.etaIndex π)) * descriptor.recordEqualityFactor slice *
      readVariable (.selector f) * ∏ factor, readVariable (.carry f π product factor)
  else 0

/-- The weight $\beta_u$ of a base digit: its mirror draw if the digit is certified, else zero. -/
def mirrorWeight (slice : descriptor.Draws) (π : Fin descriptor.ports)
    (u : Fin (descriptor.baseChunks π)) : F128 :=
  if descriptor.baseMirrored π u then slice (descriptor.mirrorIndex (descriptor.mirrorSlot π u))
  else 0

/-- **The one-hot formula**: per port, the mirror certificate of its base,
$E_g \bigl(\sum_u \beta_u A_u \bar A_u + c + G + \sum_f G\, s_f\bigr)$.

How to read it. The constant $c$ is the certificate's constant, a function of the mirror draws.
The sums over `u` run over all digits; an uncertified digit has weight zero, so it adds nothing.
The padding read $G = \sum_u \beta''_u (1 + e_u(0))$ is one column, `paddingTable`. The padding
terms appear only when the base has a padding block. The flavours `f` are `paddingFlavours π`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_one_hot`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_summand` -/
def oneHotFormula (statement : S) (slice : descriptor.Draws) : descriptor.RecordFormula :=
  ∑ π, descriptor.recordEqualityFactor slice *
    (∑ u, C (descriptor.mirrorWeight slice π u) * readVariable (.direct π u) *
        readVariable (.mirror π u) +
      C (descriptor.mirrorConstant statement π (descriptor.mirrorCoefficients slice)) +
      if descriptor.basePadded π then
        readVariable (.padding π) +
          ∑ f ∈ descriptor.paddingFlavours π, readVariable (.padding π) * readVariable (.selector f)
      else 0)

/-- **The bounds summand fits the bounds degrees**, for every draw: a law of the descriptor. -/
def BoundsFits : Prop :=
  ∀ slice data round, (formulaPolynomial (descriptor.recordColumnOf slice data)
    (descriptor.boundsFormula slice)).degreeOf round ≤ descriptor.boundsDegrees round

/-- **The one-hot summand fits the one-hot degrees**, for every statement and draw: a law of
the descriptor. -/
def OneHotFits : Prop :=
  ∀ statement slice data round, (formulaPolynomial (descriptor.recordColumnOf slice data)
    (descriptor.oneHotFormula statement slice)).degreeOf round ≤ descriptor.oneHotDegrees round

/-- **`PortBounds_P` of a ported family**, with target zero: every port's words lie in RAM.

Read `first` as the index of the family's first member. The premises say the round degrees are
positive and fit the summand.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::bounds` -/
def boundsMember (positive : ∀ round, 0 < descriptor.boundsDegrees round)
    (fits : descriptor.BoundsFits) (first : ℕ) (slice : descriptor.Draws) :
    HostedMember O ⟨_, descriptor.boundsDegrees, positive, 0, false⟩ :=
  formulaMember descriptor.boundsDegrees positive 0 (descriptor.recordColumnOf slice)
    descriptor.recordValue first (descriptor.boundsFormula slice) (fun _ _ => Fin.elim0)
    (fits slice)

/-- **`PortOneHot_P` of a ported family**, with target zero: each base pointer is one-hot.

Read `first` as the index of the family's first member. The premises say the round degrees are
positive and fit the summand.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::one_hot` -/
def oneHotMember (positive : ∀ round, 0 < descriptor.oneHotDegrees round)
    (fits : descriptor.OneHotFits) (first : ℕ) (statement : S) (slice : descriptor.Draws) :
    HostedMember O ⟨_, descriptor.oneHotDegrees, positive, 0, false⟩ :=
  formulaMember descriptor.oneHotDegrees positive 0 (descriptor.recordColumnOf slice)
    descriptor.recordValue first (descriptor.oneHotFormula statement slice) (fun _ _ => Fin.elim0)
    (fits statement slice)

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
