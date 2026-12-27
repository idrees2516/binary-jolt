import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Family
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Columns

/-!
# The descriptor of a ported family and its increment summand

Rust plans the members of a Keccak partition or an Xbigint class once, over the family's
lowering (`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering`). The
lowering lists the flavours, each with its flag index, and the ports. A port of a flavour has a word
count $n_{f,\pi}$ and may have an output view. The planner reads a selector per flavour, the
committed increment of each port, and the weights $\omega_{{\rm In},\pi}$ and $\omega_{{\rm
Out},\pi}$ that the bridge pushed.

This file states that descriptor and builds from it the summand that $\mu'$ multiplies in the
write member:
$$\sum_{(f,\pi)\ \text{routed}} s_f \cdot [\ell < n_{f,\pi}]\,\Delta_\pi \cdot \omega_{{\rm Out},\pi},$$
one product of three table extensions per term, over the lane bits then the record bits.

## Main definitions

* `lanePart`, `recordPart`, `gridColumn`, `laneMask`: tables on the lane-and-record grid.
* `CycleEndpoint`, `PortedEnd`: the cycle endpoints and what a terminal reads.
* `PortedDescriptor`: the flavours, ports, word counts, selectors, increments and pushed weights.
* `PortedDescriptor.paddingTable`: the padding read of a base, weighed by the padding draws.
* `PortedDescriptor.incrementSummand`, `PortedDescriptor.incrementMember`: the summand that
  $\mu'$ multiplies, as a hosted member.
* `PortedDescriptor.IncrementFits`: the law that the increment summand fits given round degrees.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)

variable {O : OracleBundle} {S : Type} {lanes records : ℕ}

/-- The lane coordinates of a grid point: its first `lanes` bits. -/
def lanePart (vertex : Vertex (lanes + records)) : Vertex lanes :=
  fun i => vertex (Fin.castAdd records i)

/-- The record coordinates of a grid point: its last `records` bits. -/
def recordPart (vertex : Vertex (lanes + records)) : Vertex records :=
  fun j => vertex (Fin.natAdd lanes j)

/-- **The column of a grid table**: the multilinear extension of a table on lanes and records.
The lane bits come first, as Rust binds the lane cube before the records.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::lane_bits` -/
def gridColumn (table : Vertex lanes → Vertex records → F128) :
    MvPolynomial (Fin (lanes + records)) F128 :=
  tableExtension fun vertex => table (lanePart vertex) (recordPart vertex)

/-- **A table masked to its first `words` lanes**: lane $\ell$ reads $[\ell < n]\,W(\ell)$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::WordForm` -/
def laneMask (words : ℕ) (table : Vertex lanes → Vertex records → F128) :
    Vertex lanes → Vertex records → F128 :=
  fun lane record => if vertexIndex lane < words then table lane record else 0

/-- **The two cycle endpoints a port member reads**: $r_4$, the RAM read endpoint, and $r_5$,
the value-check endpoint.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::CyclePoint` -/
inductive CycleEndpoint where
  /-- $r_4$, the RAM read endpoint. -/
  | read
  /-- $r_5$, the value-check endpoint. -/
  | value
  deriving DecidableEq

/-- **What a terminal reads of the family's endpoint**: the field block that the first member
sent, and the host's point. Every member of the family reads the same block.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
structure PortedEnd where
  /-- The endpoint fields that the family's first member sent. -/
  fields : List F128
  /-- The host's point, in round order. -/
  hostPoint : List F128

/-- The endpoint as a member sees it, when the family's first member has index `first`. -/
def PortedEnd.ofView {windowLength outputCount : ℕ} (first : ℕ)
    (view : HostView windowLength outputCount) : PortedEnd :=
  ⟨view.memberOutputs.getD first [], view.hostPoint⟩

/-- **The descriptor of a ported family**: what Rust's member planning reads.

How to read it. `flavours` counts the flavours of the family's descriptor, in flag order.
`ports` counts the ports. `words f π` is $n_{f,\pi}$, zero for a port the flavour does not use.
`routes f π` says the port has an output view, so its increment enters the residual. The
selector $s_f$ is a record column. The increment $\Delta_\pi$ is the committed word form of the
port, read at the bridge's bit point. The pushed weights depend on the statement only. The
remaining fields give the other columns of the four members, the values that their terminals
read from the family's endpoint, the members' targets and their round degrees.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering` -/
structure PortedDescriptor (O : OracleBundle) (S : Type) where
  /-- The number $\nu$ of lane bits, $\max_\pi \log_2 N_\pi$. -/
  laneBits : ℕ
  /-- The number of record bits. -/
  recordBits : ℕ
  /-- The number of flavours of the descriptor. -/
  flavours : ℕ
  /-- The number of ports. -/
  ports : ℕ
  /-- The word count $n_{f,\pi}$ of port `π` in flavour `f`: zero for an unused port and for
  every port of a flavour that the port plan does not activate. -/
  words : Fin flavours → Fin ports → ℕ
  /-- Whether port `π` of flavour `f` has an output view: false for an unused port and for
  every port of a flavour that the port plan does not activate. -/
  routes : Fin flavours → Fin ports → Bool
  /-- The selector $s_f$ of flavour `f` on each record. -/
  selector : O.Data → Fin flavours → Vertex recordBits → F128
  /-- The increment $\Delta_\pi$ of port `π` on each lane and record, at the bit point. -/
  increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128
  /-- The pushed input weight $\omega_{{\rm In},\pi}$. -/
  inWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128
  /-- The pushed output weight $\omega_{{\rm Out},\pi}$. -/
  outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128
  /-- Whether the family is a protected writer, so draws $\mu$. -/
  protects : Bool
  /-- The number of mirror draws of the family's bases. -/
  mirrorDraws : ℕ
  /-- The number of trailing host coordinates in the family's packet point. -/
  pointBits : ℕ
  /-- The number of endpoint fields that the first member sends. -/
  fieldCount : ℕ
  /-- The honest endpoint fields at the family's point, given the family's mirror draws. The
  padding fields read the padding draws among them. -/
  fieldValues : O.Data → (Fin mirrorDraws → F128) → (Fin (laneBits + recordBits) → F128) →
    Fin fieldCount → F128
  /-- The fold $\gamma_{0,P}$ of the virtual read view, the access member's coefficient. -/
  virtualFold : S → F128
  /-- The access target $RA_P(a_{\rm ram}, r_4)$. -/
  accessClaim : S → F128
  /-- The written share $WA_P(a_{\rm ram}, b, r_5)$ of the write target. -/
  writtenShare : S → F128
  /-- The protected share $WA_P(a_{\rm ram}, b, r_4)$ of the write target. -/
  protectedShare : S → F128
  /-- The increment claim $c_{\Delta,P}$ that the bridge sent. -/
  residualClaim : S → F128
  /-- The number of digits of the cycle pointer. -/
  cycleChunks : ℕ
  /-- The digit read $\Phi$ of the cycle pointer at an endpoint, on each record. -/
  cycle : O.Data → CycleEndpoint → Fin cycleChunks → Vertex recordBits → F128
  /-- The number of products of the head $H_\pi$ of port `π`. -/
  headTerms : Fin ports → ℕ
  /-- The number of factors of each product of the head $H_\pi$. -/
  headFactors : (π : Fin ports) → Fin (headTerms π) → ℕ
  /-- One factor of one product of the head $H_\pi$, on each lane and record. -/
  head : O.Data → (π : Fin ports) → (term : Fin (headTerms π)) → Fin (headFactors π term) →
    Vertex laneBits → Vertex recordBits → F128
  /-- The number of carry products of the bound on port `π` with $n_{f,\pi}$ words. -/
  boundProducts : Fin flavours → Fin ports → ℕ
  /-- The number of factors of each carry product. -/
  boundFactors : (f : Fin flavours) → (π : Fin ports) → Fin (boundProducts f π) → ℕ
  /-- One carry factor of one carry product, on each record. -/
  carry : O.Data → (f : Fin flavours) → (π : Fin ports) → (product : Fin (boundProducts f π)) →
    Fin (boundFactors f π product) → Vertex recordBits → F128
  /-- The number of digits of the base pointer of port `π`. -/
  baseChunks : Fin ports → ℕ
  /-- Whether a digit of a base pointer needs a mirror. -/
  baseMirrored : (π : Fin ports) → Fin (baseChunks π) → Bool
  /-- The direct read of a base digit, on each record. -/
  baseDirect : O.Data → (π : Fin ports) → Fin (baseChunks π) → Vertex recordBits → F128
  /-- The mirrored read of a base digit, on each record. -/
  baseMirror : O.Data → (π : Fin ports) → Fin (baseChunks π) → Vertex recordBits → F128
  /-- Whether the base pointer of port `π` has a padding block. -/
  basePadded : Fin ports → Bool
  /-- The unweighted padding read $1 + e_u(0)$ of base digit `u`, on each record. On an
  honest record it is one when the digit is nonzero. -/
  basePadding : O.Data → (π : Fin ports) → Fin (baseChunks π) → Vertex recordBits → F128
  /-- The mirror draw that weighs a base digit. -/
  mirrorSlot : (π : Fin ports) → Fin (baseChunks π) → Fin mirrorDraws
  /-- The padding draw $\beta''_u$ that weighs the padding read of a base digit. -/
  paddingSlot : (π : Fin ports) → Fin (baseChunks π) → Fin mirrorDraws
  /-- The public value $c_u = \prod_h a_{u,h}(1 + a_{u,h})$ of base digit `u` of port `π`,
  over that digit's coordinates $a_{u,h}$ of the RAM address point $a_{\rm ram}$. The link
  point $r_3$ is the class link's cycle point, which a base certificate does not read
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::bind`, `:236`). -/
  mirrorTarget : S → (π : Fin ports) → Fin (baseChunks π) → F128
  /-- The flavours whose selector multiplies the padding of port `π`. -/
  paddingFlavours : Fin ports → Finset (Fin flavours)
  /-- The terminal's value of the selector $s_f$, read from the endpoint. -/
  selectorValue : PortedEnd → Fin flavours → F128
  /-- The terminal's value of the masked increment $[\ell < n_{f,\pi}]\,\Delta_\pi$. -/
  wordValue : PortedEnd → Fin flavours → Fin ports → F128
  /-- The terminal's value of a cycle digit. -/
  cycleValue : PortedEnd → CycleEndpoint → Fin cycleChunks → F128
  /-- The terminal's value of a head factor. -/
  headValue : PortedEnd → (π : Fin ports) → (term : Fin (headTerms π)) →
    Fin (headFactors π term) → F128
  /-- The terminal's value of a carry factor. -/
  carryValue : PortedEnd → (f : Fin flavours) → (π : Fin ports) →
    (product : Fin (boundProducts f π)) → Fin (boundFactors f π product) → F128
  /-- The terminal's value of a direct base digit. -/
  directValue : PortedEnd → (π : Fin ports) → Fin (baseChunks π) → F128
  /-- The terminal's value of a mirrored base digit. -/
  mirrorValue : PortedEnd → (π : Fin ports) → Fin (baseChunks π) → F128
  /-- The terminal's value of a base padding. -/
  paddingValue : PortedEnd → Fin ports → F128
  /-- The round degrees of the access member. -/
  accessDegrees : Fin (laneBits + recordBits) → ℕ
  /-- The round degrees of the write member. -/
  writeDegrees : Fin (laneBits + recordBits) → ℕ
  /-- The round degrees of the bounds member. -/
  boundsDegrees : Fin recordBits → ℕ
  /-- The round degrees of the one-hot member. -/
  oneHotDegrees : Fin recordBits → ℕ

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The constant of the mirror certificate** of the base of port `π`: $\sum_u \beta_u c_u$
over the certified digits, where $\beta_u$ is the digit's mirror draw. It is linear in the
mirror draws.

Read `draws` as the family's mirror draws, and `mirrorTarget` as $c_u$.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_constant` -/
def mirrorConstant (statement : S) (π : Fin descriptor.ports)
    (draws : Fin descriptor.mirrorDraws → F128) : F128 :=
  ∑ u, if descriptor.baseMirrored π u then
    draws (descriptor.mirrorSlot π u) * descriptor.mirrorTarget statement π u else 0

/-- **The padding read $G_\pi$ of the base of port `π`**, on each record:
$\sum_u \beta''_u\,(1 + e_u(0))$, each digit's padding read weighed by its padding draw.

Read `draws` as the family's mirror draws, which hold the padding draws $\beta''_u$.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::new_with_tables` -/
def paddingTable (draws : Fin descriptor.mirrorDraws → F128) (data : O.Data)
    (π : Fin descriptor.ports) : Vertex descriptor.recordBits → F128 :=
  fun record => ∑ u, draws (descriptor.paddingSlot π u) * descriptor.basePadding data π u record

/-- The selector of flavour `f` as a grid table: the same on every lane. -/
def selectorTable (data : O.Data) (f : Fin descriptor.flavours) :
    Vertex descriptor.laneBits → Vertex descriptor.recordBits → F128 :=
  fun _ record => descriptor.selector data f record

/-- **One term of the increment summand**: $s_f \cdot [\ell < n_{f,\pi}]\,\Delta_\pi \cdot
\omega_{{\rm Out},\pi}$ for a routed port, and zero otherwise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def incrementTerm (statement : S) (data : O.Data) (f : Fin descriptor.flavours)
    (π : Fin descriptor.ports) : MvPolynomial (Fin (descriptor.laneBits + descriptor.recordBits)) F128 :=
  if descriptor.routes f π then
    gridColumn (descriptor.selectorTable data f) *
      gridColumn (laneMask (descriptor.words f π) (descriptor.increment data π)) *
      gridColumn (descriptor.outWeight statement π)
  else 0

/-- **The summand that $\mu'$ multiplies**: the sum of `incrementTerm` over flavours and ports,
$\sum_{(f,\pi)} s_f\,[\ell < n_{f,\pi}]\,\Delta_\pi\,\omega_{{\rm Out},\pi}$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def incrementSummand (statement : S) (data : O.Data) :
    MvPolynomial (Fin (descriptor.laneBits + descriptor.recordBits)) F128 :=
  ∑ f, ∑ π, descriptor.incrementTerm statement data f π

/-- **The shape of a member on the grid** with the given round degrees. It sends no output
claim and never defers. -/
def gridShape (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ)
    (positive : ∀ round, 0 < degrees round) : MemberShape :=
  ⟨descriptor.laneBits + descriptor.recordBits, degrees, positive, 0, false⟩

/-- A table extension has degree at most one in every variable. -/
theorem degreeOf_gridColumn_le (table : Vertex lanes → Vertex records → F128)
    (round : Fin (lanes + records)) : (gridColumn table).degreeOf round ≤ 1 := by
  rw [gridColumn, extension_eq]
  exact MLE_degreeOf _ _

/-- Each term of the increment summand has degree at most three in every variable. -/
theorem degreeOf_incrementTerm_le (statement : S) (data : O.Data) (f : Fin descriptor.flavours)
    (π : Fin descriptor.ports) (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (descriptor.incrementTerm statement data f π).degreeOf round ≤ 3 := by
  unfold incrementTerm
  split_ifs
  · refine (degreeOf_mul_le _ _ _).trans ?_
    refine (Nat.add_le_add ((degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (degreeOf_gridColumn_le _ _) (degreeOf_gridColumn_le _ _)))
      (degreeOf_gridColumn_le _ _)).trans ?_
    norm_num
  · simp [degreeOf_zero]

/-- The increment summand has degree at most three in every variable. -/
theorem degreeOf_incrementSummand_le (statement : S) (data : O.Data)
    (round : Fin (descriptor.laneBits + descriptor.recordBits)) :
    (descriptor.incrementSummand statement data).degreeOf round ≤ 3 :=
  (degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun f _ =>
    (degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun π _ =>
      descriptor.degreeOf_incrementTerm_le statement data f π round

/-- **The increment summand fits the round degrees `degrees`**: for every statement and oracle
data, its degree in each variable is at most that round's degree.

Rust computes the write member's round degrees from the scopes of each product's factors. A
lane round has degree two unless some head has two factors in scope there. The bound three of
`degreeOf_incrementSummand_le` holds always but can exceed Rust's degree, so this law is weaker.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def IncrementFits (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ) : Prop :=
  ∀ statement data round,
    (descriptor.incrementSummand statement data).degreeOf round ≤ degrees round

/-- **The increment summand as a hosted member**, for a write member whose round degrees are
positive and fit the increment summand. Its terminal multiplies the selector and masked
increment that it reads from the family's endpoint by the output weight, which the verifier
evaluates itself.

Read `degrees` as the round degrees of the write member, and `first` as the index of the
family's first member, whose endpoint fields every member reads. The host needs positive round
degrees (`positive`) and a degree bound for every round (`fits`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def incrementMember (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ)
    (positive : ∀ round, 0 < degrees round) (fits : descriptor.IncrementFits degrees)
    (first : ℕ) (statement : S) :
    HostedMember O (descriptor.gridShape degrees positive) where
  summand := descriptor.incrementSummand statement
  degreeOf_summand_le data round := fits statement data round
  outputs _ _ := Fin.elim0
  expectedFinalClaim view := ∑ f, ∑ π, if descriptor.routes f π then
    descriptor.selectorValue (PortedEnd.ofView first view) f *
      descriptor.wordValue (PortedEnd.ofView first view) f π *
      eval view.windowPoint (gridColumn (descriptor.outWeight statement π))
    else 0

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
