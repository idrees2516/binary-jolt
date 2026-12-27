import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Descriptor

/-!
# A ported descriptor from its lowering and its pointer geometry

A `PortedDescriptor` has two kinds of fields. The lowering fields come from the family's
flavours and records: the word counts, the routes, the selectors, the increments and the pushed
weights. The geometry fields come from Rust's generic port machinery, `PortFamily::new`, over
the family's cycle and base pointer layouts and the RAM layout. They are the cycle and base
digits, the heads, the carry products, the mirrors, the endpoint layout, the member targets and
the round degrees.

This file splits the descriptor along that line. A concrete family, such as a Keccak partition,
fills the lowering fields from its own records and takes the geometry fields as one parameter.

## Main definitions

* `PortedGeometry`: the geometry fields of a descriptor over given dimensions.
* `PortedDescriptor.ofGeometry`: the descriptor of a lowering and a geometry.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **The geometry fields of a ported descriptor**: everything that Rust's generic port family
derives from the pointer layouts, the RAM layout and the earlier stages.

How to read it. The dimensions `laneBits`, `recordBits`, `flavours` and `ports` are those of the
family's lowering. Each field has the meaning of the `PortedDescriptor` field of the same name.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::members` -/
structure PortedGeometry (O : OracleBundle) (S : Type) (laneBits recordBits flavours ports : ℕ)
    where
  /-- Whether the family is a protected writer, so draws $\mu$. -/
  protects : Bool
  /-- The number of mirror draws of the family's bases. -/
  mirrorDraws : ℕ
  /-- The number of trailing host coordinates in the family's packet point. -/
  pointBits : ℕ
  /-- The number of endpoint fields that the first member sends. -/
  fieldCount : ℕ
  /-- The honest endpoint fields at the family's point, given the family's mirror draws. -/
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
  /-- The unweighted padding read $1 + e_u(0)$ of a base digit, on each record. -/
  basePadding : O.Data → (π : Fin ports) → Fin (baseChunks π) → Vertex recordBits → F128
  /-- The mirror draw that weighs a base digit. -/
  mirrorSlot : (π : Fin ports) → Fin (baseChunks π) → Fin mirrorDraws
  /-- The padding draw $\beta''_u$ that weighs the padding read of a base digit. -/
  paddingSlot : (π : Fin ports) → Fin (baseChunks π) → Fin mirrorDraws
  /-- The public value $c_u$ of base digit `u` of port `π`. -/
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

/-- **The descriptor of a lowering and a geometry.** The lowering gives the dimensions, the word
counts, the routes, the selectors, the increments and the pushed weights. The geometry gives
every other field.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering` -/
def PortedDescriptor.ofGeometry {O : OracleBundle} {S : Type}
    (laneBits recordBits flavours ports : ℕ) (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool)
    (selector : O.Data → Fin flavours → Vertex recordBits → F128)
    (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (geometry : PortedGeometry O S laneBits recordBits flavours ports) : PortedDescriptor O S where
  laneBits := laneBits
  recordBits := recordBits
  flavours := flavours
  ports := ports
  words := words
  routes := routes
  selector := selector
  increment := increment
  inWeight := inWeight
  outWeight := outWeight
  protects := geometry.protects
  mirrorDraws := geometry.mirrorDraws
  pointBits := geometry.pointBits
  fieldCount := geometry.fieldCount
  fieldValues := geometry.fieldValues
  virtualFold := geometry.virtualFold
  accessClaim := geometry.accessClaim
  writtenShare := geometry.writtenShare
  protectedShare := geometry.protectedShare
  residualClaim := geometry.residualClaim
  cycleChunks := geometry.cycleChunks
  cycle := geometry.cycle
  headTerms := geometry.headTerms
  headFactors := geometry.headFactors
  head := geometry.head
  boundProducts := geometry.boundProducts
  boundFactors := geometry.boundFactors
  carry := geometry.carry
  baseChunks := geometry.baseChunks
  baseMirrored := geometry.baseMirrored
  baseDirect := geometry.baseDirect
  baseMirror := geometry.baseMirror
  basePadded := geometry.basePadded
  basePadding := geometry.basePadding
  mirrorSlot := geometry.mirrorSlot
  paddingSlot := geometry.paddingSlot
  mirrorTarget := geometry.mirrorTarget
  paddingFlavours := geometry.paddingFlavours
  selectorValue := geometry.selectorValue
  wordValue := geometry.wordValue
  cycleValue := geometry.cycleValue
  headValue := geometry.headValue
  carryValue := geometry.carryValue
  directValue := geometry.directValue
  mirrorValue := geometry.mirrorValue
  paddingValue := geometry.paddingValue
  accessDegrees := geometry.accessDegrees
  writeDegrees := geometry.writeDegrees
  boundsDegrees := geometry.boundsDegrees
  oneHotDegrees := geometry.oneHotDegrees

end BinaryJoltQed.Piop.Reduce.Ports.Ported
