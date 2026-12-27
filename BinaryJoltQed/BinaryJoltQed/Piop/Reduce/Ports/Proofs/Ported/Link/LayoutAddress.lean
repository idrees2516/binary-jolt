import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LayoutOpens
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Address

/-!
# A layout geometry's readers give the `LinkAddr` reads

A family's `LinkAddr` member multiplies flag reads, byte-address reads and carry reads. Its
readers sit at the family's endpoint. This file takes the router's part of the member as given
and fills its columns and readers from the pointer layouts. It then proves the member's reader
law `OpensLinkAddress` for `PortedGeometry.ofLayouts`.

Three facts give the law.
* The plan lists every read of the member: the law `PortedPlan.ListsLinkAddress`. It stays a
  premise, since the address plans and the endpoint shape are separate inputs here.
* The plan's alias law `AliasesShareLinearParts`. It stays a premise, as for the record members.
* Each read's linear part plus its constant is its column, on any indicator columns
  (`PortedLayouts.keyRead_linkColumn`). Every read of the member is a flag, address or carry
  read (`LinkAddressReads.isLinkRead_of_keys`).

## Main definitions

* `EndpointKey.isLinkRead`: a flag, byte-address or carry read.
* `PortedLayouts.linkColumn`: the record column of such a read.
* `LinkAddressReads.onLayouts`: the member with its columns and readers from the layouts.
* `PortedPlan.ListsLinkAddress`: the plan lists every read of the member.

## Main statements

* `PortedLayouts.keyRead_linkColumn`: a read's linear part plus its constant is its column.
* `LinkAddressReads.isLinkRead_of_keys`: the member reads only flags, addresses and carries.
* `LinkAddressReads.onLayouts_opensLinkAddress`: the readers give every read of the member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)

/-- **Whether a key is a read of `LinkAddr`**: a flag read, a byte-address read or a carry
read. -/
def EndpointKey.isLinkRead : EndpointKey → Bool
  | .flag _ | .address .. | .carry .. => true
  | _ => false

/-! ### The reads of a member are flags, addresses and carries -/

/-- **A carry chain holds only carry reads.** -/
theorem carryKeys_isLinkRead (port : ℕ) (digits : List AddressDigit) (start stop : ℕ) :
    ∀ key ∈ carryKeys port digits start stop, key.isLinkRead = true := by
  intro key mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- **The digit monomials multiply only address and carry reads**, from any digit on and
with any open generate starts. -/
theorem digitMonomials_isLinkRead (port : ℕ) (digits : List AddressDigit) :
    ∀ (rest : List AddressDigit) (chunk : ℕ) (generates : List ℕ),
      ∀ monomial ∈ (digitMonomials port digits chunk generates rest).1,
        ∀ key ∈ monomial.factors, key.isLinkRead = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ mem; simp [digitMonomials] at mem
  | cons digit rest ih =>
    intro chunk generates monomial mem key factor
    simp only [digitMonomials, List.mem_append] at mem
    rcases mem with (plain | delta) | later
    · split at plain
      · obtain rfl := List.mem_singleton.mp plain
        obtain rfl := List.mem_singleton.mp factor
        rfl
      · simp at plain
    · split at delta
      · simp at delta
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp delta
        exact carryKeys_isLinkRead port digits _ _ key factor
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp delta
        rcases List.mem_cons.mp factor with rfl | carry
        · rfl
        · exact carryKeys_isLinkRead port digits _ _ key carry
    · exact ih _ _ monomial later key factor

/-- **A port's byte-address monomials multiply only address and carry reads.** -/
theorem AddressPlan.monomials_isLinkRead (plan : AddressPlan) (port : ℕ) :
    ∀ monomial ∈ plan.monomials port, ∀ key ∈ monomial.factors, key.isLinkRead = true := by
  intro monomial mem key factor
  simp only [AddressPlan.monomials, List.mem_append] at mem
  rcases mem with body | high
  · exact digitMonomials_isLinkRead port plan.digits plan.digits 0 [] monomial body key factor
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp high
    exact carryKeys_isLinkRead port plan.digits _ _ key factor

namespace LinkAddressReads

variable {O : OracleBundle} {S : Type} {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)

/-- **The member reads only flags, addresses and carries.** A product's selector adds at most
a flag read, and its monomial multiplies address and carry reads. -/
theorem isLinkRead_of_keys :
    ∀ product ∈ reads.products, ∀ key ∈ product.keys, key.isLinkRead = true := by
  intro product mem key keyMem
  obtain ⟨entry, _, listed⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp listed with rfl | monomialListed
  · simp only [LinkProduct.keys, List.append_nil] at keyMem
    split at keyMem
    · obtain rfl := List.mem_singleton.mp keyMem
      rfl
    · simp at keyMem
  · obtain ⟨monomial, monomialMem, rfl⟩ := List.mem_map.mp monomialListed
    simp only [LinkProduct.keys, List.mem_append] at keyMem
    rcases keyMem with flag | factor
    · split at flag
      · obtain rfl := List.mem_singleton.mp flag
        rfl
      · simp at flag
    · exact AddressPlan.monomials_isLinkRead _ _ monomial monomialMem key factor

end LinkAddressReads

/-! ### The columns of the reads -/

namespace PortedLayouts

variable {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints) (origin : ℕ)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- **The record column of a `LinkAddr` read**: a flag's selector column, or a digit read's
value on the indicator columns. A flag past the last flavour has the zero column.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
def linkColumn (points : PortedPoints) (origin : ℕ)
    (selector : Fin flavours → Vertex recordBits → F128)
    (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128) :
    EndpointKey → Vertex recordBits → F128
  | .flag f, g => if h : f < flavours then selector ⟨f, h⟩ g else 0
  | key, g => layouts.digitValue points origin 0 indicator key g

/-- **A `LinkAddr` read's linear part plus its constant is its column**, on any indicator
columns and at any lane. -/
theorem keyRead_linkColumn (key : EndpointKey) (link : key.isLinkRead = true)
    (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws key lane g +
      layouts.keyConstant points origin key lane =
      layouts.linkColumn points origin selector indicator key g := by
  cases key with
  | flag f => simp [keyLinear, keyConstant, keyDigitRead, linkColumn]
  | address π u delta =>
    by_cases h : π < ports
    · exact (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator
        draws _ lane g (.base π) u _ (by simp only [keyDigitRead, h, ↓reduceDIte]; rfl)).trans
        (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)
    · simp [keyLinear, keyConstant, digitValue, linkColumn, keyDigitRead, h]
  | carry π u generate addend =>
    by_cases h : π < ports
    · exact (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator
        draws _ lane g (.base π) u _ (by simp only [keyDigitRead, h, ↓reduceDIte]; rfl)).trans
        (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)
    · simp [keyLinear, keyConstant, digitValue, linkColumn, keyDigitRead, h]
  | _ => simp [EndpointKey.isLinkRead] at link

end PortedLayouts

/-! ### The member on a layout geometry -/

/-- **A `LinkAddr` member whose columns and readers come from the layouts.** The router's part
stays: the terms, the address plans, the link point, the coefficients, the bit point, the tile
and the target. Each read's column is `linkColumn` on the committed columns. Its reader is the
plan's reader of the same key.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr`,
`ports/endpoint.rs::endpoint_values_for_verifier` -/
def LinkAddressReads.onLayouts {O : OracleBundle} {S : Type}
    {laneBits recordBits flavours ports : ℕ} (reads : LinkAddressReads O S recordBits)
    (layouts : PortedLayouts ports) (points : PortedPoints)
    (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (selector : O.Data → Fin flavours → Vertex recordBits → F128)
    (plan : PortedPlan recordBits flavours ports) : LinkAddressReads O S recordBits :=
  { reads with
    column := fun data key g =>
      layouts.linkColumn points plan.origin (selector data) (indicator data) key g
    value := fun e key => plan.read (laneBits := laneBits) layouts points words routes e key }

/-- **The plan lists every read of `LinkAddr`**, each with the digit it reads.

Why it is a law. The address plans and the endpoint shape are separate inputs here. Rust builds
both from one read plan: `grouped` adds each digit's address reads and carry reads, and
`plan_link_addr` multiplies the same reads.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
def PortedPlan.ListsLinkAddress {O : OracleBundle} {S : Type} {recordBits flavours ports : ℕ}
    (plan : PortedPlan recordBits flavours ports) (layouts : PortedLayouts ports)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (reads : LinkAddressReads O S recordBits) : Prop :=
  ∀ product ∈ reads.products, ∀ key ∈ product.keys,
    ∃ digit, (key, digit) ∈ plan.candidateReads layouts words routes

section Opens

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits)

/-- The ported descriptor of a layout geometry. -/
local notation "layoutDescriptor" => PortedDescriptor.ofGeometry laneBits recordBits flavours
  ports words routes selector increment inWeight outWeight (PortedGeometry.ofLayouts layouts
  points indicator words routes selector increment plan pointBits claims degrees)

/-- **A layout geometry's readers give every read of `LinkAddr`**: the law `OpensLinkAddress`
for `onLayouts`.

Why each premise is there:
* `lists`: the plan lists every read of the member.
* `aliases`: the plan's alias law, the same premise as for the record members.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
theorem LinkAddressReads.onLayouts_opensLinkAddress (reads : LinkAddressReads O S recordBits)
    (lists : plan.ListsLinkAddress layouts words routes reads)
    (aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws)) :
    (reads.onLayouts (laneBits := laneBits) layouts points indicator words routes selector
      plan).OpensLinkAddress (layoutDescriptor) := by
  intro data mirror n point fits product listed key mem
  obtain ⟨digit, candidate⟩ := lists product listed key mem
  refine (ofLayouts_read (S := S) layouts points indicator words routes selector increment plan
    pointBits claims degrees data mirror point fits (aliases data mirror) _ candidate
    (fun _ g => layouts.linkColumn points plan.origin (selector data) (indicator data) key g)
    fun lane g => layouts.keyRead_linkColumn points _ words routes _ _ _ _ key
      (reads.isLinkRead_of_keys product listed key mem) lane g).trans ?_
  exact eval_gridColumn_recordOnly point fits _

end Opens

end BinaryJoltQed.Piop.Reduce.Ports.Ported
