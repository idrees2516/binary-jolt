import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Address
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkWeights

/-!
# The `LinkAddr` terminal agrees on honest fields

`LinksReadFields` asks each link member's terminal to equal its summand, when the family's
first member sent its honest fields. This file proves it for `LinkAddr` from one reader law:
the endpoint's readers give each read's value at the member's point.

The equality column, the tile and the lifted words are public, so the terminal computes them
itself. Only the flag reads and the monomials' address and carry reads come from the endpoint.

## What the law needs of the geometry

`PortedGeometry.ofLayouts` reads each key with `PortedPlan.read`. The law `OpensLinkAddress`
holds there for the flag, address and carry keys when three facts hold:
* the plan lists those keys;
* the alias law `AliasesShareLinearParts` for the plan;
* a key's linear part plus its constant is the read of the honest indicator columns.
These are the facts that the record members' law `FieldsOpenColumns` needs for the same keys.
`Link/LayoutAddress.lean` proves the law for `ofLayouts` from the first two
(`LinkAddressReads.onLayouts_opensLinkAddress`).

## Main definitions

* `LinkProduct.keys`: the endpoint reads of one product.
* `LinkAddressReads.OpensLinkAddress`: the endpoint's readers give every read of `LinkAddr`.

## Main statements

* `LinkAddressReads.linkAddress_termAgrees`: on honest fields, the terminal is the summand.
* `LinkAddressReads.keccakAddressLinks_readFields`: a Keccak partition's links read the fields.
* `LinkAddressReads.bigintAddressLinks_readFields`: an Xbigint class's links read the fields.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)

variable {O : OracleBundle} {S : Type}

/-- **The endpoint reads of one product**: its selector's flag read, if it has one, then the
monomial's reads. A live tile is public, so it is not an endpoint read. -/
def LinkProduct.keys (product : LinkProduct) : List EndpointKey :=
  (match product.selector with
    | .flag f => [EndpointKey.flag f]
    | .live => []) ++ product.factors

namespace LinkAddressReads

variable {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)
  (descriptor : PortedDescriptor O S)

/-- **The endpoint's readers give every read of `LinkAddr`.** On the descriptor's honest fields,
at any mirror draws, the reader of each read of each product gives the read's column at the
member's point.

How to read it. The member's point is the last `recordBits` coordinates of the host's point.
`fits` says the host's point covers the family's window.

`batch/geometry.rs::FamilyPlan::index_openings` -/
def OpensLinkAddress : Prop :=
  ∀ (data : O.Data) (mirror : Fin descriptor.mirrorDraws → F128) {n : ℕ}
    (point : Fin n → F128), descriptor.laneBits + descriptor.recordBits ≤ n →
    ∀ product ∈ reads.products, ∀ key ∈ product.keys,
      reads.value ⟨List.ofFn (descriptor.fieldValues data mirror
          (tailPoint (descriptor.laneBits + descriptor.recordBits) point)), List.ofFn point⟩
        key =
      eval (tailPoint recordBits point) (recordColumn (reads.column data key))

variable {reads descriptor}

/-- **One product's value is its polynomial at the point**, when the readers give its reads.

Why the premise is there: `opens` says each endpoint read of the product is its column at
`point`. The other factors are public. -/
theorem productValue_eq_eval (statement : S) (data : O.Data) (endpoint : PortedEnd)
    (point : Fin recordBits → F128) (product : LinkProduct)
    (opens : ∀ key ∈ product.keys,
      reads.value endpoint key = eval point (recordColumn (reads.column data key))) :
    reads.productValue statement endpoint point product =
      eval point (reads.productPolynomial statement data product) := by
  have selector : reads.selectorValue endpoint point product.selector =
      eval point (reads.selectorColumn data product.selector) := by
    cases listed : product.selector with
    | flag f => exact opens (.flag f) (by simp [LinkProduct.keys, listed])
    | live => rfl
  have factors : (product.factors.map fun key => reads.value endpoint key).prod =
      eval point ((product.factors.map fun key => recordColumn (reads.column data key)).prod) := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro key listed
    exact opens key (by simp [LinkProduct.keys, listed])
  simp only [productValue, productPolynomial, map_mul, eval_C, selector, factors]

/-- **On honest fields, the `LinkAddr` terminal is its summand.**

Why each premise is there:
* `opens`: the endpoint's readers give every read of the member.
* `fits`, `block`: the host's point covers the family's window, and the block at `first`
  holds the honest fields, as in `LinksReadFields`. -/
theorem linkAddress_termAgrees (opens : reads.OpensLinkAddress descriptor) (statement : S)
    (first : ℕ) (data : O.Data) (mirror : Fin descriptor.mirrorDraws → F128) {n : ℕ}
    (point : Fin n → F128) (fits : descriptor.laneBits + descriptor.recordBits ≤ n)
    (nativeValues : List F128) (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (descriptor.fieldValues data mirror
      (tailPoint (descriptor.laneBits + descriptor.recordBits) point))) :
    ClaimTermAgrees data point nativeValues blocks
      ((linkAddressMember reads).claim statement first) := by
  intro _
  change reads.terminal statement first ⟨_, _, List.ofFn point, nativeValues, blocks⟩ =
    eval _ (reads.summand statement data)
  simp only [terminal, summand, PortedEnd.ofView]
  rw [block, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro product listed
  exact productValue_eq_eval statement data _ _ product
    (opens data mirror point fits product listed)

/-- **A Keccak partition's links read the honest fields**, when the readers give every read of
its `LinkAddr` member.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
theorem keccakAddressLinks_readFields (opens : reads.OpensLinkAddress descriptor) :
    descriptor.LinksReadFields (keccakAddressLinks reads) := by
  intro statement first data mirror n point fits nativeValues blocks block link listed
  simp only [keccakAddressLinks, keccakLinks, List.mem_singleton] at listed
  subst listed
  exact linkAddress_termAgrees opens statement first data mirror point fits nativeValues blocks
    block

/-- **An Xbigint class's links read the honest fields**, when the readers give every read of
`LinkAddr` and the cycle digits at $r_3$.

Why each premise is there:
* `opens`: the reader law of `LinkAddr`.
* `cycle`: the reader law of `LinkWeights`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_members` -/
theorem bigintAddressLinks_readFields {weights : ClassLinkReads O S recordBits}
    (opens : reads.OpensLinkAddress descriptor) (cycle : weights.OpensLinkCycle descriptor) :
    descriptor.LinksReadFields (bigintAddressLinks reads weights) :=
  ClassLinkReads.bigintClassLinks_readFields (keccakAddressLinks_readFields opens) cycle

end LinkAddressReads

end BinaryJoltQed.Piop.Reduce.Ports.Ported
