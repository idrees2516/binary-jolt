import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkWeights
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkMembers

/-!
# The `LinkWeights` terminal agrees on honest fields

`LinksReadFields` asks each link member's terminal to equal its summand, when the family's
first member sent its honest fields. This file proves it for `LinkWeights` from one reader law:
the endpoint's readers at $r_3$ give each cycle digit's value at the member's point.

The equality column and the tile are public, so the terminal computes them itself. Only the
cycle digits come from the endpoint.

## What the law needs of the geometry

`PortedGeometry.ofLayouts` reads each key with `PortedPlan.read`. The law `OpensLinkCycle`
holds there for the keys `.cycle .link u` when three facts hold:
* the plan lists those keys, which needs the plan's shape to carry the link cycle point;
* the alias law `AliasesShareLinearParts` for the plan;
* a key's linear part plus its constant is the digit read of the honest indicator columns.
The last two are the same facts that the record members' law `FieldsOpenColumns` needs.
`Link/LayoutCycle.lean` proves the law for `ofLayouts` from the plan's alias law
(`classLinkReads_opensLinkCycle`).

## Main definitions

* `ClassLinkReads.OpensLinkCycle`: the endpoint's readers give the cycle digits at $r_3$.

## Main statements

* `ClassLinkReads.linkWeights_termAgrees`: on honest fields, the terminal is the summand.
* `ClassLinkReads.bigintClassLinks_readFields`: an Xbigint class's links read the fields, given
  `LinkAddr`'s law.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)

variable {O : OracleBundle} {S : Type}

namespace ClassLinkReads

variable {recordBits : ℕ} (reads : ClassLinkReads O S recordBits)
  (descriptor : PortedDescriptor O S)

/-- **The endpoint's readers give the cycle digits at $r_3$.** On the descriptor's honest fields,
at any mirror draws, reader `u` gives the value of cycle digit `u` at the member's point.

How to read it. The member's point is the last `recordBits` coordinates of the host's point.
`fits` says the host's point covers the family's window.

`batch/geometry.rs::FamilyPlan::index_openings` -/
def OpensLinkCycle : Prop :=
  ∀ (data : O.Data) (mirror : Fin descriptor.mirrorDraws → F128) {n : ℕ}
    (point : Fin n → F128), descriptor.laneBits + descriptor.recordBits ≤ n → ∀ chunk,
      reads.cycleValue ⟨List.ofFn (descriptor.fieldValues data mirror
          (tailPoint (descriptor.laneBits + descriptor.recordBits) point)), List.ofFn point⟩
        chunk =
      eval (tailPoint recordBits point) (recordColumn (reads.cycle data chunk))

variable {reads descriptor}

/-- **On honest fields, the `LinkWeights` terminal is its summand.**

Why each premise is there:
* `opens`: the endpoint's readers give the cycle digits at $r_3$.
* `fits`, `block`: the host's point covers the family's window, and the block at `first`
  holds the honest fields, as in `LinksReadFields`. -/
theorem linkWeights_termAgrees (opens : reads.OpensLinkCycle descriptor) (statement : S)
    (first : ℕ) (data : O.Data) (mirror : Fin descriptor.mirrorDraws → F128) {n : ℕ}
    (point : Fin n → F128) (fits : descriptor.laneBits + descriptor.recordBits ≤ n)
    (nativeValues : List F128) (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (descriptor.fieldValues data mirror
      (tailPoint (descriptor.laneBits + descriptor.recordBits) point))) :
    ClaimTermAgrees data point nativeValues blocks
      ((linkWeightsMember reads).claim statement first) := by
  intro _
  change reads.terminal statement first ⟨_, _, List.ofFn point, nativeValues, blocks⟩ =
    eval _ (reads.summand statement data)
  simp only [terminal, summand, PortedEnd.ofView, map_mul, map_prod]
  rw [block]
  congr 1
  exact Finset.prod_congr rfl fun chunk _ => opens data mirror point fits chunk

/-- **An Xbigint class's links read the honest fields**, when `LinkAddr` does and the readers
give the cycle digits at $r_3$.

Why each premise is there:
* `address`: `LinkAddr`'s own law. Its summand is not stated in this development yet.
* `opens`: the reader law of `LinkWeights`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_members` -/
theorem bigintClassLinks_readFields {address : LinkMember O S}
    (addressReads : descriptor.LinksReadFields [address])
    (opens : reads.OpensLinkCycle descriptor) :
    descriptor.LinksReadFields (bigintClassLinks address reads) := by
  intro statement first data mirror n point fits nativeValues blocks block link listed
  simp only [bigintClassLinks, bigintLinks, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact addressReads statement first data mirror point fits nativeValues blocks block _
      (List.mem_singleton_self _)
  · exact linkWeights_termAgrees opens statement first data mirror point fits nativeValues
      blocks block

end ClassLinkReads

end BinaryJoltQed.Piop.Reduce.Ports.Ported
