import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkMembers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.DescriptorLawful
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ReadsAgree

/-!
# A ported family with its link members is lawful, and its terminals agree

A Keccak partition or an Xbigint class runs its link members after its four record members
(`PortedFamily.withLinks`). This file shows that the link members change neither law the
residual theorems use.

* Lawfulness. A link member reads no draw of the family. So its claim gap is a constant in the
  draws, of degree zero. The family with its links is lawful when the family is.
* Agreement. A link member's terminal reads the family's endpoint fields, like every other
  member. Its agreement is a premise, `PortedDescriptor.LinksReadFields`. The Keccak and Xbigint
  link developments prove it for `LinkAddr` and `LinkWeights`.

## Main definitions

* `PortedDescriptor.LinksReadFields`: honest fields make each link member's terminal agree.

## Main statements

* `PortedFamily.withLinks_claims`: the claims are the family's claims, then the link claims.
* `PortedFamily.withLinks_partsLawful`: link members keep the family's parts lawful.
* `PortedDescriptor.withLinks_contract_lawful`: the full family's contract is lawful.
* `PortedDescriptor.withLinks_claims_agree`: the reader laws make every terminal agree.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Hosted (tailPoint)
open General
open Integer.Records.DrawProof (Low)

variable {O : OracleBundle} {S : Type}

namespace PortedFamily

variable (family : PortedFamily O S) (links : List (LinkMember O S))

/-- **The claims of a family with its links** are the family's claims, then the link claims. -/
theorem withLinks_claims (statement : S)
    (slice : Fin (groupDrawCount family.groups) → F128) (first : ℕ) :
    (family.withLinks links).claims statement slice first =
      family.claims statement slice first ++ linkClaims links statement first := by
  unfold claims
  rw [List.append_assoc, List.cons_append]; rfl

/-- The parts of a family, as listed in `PartsLawful`, number the family's shapes. -/
theorem parts_length (statement : S) (slice : Fin (groupDrawCount family.groups) → F128)
    (first : ℕ) (data : O.Data) :
    ((family.before statement slice first ++
        family.writePart statement slice first :: family.after statement slice first).map
      (claimGap data)).length =
      family.beforeShapes.length + (family.afterShapes.length + 1) := by
  rw [List.length_map, List.length_append, List.length_cons,
    ← family.before_shapes statement slice first, ← family.after_shapes statement slice first,
    claimShapes, claimShapes, List.length_map, List.length_map]

/-- **Link members keep a family's parts lawful.** A link member's gap does not depend on the
draws, so it has degree zero, within any charge. -/
theorem withLinks_partsLawful (parts : family.PartsLawful) :
    (family.withLinks links).PartsLawful := by
  intro statement first data n slice affine index
  have split : ∀ x, ((family.withLinks links).before statement (slice x) first ++
      (family.withLinks links).writePart statement (slice x) first ::
        (family.withLinks links).after statement (slice x) first).map (claimGap data) =
      (family.before statement (slice x) first ++
        family.writePart statement (slice x) first :: family.after statement (slice x) first).map
          (claimGap data) ++ (linkClaims links statement first).map (claimGap data) := by
    intro x
    rw [← List.map_append, List.append_assoc, List.cons_append]; rfl
  simp only [split]
  by_cases inside : index < family.beforeShapes.length + (family.afterShapes.length + 1)
  · have read : ∀ x, ((family.before statement (slice x) first ++
          family.writePart statement (slice x) first :: family.after statement (slice x) first).map
            (claimGap data) ++ (linkClaims links statement first).map (claimGap data)).getD
            index 0 =
        ((family.before statement (slice x) first ++
          family.writePart statement (slice x) first :: family.after statement (slice x) first).map
            (claimGap data)).getD index 0 := fun x => by
      have length := family.parts_length statement (slice x) first data
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    simp only [read]
    exact parts statement first data slice affine index
  · have read : ∀ x, ((family.before statement (slice x) first ++
          family.writePart statement (slice x) first :: family.after statement (slice x) first).map
            (claimGap data) ++ (linkClaims links statement first).map (claimGap data)).getD
            index 0 =
        ((linkClaims links statement first).map (claimGap data)).getD
          (index - (family.beforeShapes.length + (family.afterShapes.length + 1))) 0 := fun x => by
      have length := family.parts_length statement (slice x) first data
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), length,
        ← List.getD_eq_getElem?_getD]
    simp only [read]
    exact Low.const _

end PortedFamily

namespace PortedDescriptor

variable {descriptor : PortedDescriptor O S}

/-- **The contract of a descriptor's family with its links is lawful**, with no premise beyond
the degree laws that build the family. The link members read no draw of the family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyEnd::at`, `:123-126`
(link coefficients from the router's link) -/
theorem withLinks_contract_lawful (laws : descriptor.DegreeLaws) (links : List (LinkMember O S)) :
    ((PortedFamily.ofDescriptor descriptor laws).withLinks links).contract.Lawful :=
  ((PortedFamily.ofDescriptor descriptor laws).withLinks links).contract_lawful
    ((PortedFamily.ofDescriptor descriptor laws).withLinks_partsLawful links
      (descriptor.ofDescriptor_partsLawful laws))

variable (descriptor)

/-- **Honest fields make each link member's terminal agree.** If the block at the family's
first member holds the access member's honest fields, every link claim is its summand there.

How to read it. The premises match those of `ofDescriptor_claims_agree`. `fits` says the host's
point covers the family's window. `block` says the block at `first` holds the honest fields, at
some mirror draws `mirror`. The law holds for every `mirror`, since a link member reads no draw.

Rust indexes a link member's openings into the family's one endpoint, so its terminal reads
those fields. The Keccak and Xbigint link developments prove this law for their members.

`batch/geometry.rs::FamilyPlan::index_openings` -/
def LinksReadFields (links : List (LinkMember O S)) : Prop :=
  ∀ (statement : S) (first : ℕ) (data : O.Data) (mirror : Fin descriptor.mirrorDraws → F128)
    {n : ℕ} (point : Fin n → F128), descriptor.laneBits + descriptor.recordBits ≤ n →
    ∀ (nativeValues : List F128) (blocks : List (List F128)),
      blocks.getD first [] = List.ofFn (descriptor.fieldValues data mirror
        (tailPoint (descriptor.laneBits + descriptor.recordBits) point)) →
      ∀ link ∈ links, ClaimTermAgrees data point nativeValues blocks (link.claim statement first)

variable {descriptor}

/-- **The reader laws make every terminal of a family with its links agree.** If the block at
`first` holds the access member's honest fields, every claim of the family is its summand.

Why each premise is there:
* `opens`: the record members' readers find each column's value in the honest fields.
* `reads`: each link member's terminal agrees on the honest fields.
* `fits`, `block`: as in `ofDescriptor_claims_agree`. -/
theorem withLinks_claims_agree (laws : descriptor.DegreeLaws)
    (opens : descriptor.FieldsOpenColumns) {links : List (LinkMember O S)}
    (reads : descriptor.LinksReadFields links) (statement : S) (slice : descriptor.Draws)
    (first : ℕ) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (fits : descriptor.laneBits + descriptor.recordBits ≤ n) (nativeValues : List F128)
    (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (descriptor.fieldValues data
      (descriptor.mirrorCoefficients ((PortedFamily.ofDescriptor descriptor laws).clear slice))
      (tailPoint (descriptor.laneBits + descriptor.recordBits) point))) :
    ∀ c ∈ ((PortedFamily.ofDescriptor descriptor laws).withLinks links).claims statement slice
      first, ClaimTermAgrees data point nativeValues blocks c := by
  intro c listed
  have split := (PortedFamily.ofDescriptor descriptor laws).withLinks_claims links statement slice
    first
  rw [split, List.mem_append] at listed
  rcases listed with own | link
  · exact ofDescriptor_claims_agree laws opens statement slice first data point fits nativeValues
      blocks block c own
  · obtain ⟨member, mem, rfl⟩ := List.mem_map.1 link
    exact reads statement first data _ point fits nativeValues blocks block member mem

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
