import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.CrossingTerms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.BatchTerms

/-!
# The other claims of a port batch agree, family by family

`termsAgree_of_ported` needs `OthersTermsAgree`: the native terms, the earlier claims and the
claims of every family but one agree. This file splits that premise by family.

A family's claims agree in the batch (`FamilyTermsAgree`) when each is its summand at its point,
with the honest blocks of the whole batch. Two kinds of family meet it:
* a crossing family, from the law that its tables leave the ranks past capacity unused
  (`crossing_familyTermsAgree`);
* a ported family, from its descriptor's reader laws (`ported_familyTermsAgree`).

In both cases the family's terminals read the block of its first member. The batch places the
family's first claim there (`portClaims_firstMember`), so that block holds its honest fields.

## Main definitions

* `FamilyTermsAgree`: every claim of one family agrees in the batch.
* `PrecedingTermsAgree`: every earlier claim agrees in the batch.

## Main statements

* `othersTermsAgree_of_families`: `OthersTermsAgree` from each family's agreement.
* `crossing_familyTermsAgree`: a crossing family's claims agree.
* `ported_familyTermsAgree`: a ported family's claims agree, from its reader laws.
* `othersTermsAgree_of_crossing`: `OthersTermsAgree` when every other family is crossing.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Hosted (hostRounds tailPoint)
open Epoch1 (Geometry Input Tables PastCapacityUnused)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **Every claim of family `id` agrees in the batch.** At every draw vector, oracle data and
host point, each claim of the family is its summand at its point. The terminal sees the native
values and the honest blocks of the whole batch.

Read `firstMember` as the index of the family's first member, where its fields are sent. -/
def FamilyTermsAgree (id : PortId) : Prop :=
  ∀ (draws : Draws contracts ids) data
    (point : Fin (hostRounds shape
      (claimShapes preceding ++ General.portShapes contracts ids)) → F128),
    ∀ c ∈ (contracts id).claims statement
        (familyDraws contracts ids (drawOf contracts ids draws) id)
        (firstMember contracts ids preceding.length id),
      ClaimTermAgrees data point (List.ofFn (native.values data (tailPoint shape.rounds point)))
        (honestBlocks data point
          (General.portClaims contracts ids statement (drawOf contracts ids draws) preceding)) c

/-- **Every earlier claim agrees in the batch**, with the honest blocks of the whole batch. The
earlier claims are the record members that run in the same host. -/
def PrecedingTermsAgree : Prop :=
  ∀ (draws : Draws contracts ids) data
    (point : Fin (hostRounds shape
      (claimShapes preceding ++ General.portShapes contracts ids)) → F128),
    ∀ c ∈ preceding,
      ClaimTermAgrees data point (List.ofFn (native.values data (tailPoint shape.rounds point)))
        (honestBlocks data point
          (General.portClaims contracts ids statement (drawOf contracts ids draws) preceding)) c

/-- **The other claims agree when each part does.** The native terms, the earlier claims and the
claims of every listed family other than `skip` agree, so `OthersTermsAgree` holds. -/
theorem othersTermsAgree_of_families (skip : PortId)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (families : ∀ id ∈ ids, id ≠ skip →
      FamilyTermsAgree contracts ids native preceding statement id) :
    OthersTermsAgree contracts ids native preceding statement skip := by
  refine ⟨nativeAgree, fun draws data point c listed => ?_⟩
  rcases List.mem_append.mp listed with earlier | later
  · exact early draws data point c earlier
  obtain ⟨id, kept, own⟩ := List.mem_flatMap.mp later
  obtain ⟨member, other⟩ := List.mem_filter.mp kept
  exact families id member (bne_iff_ne.mp other) draws data point c own

/-- **Every claim of the batch fits in the host's rounds.** -/
theorem window_le_of_mem (read : ℕ → F128) {c : HostedClaim O}
    (listed : c ∈ General.portClaims contracts ids statement read preceding) :
    c.shape.windowLength ≤
      hostRounds shape (claimShapes preceding ++ General.portShapes contracts ids) := by
  rw [← General.portClaims_shapes contracts ids statement read preceding]
  exact windowLength_le_hostRounds shape (List.mem_map_of_mem (f := HostedClaim.shape) listed)

/-- **The honest block at a family's first member is its first claim's honest block.** -/
theorem honestBlocks_firstMember (read : ℕ → F128) {id : PortId} (listed : id ∈ ids)
    {c : HostedClaim O} {rest : List (HostedClaim O)}
    (head : (contracts id).claims statement (familyDraws contracts ids read id)
      (firstMember contracts ids preceding.length id) = c :: rest)
    (data : O.Data) {n : ℕ} (point : Fin n → F128) :
    (honestBlocks data point (General.portClaims contracts ids statement read preceding)).getD
        (firstMember contracts ids preceding.length id) [] = outputBlock data point c := by
  have first := portClaims_firstMember contracts ids statement read preceding listed head
  unfold honestBlocks
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, first]
  rfl

/-- A family named by a contract equal to `D` has, at any slice, the claims of `D` at some
slice. -/
private theorem claims_of_named {C D : PortFamilyContract O S} (named : C = D) (statement : S)
    (slice : Fin C.drawCount → F128) (first : ℕ) :
    ∃ slice' : Fin D.drawCount → F128,
      C.claims statement slice first = D.claims statement slice' first := by
  subst named
  exact ⟨slice, rfl⟩

/-- **A crossing family's claims agree in the batch.** Family `id` is the straddle family
`family` with tables `view`, reading its input from the statement by `input`.

Why each premise is there:
* `listed`, `named`: the batch runs the crossing family under its name.
* `unused`: at every oracle datum the family's ranks past its capacity are unused rows. The
  fields sum over the allocated ranks only, so the terminals need it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::expected_final_claim`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem crossing_familyTermsAgree (geometry : Geometry) (family : StraddleFamily)
    (view : O.Data → Tables geometry) (input : S → Input geometry) {id : PortId}
    (listed : id ∈ ids) (named : contracts id = crossingContract geometry family view input)
    (unused : ∀ data, PastCapacityUnused geometry family (view data family)) :
    FamilyTermsAgree contracts ids native preceding statement id := by
  intro draws data point c own
  obtain ⟨slice, same⟩ := claims_of_named named statement
    (familyDraws contracts ids (drawOf contracts ids draws) id)
    (firstMember contracts ids preceding.length id)
  obtain ⟨rest, head⟩ := crossing_claims_head geometry family view input statement slice
    (firstMember contracts ids preceding.length id)
  rw [same] at own
  have block := honestBlocks_firstMember contracts ids preceding statement
    (drawOf contracts ids draws) listed (same.trans head) data point
  have fits := window_le_of_mem contracts ids (shape := shape) preceding statement
    (drawOf contracts ids draws) (List.mem_iff_getElem?.mpr ⟨_,
      portClaims_firstMember contracts ids statement _ preceding listed (same.trans head)⟩)
  rw [crossing_outputBlock] at block
  exact crossing_claims_agree geometry family view input statement slice _ data point fits
    (unused data) _ _ block c own

/-- **A ported family's claims agree in the batch, from its reader laws.** Family `id` is the
ported family of `descriptor`, followed by its link members `links`.

Why each premise is there:
* `listed`, `named`: the batch runs the ported family, with its link members, under its name.
* `opens`: the readers find each column's value in the family's honest fields.
* `reads`: each link member's terminal agrees on those honest fields.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem ported_familyTermsAgree {descriptor : PortedDescriptor O S}
    (laws : descriptor.DegreeLaws) (opens : descriptor.FieldsOpenColumns)
    {links : List (LinkMember O S)} (reads : descriptor.LinksReadFields links) {id : PortId}
    (listed : id ∈ ids)
    (named :
      contracts id = ((PortedFamily.ofDescriptor descriptor laws).withLinks links).contract) :
    FamilyTermsAgree contracts ids native preceding statement id := by
  intro draws data point c own
  obtain ⟨slice, same⟩ := claims_of_named named statement
    (familyDraws contracts ids (drawOf contracts ids draws) id)
    (firstMember contracts ids preceding.length id)
  rw [same] at own
  have head : (contracts id).claims statement
      (familyDraws contracts ids (drawOf contracts ids draws) id)
      (firstMember contracts ids preceding.length id) = _ :: _ := same.trans rfl
  have fits := window_le_of_mem contracts ids (shape := shape) preceding statement
    (drawOf contracts ids draws) (List.mem_iff_getElem?.mpr ⟨_,
      portClaims_firstMember contracts ids statement _ preceding listed head⟩)
  refine PortedDescriptor.withLinks_claims_agree laws opens reads statement slice _ data point fits
    _ _ ?_ c own
  exact (honestBlocks_firstMember contracts ids preceding statement _ listed head data point)

/-- **The other claims agree when every other family is crossing.** All crossing families
share the geometry, tables and input map of the batch.

Why each premise is there:
* `nativeAgree`, `early`: the native terms and the earlier claims agree.
* `crossing`: every listed family other than `skip` is a straddle family.
* `unused`: the tables leave every family's ranks past its capacity unused.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem othersTermsAgree_of_crossing (geometry : Geometry) (view : O.Data → Tables geometry)
    (input : S → Input geometry) (skip : PortId)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (crossing : ∀ id ∈ ids, id ≠ skip →
      ∃ family, contracts id = crossingContract geometry family view input)
    (unused : ∀ data family, PastCapacityUnused geometry family (view data family)) :
    OthersTermsAgree contracts ids native preceding statement skip :=
  othersTermsAgree_of_families contracts ids native preceding statement skip nativeAgree early
    fun id listed other => by
      obtain ⟨family, named⟩ := crossing id listed other
      exact crossing_familyTermsAgree contracts ids native preceding statement geometry family
        view input listed named (unused · family)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
