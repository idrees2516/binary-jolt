import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkMembers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.General

/-!
# The terms of a port batch agree, with one ported family taken apart

The port reduction's host needs `Hosted.TermsAgree` for all its members: the earlier claims and
every listed family's claims. This file splits that premise. A listed ported family's claims
agree by the reader law of its descriptor and of its link members (`withLinks_claims_agree`). So the host needs the
premise only for the native part and the other claims (`OthersTermsAgree`).

The ported family's terminals read the block at the family's first member. The batch places the
family's access member there (`portClaims_firstMember`), so that block holds its honest fields.

## Main definitions

* `otherClaims`: the earlier claims and the claims of every family but one.
* `OthersTermsAgree`: the native terms and the other claims' terms agree.

## Main statements

* `portClaims_firstMember`: the batch's claim at a family's first member index.
* `termsAgree_of_ported`: the host's premise from the reader law and the other claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Hosted (hostRounds tailPoint)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)

/-- **The claims other than family `skip`'s**: the earlier claims, then the claims of every
listed family except `skip`, as the batch places them.

Read `read` as the draw vector extended by zero, as in `portClaims`. -/
def otherClaims (statement : S) (read : ℕ → F128) (preceding : List (HostedClaim O))
    (skip : PortId) : List (HostedClaim O) :=
  preceding ++ (ids.filter (· != skip)).flatMap fun id =>
    (contracts id).claims statement (familyDraws contracts ids read id)
      (firstMember contracts ids preceding.length id)

/-- **The native terms and the other claims' terms agree.** The native terms are the native
summands, and every claim of `otherClaims` is its summand at its point, with the honest blocks
of the whole batch.

This is `Hosted.TermsAgree` of the batch's members without the claims of family `skip`. -/
def OthersTermsAgree {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) (statement : S) (skip : PortId) : Prop :=
  Hosted.NativeTermsAgree native ∧
    ∀ (draws : Draws contracts ids) data
      (point : Fin (hostRounds shape
        (claimShapes preceding ++ General.portShapes contracts ids)) → F128),
      ∀ c ∈ otherClaims contracts ids statement (drawOf contracts ids draws) preceding skip,
        ClaimTermAgrees data point (List.ofFn (native.values data (tailPoint shape.rounds point)))
          (honestBlocks data point
            (General.portClaims contracts ids statement (drawOf contracts ids draws) preceding)) c

/-- A claim of the batch is another claim or one of family `skip`'s claims. -/
theorem mem_portClaims (statement : S) (read : ℕ → F128) (preceding : List (HostedClaim O))
    (skip : PortId) {c : HostedClaim O}
    (listed : c ∈ General.portClaims contracts ids statement read preceding) :
    c ∈ otherClaims contracts ids statement read preceding skip ∨
      c ∈ (contracts skip).claims statement (familyDraws contracts ids read skip)
        (firstMember contracts ids preceding.length skip) := by
  simp only [General.portClaims, List.mem_append, List.mem_flatMap] at listed
  rcases listed with early | ⟨id, member, own⟩
  · exact .inl (List.mem_append_left _ early)
  · by_cases same : id = skip
    · subst same
      exact .inr own
    · exact .inl (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨id, List.mem_filter.mpr ⟨member, bne_iff_ne.mpr same⟩, own⟩))

/-- The entry of a flattened list at the first block of `id`. -/
private theorem flatMap_at {β : Type} (f : PortId → List β) {id : PortId} {b : β}
    {rest : List β} (head : f id = b :: rest) :
    ∀ ids : List PortId, id ∈ ids →
      (ids.flatMap f)[((ids.takeWhile (· != id)).map fun e => (f e).length).sum]? = some b
  | [], listed => absurd listed List.not_mem_nil
  | a :: ids, listed => by
    by_cases same : a = id
    · subst same
      simp [head]
    · have ne : (a != id) = true := bne_iff_ne.mpr same
      have ih := flatMap_at f head ids ((List.mem_cons.mp listed).resolve_left (Ne.symm same))
      simp only [List.takeWhile_cons, ne, ↓reduceIte, List.map_cons, List.sum_cons,
        List.flatMap_cons] at ih ⊢
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih

/-- **The batch's claim at a family's first member index is the family's first claim.** A
repeated family reads its first occurrence. -/
theorem portClaims_firstMember (statement : S) (read : ℕ → F128)
    (preceding : List (HostedClaim O)) {id : PortId} (listed : id ∈ ids) {c : HostedClaim O}
    {rest : List (HostedClaim O)}
    (head : (contracts id).claims statement (familyDraws contracts ids read id)
      (firstMember contracts ids preceding.length id) = c :: rest) :
    (General.portClaims contracts ids statement read preceding)[
      firstMember contracts ids preceding.length id]? = some c := by
  have lengths : ∀ e, ((contracts e).claims statement (familyDraws contracts ids read e)
      (firstMember contracts ids preceding.length e)).length = (contracts e).shapes.length :=
    fun e => by
      simpa [claimShapes] using congrArg List.length ((contracts e).claims_shapes statement
        (familyDraws contracts ids read e) (firstMember contracts ids preceding.length e))
  have at_first := flatMap_at (fun e => (contracts e).claims statement
    (familyDraws contracts ids read e) (firstMember contracts ids preceding.length e)) head
    ids listed
  simp only [lengths] at at_first
  have offset : firstMember contracts ids preceding.length id - preceding.length =
      ((ids.takeWhile (· != id)).map fun e => (contracts e).shapes.length).sum := by
    unfold firstMember
    omega
  unfold General.portClaims
  rw [List.getElem?_append_right (by unfold firstMember; omega), offset]
  exact at_first

/-- A family named by a contract equal to `D` has, at any slice, the claims of `D` at some
slice. -/
private theorem claims_of_named {C D : PortFamilyContract O S} (named : C = D) (statement : S)
    (slice : Fin C.drawCount → F128) (first : ℕ) :
    ∃ slice' : Fin D.drawCount → F128,
      C.claims statement slice first = D.claims statement slice' first := by
  subst named
  exact ⟨slice, rfl⟩

/-- **The host's premise, with one ported family taken apart.** If family `id` is the ported
family of `descriptor` followed by `links`, its reader laws hold and the other claims agree, then
the batch's terms agree at every draw.

Why each premise is there:
* `listed`, `named`: the batch runs the ported family, with its link members, under its name.
* `opens`: the readers find each column's value in the family's honest fields.
* `reads`: each link member's terminal agrees on those honest fields.
* `others`: the native part and every other claim agree. -/
theorem termsAgree_of_ported {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) {descriptor : PortedDescriptor O S}
    (laws : descriptor.DegreeLaws) (opens : descriptor.FieldsOpenColumns)
    {links : List (LinkMember O S)} (reads : descriptor.LinksReadFields links) (statement : S)
    {id : PortId} (listed : id ∈ ids)
    (named : contracts id = ((PortedFamily.ofDescriptor descriptor laws).withLinks links).contract)
    (others : OthersTermsAgree contracts ids native preceding statement id)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) := by
  refine ⟨others.1, memberTermsAgree_of_claims native _
    (General.portClaims_shapes contracts ids statement (drawOf contracts ids draws) preceding) ?_⟩
  intro data point c member
  rcases mem_portClaims contracts ids statement _ preceding id member with other | own
  · exact others.2 draws data point c other
  obtain ⟨slice, same⟩ := claims_of_named named statement
    (familyDraws contracts ids (drawOf contracts ids draws) id)
    (firstMember contracts ids preceding.length id)
  rw [same] at own
  have head : (contracts id).claims statement
      (familyDraws contracts ids (drawOf contracts ids draws) id)
      (firstMember contracts ids preceding.length id) = _ :: _ := same.trans rfl
  have first := portClaims_firstMember contracts ids statement (drawOf contracts ids draws)
    preceding listed head
  have shaped : ∀ c' ∈ General.portClaims contracts ids statement (drawOf contracts ids draws)
      preceding, c'.shape.windowLength ≤
        hostRounds shape (claimShapes preceding ++ General.portShapes contracts ids) :=
    fun c' hc => by
      rw [← General.portClaims_shapes contracts ids statement (drawOf contracts ids draws)
        preceding]
      exact windowLength_le_hostRounds shape (List.mem_map_of_mem (f := HostedClaim.shape) hc)
  have fits := shaped _ (List.mem_iff_getElem?.mpr ⟨_, first⟩)
  refine PortedDescriptor.withLinks_claims_agree laws opens reads statement slice _ data point fits
    _ _ ?_ c own
  unfold honestBlocks
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, first]
  rfl

end BinaryJoltQed.Piop.Reduce.Ports.Ported
