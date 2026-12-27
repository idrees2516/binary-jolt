import BinaryJoltQed.Piop.Reduce.Ports.Defs.General

/-!
# The terminal agreement of a list of hosted claims, without casts

The host batch indexes its members by a list of shapes. The port reduction builds that list from
its hosted claims and transports the members along `portClaims_shapes`. So the host's premise
`Hosted.MemberTermsAgree` speaks about members behind a cast.

This file states the same premise claim by claim. A claim's terminal reads its own point, its own
output claims, the host's point, the native values and the list of every member's output block.
With the honest blocks, agreement for every claim of the list gives `Hosted.MemberTermsAgree` for
the transported members.

## Main definitions

* `outputBlock`, `honestBlocks`: the honest output block of a claim and of every claim.
* `ClaimTermAgrees`: a claim's terminal is its summand at its point.

## Main statements

* `windowLength_le_hostRounds`: every member window fits in the host's rounds.
* `memberTermsAgree_of_claims`: claim-by-claim agreement gives `Hosted.MemberTermsAgree`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape NativeShape NativePart hostRounds
  tailPoint MemberTermsAgree honestMemberOutputs)

variable {O : OracleBundle}

/-- **The honest output block of a claim** at a host point: its output claims at its own point,
as a list.

Read `point` as the host's point. The claim's point is the tail of it that its window covers. -/
def outputBlock (data : O.Data) {n : ℕ} (point : Fin n → F128) (c : HostedClaim O) :
    List F128 :=
  List.ofFn (c.member.outputs data (tailPoint c.shape.windowLength point))

/-- **The honest output blocks of a list of claims** at a host point, in member order. A terminal
that reads another member's outputs reads this list. -/
def honestBlocks (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (claims : List (HostedClaim O)) : List (List F128) :=
  claims.map (outputBlock data point)

/-- **A claim's terminal is its summand at its point**, unless the claim defers.

How to read it. The terminal sees its view of the host: its point, the tail of the host's point
`point`; its own honest output claims; the host's point; the native values `nativeValues`; and
the output blocks `blocks` of every member. It must give the value of the summand at its point.

This is the condition of `Hosted.MemberTermsAgree` for one member, with the view written out. -/
def ClaimTermAgrees (data : O.Data) {n : ℕ} (point : Fin n → F128) (nativeValues : List F128)
    (blocks : List (List F128)) (c : HostedClaim O) : Prop :=
  c.shape.defers = false →
    c.member.expectedFinalClaim
        ⟨tailPoint c.shape.windowLength point,
          c.member.outputs data (tailPoint c.shape.windowLength point), List.ofFn point,
          nativeValues, blocks⟩ =
      eval (tailPoint c.shape.windowLength point) (c.member.summand data)

/-- **Every member window fits in the host's rounds.** The host runs as many rounds as its
longest window. -/
theorem windowLength_le_hostRounds (shape : NativeShape) {shapes : List MemberShape}
    {s : MemberShape} (listed : s ∈ shapes) : s.windowLength ≤ hostRounds shape shapes := by
  induction shapes with
  | nil => simp at listed
  | cons first rest ih =>
    simp only [hostRounds, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp listed with rfl | later
    · exact le_max_left ..
    · exact (ih later).trans (le_max_right ..)

/-- Repacking a transported member with its shape and target gives back the claim. -/
private theorem packCast (c : HostedClaim O) (s : MemberShape) (same : s = c.shape) :
    (⟨s, Eq.mpr (congrArg (HostedMember O) same) c.member, c.target⟩ : HostedClaim O) = c := by
  subst same
  rfl

/-- Member `i` of `claimMembers claims`, with its shape and target, is claim `i`. -/
private theorem pack (claims : List (HostedClaim O)) (i : Fin (claimShapes claims).length) :
    (⟨(claimShapes claims).get i, claimMembers claims i, claimTargets claims i⟩ :
        HostedClaim O) =
      claims[i.val]'(by simpa [claimShapes] using i.isLt) := by
  apply packCast _ _
  change (claimShapes claims)[i.val]'i.isLt = _
  unfold claimShapes
  rw [List.getElem_map]
  rfl

/-- The host's list of honest output blocks is `honestBlocks`. -/
private theorem honest_blocks (shape : NativeShape) (claims : List (HostedClaim O))
    (data : O.Data) (point : Fin (hostRounds shape (claimShapes claims)) → F128) :
    (List.ofFn fun i => List.ofFn
        (honestMemberOutputs shape (claimMembers claims) data point i)) =
      honestBlocks data point claims := by
  unfold honestBlocks
  refine List.ext_getElem (by simp [claimShapes]) fun j left right => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  exact congrArg (outputBlock data point) (pack claims ⟨j, left.trans_eq (by simp)⟩)

/-- **Claim-by-claim agreement gives the host's member premise.** If every claim's terminal is
its summand at every host point, with the honest blocks, then the members that the port
reduction transports along `same` satisfy `Hosted.MemberTermsAgree`.

Read `same` as the proof that the claims have the host's shapes, such as `portClaims_shapes`. -/
theorem memberTermsAgree_of_claims {shape : NativeShape} (native : NativePart O shape)
    (claims : List (HostedClaim O)) {shapes : List MemberShape}
    (same : claimShapes claims = shapes)
    (agree : ∀ data (point : Fin (hostRounds shape shapes) → F128), ∀ c ∈ claims,
      ClaimTermAgrees data point (List.ofFn (native.values data (tailPoint shape.rounds point)))
        (honestBlocks data point claims) c) :
    MemberTermsAgree native (same ▸ claimMembers claims : Hosted.HostedMembers O shapes) := by
  subst same
  intro member defers data point
  have listed : claims[member.val]'(by simpa [claimShapes] using member.isLt) ∈ claims :=
    List.getElem_mem _
  have agrees := agree data point _ listed
  rw [← pack claims member, ← honest_blocks shape claims data point] at agrees
  exact agrees defers

end BinaryJoltQed.Piop.Reduce.Ports.Ported
