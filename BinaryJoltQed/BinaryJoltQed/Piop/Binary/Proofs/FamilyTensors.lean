import BinaryJoltQed.Piop.Binary.Proofs.CycleCover

/-!
# The members' outputs from true tensor claims, family by family

`MembersFromTensors` asks that true tensor claims of the cycle reduction give every member's
outputs. Rust builds the tensor claims family by family in
`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims`. The port claims come from
`PortClaims::new_fused` and join the Keccak and Xbigint claims (`PortClaims::join`). The crossing
claims become the straddle group (`FamilyClaims::extend_straddles`).

This file splits `MembersFromTensors` along the host's member list. The earlier record claims
come first, then each listed family's block of members.
* A member with no outputs reports nothing, so its clause holds: `memberFromTensors_of_silent`.
* The earlier record claims and each family's members with outputs are one named fact each.
* The named facts together give `MembersFromTensors`: `membersFromTensors_of_families`.

## Main definitions

* `MemberFromTensors`: one member's clause.
* `portOwner`: the family whose block holds a position of the port members.
* `RecordMembersFromTensors`, `FamilyMembersFromTensors`: the named facts.
* `KeccakMembersFromTensors`, `BigintMembersFromTensors`, `CrossingMembersFromTensors`: the
  named fact of each family of the two-family exit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Hosted
open Reduce.Cycles (TableView BatchShape ConfiguredInput)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

variable {admitted : Verifier.Admitted} {O : OracleBundle} {X : Type}
  {view : TableView admitted O} {sh : BatchShape admitted} {shape : NativeShape}
  {shapes : List MemberShape}

section Member

/-- **One member's outputs from true tensor claims.** If every tensor claim of `project x` is
true, the member `member` of the host reports its true outputs at its own point.

How to read it. It is the clause of `MembersFromTensors` for one member. -/
def MemberFromTensors (project : X → ConfiguredInput view sh) (host : X → HostOutput shape shapes)
    (members : X → HostedMembers O shapes) (data : O.Data) (member : Fin shapes.length) : Prop :=
  ∀ x, (∀ i, ∑ j, ∑ z, ((project x).family i).weight j z * view.cells data j z =
      ((project x).family i).value) →
    (host x).2.2.2.1 member =
      (members x member).outputs data (tailPoint (shapes.get member).windowLength (host x).1)

/-- **Every member's clause gives `MembersFromTensors`.** -/
theorem membersFromTensors_of_each {project : X → ConfiguredInput view sh}
    {host : X → HostOutput shape shapes} {members : X → HostedMembers O shapes} {data : O.Data}
    (each : ∀ member, MemberFromTensors project host members data member) :
    MembersFromTensors project host members data :=
  fun x claims member => each member x claims

/-- **A member without outputs reports its true outputs.** Both sides are the empty vector.

Why the premise is there. `silent` says the member's shape has no outputs. In today's port
families only the first member of a family has outputs.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
theorem memberFromTensors_of_silent (project : X → ConfiguredInput view sh)
    (host : X → HostOutput shape shapes) (members : X → HostedMembers O shapes) (data : O.Data)
    (member : Fin shapes.length) (silent : (shapes.get member).outputCount = 0) :
    MemberFromTensors project host members data member := by
  intro x _
  funext k
  exact absurd k.isLt (by omega)

end Member

section Owner

variable {S : Type} (contracts : PortId → PortFamilyContract O S)

/-- **The family whose block holds a position of the port members.** The port members are the
blocks of the listed families, in list order. `portOwner ids k` names the family of the `k`-th
port member, and is `none` past the last block.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def portOwner : List PortId → ℕ → Option PortId
  | [], _ => none
  | id :: rest, k =>
    if k < (contracts id).shapes.length then some id
    else portOwner rest (k - (contracts id).shapes.length)

/-- **Every port member has an owner.** A position without an owner is past the last block. -/
theorem portShapes_length_le_of_portOwner (ids : List PortId) (k : ℕ)
    (none : portOwner contracts ids k = none) : (portShapes contracts ids).length ≤ k := by
  induction ids generalizing k with
  | nil => simp [portShapes]
  | cons id rest ih =>
    simp only [portOwner] at none
    split at none
    · exact absurd none (Option.some_ne_none id)
    · have := ih _ none
      simp only [portShapes, List.flatMap_cons, List.length_append] at this ⊢
      omega

end Owner

section Facts

variable {S : Type} (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  (preceding : List (HostedClaim O))
  (project : X → ConfiguredInput view sh)
  (host : X → HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
  (members : X → HostedMembers O (claimShapes preceding ++ portShapes contracts ids))
  (data : O.Data)

/-- **True tensor claims give the earlier record members' outputs.** Each earlier record claim
with outputs reports its true outputs.

How to read it. The earlier record claims are the first `preceding.length` members.

Why it is a named fact. Rust's record claims enter the cycle reduction through the integer,
binary and arithmetic groups of `family_claims`. `recordMembersFromTensors_of_records` proves it
from each record kind's weight law, `RecordTensors.Reads`.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
def RecordMembersFromTensors : Prop :=
  ∀ member : Fin (claimShapes preceding ++ portShapes contracts ids).length,
    member.val < preceding.length →
    0 < ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount →
    MemberFromTensors project host members data member

/-- **True tensor claims give one family's members' outputs.** Each member with outputs in the
block of the family `id` reports its true outputs.

How to read it. A member past the earlier record claims sits in the block that `portOwner`
names. The fact covers the members of `id`'s block.

Why it is a named fact. Rust turns a family's port endpoints into tensor claims in
`PortClaims::new_fused`. Whether those claims fix the member's outputs depends on the family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::new_fused` -/
def FamilyMembersFromTensors (id : PortId) : Prop :=
  ∀ member : Fin (claimShapes preceding ++ portShapes contracts ids).length,
    preceding.length ≤ member.val →
    portOwner contracts ids (member.val - preceding.length) = some id →
    0 < ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount →
    MemberFromTensors project host members data member

/-- **The named facts give `MembersFromTensors`.** The earlier record members and every family's
members report their true outputs. Members without outputs need no fact.

Why each premise is there. `records` covers the earlier record claims. `families` covers each
family's block. A family that is not listed owns no block, so its fact holds vacuously. -/
theorem membersFromTensors_of_families
    (records : RecordMembersFromTensors contracts ids preceding project host members data)
    (families : ∀ id, FamilyMembersFromTensors contracts ids preceding project host members data
      id) :
    MembersFromTensors project host members data := by
  refine membersFromTensors_of_each fun member => ?_
  by_cases silent : ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount = 0
  · exact memberFromTensors_of_silent project host members data member silent
  have spoken := Nat.pos_of_ne_zero silent
  by_cases early : member.val < preceding.length
  · exact records member early spoken
  cases owner : portOwner contracts ids (member.val - preceding.length) with
  | none =>
    have past := portShapes_length_le_of_portOwner contracts ids _ owner
    have bound := member.isLt
    simp only [List.length_append, claimShapes, List.length_map] at bound
    omega
  | some id => exact families id member (by omega) owner spoken

end Facts

section TwoFamily

variable {S : Type} (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  (preceding : List (HostedClaim O))
  (project : X → ConfiguredInput view sh)
  (host : X → HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
  (members : X → HostedMembers O (claimShapes preceding ++ portShapes contracts ids))
  (data : O.Data)

/-- **True tensor claims give the Keccak port family's members' outputs.**

Why it is a named fact. Rust appends the Keccak port claims to the Keccak record and shard
claims (`PortClaims::join`), and registers them once with `FamilyClaims::extend_keccak`. That
the routed claims fix the Keccak port member's fields is not yet proved.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak` -/
abbrev KeccakMembersFromTensors (sponge : Bool) : Prop :=
  FamilyMembersFromTensors contracts ids preceding project host members data (.keccak sponge)

/-- **True tensor claims give the Xbigint port family's members' outputs.**

Why it is a named fact. Rust appends the Xbigint port claims to the advice and bridge claims
(`PortClaims::join`), and registers them once with `FamilyClaims::extend_bigint`. That those
claims fix the Xbigint port member's fields is not yet proved.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_bigint` -/
abbrev BigintMembersFromTensors (flavour : Fin 10) : Prop :=
  FamilyMembersFromTensors contracts ids preceding project host members data (.bigint flavour)

/-- **True tensor claims give the crossing families' members' outputs.** Every family other
than the Keccak and the Xbigint family is a crossing family.

Why it is a named fact. Rust takes the crossing claims out of the port claims
(`PortClaims::take_straddles`) and registers them as the straddle group
(`FamilyClaims::extend_straddles`). That those claims fix the crossing members' fields is not
yet proved.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_straddles` -/
def CrossingMembersFromTensors (sponge : Bool) (flavour : Fin 10) : Prop :=
  ∀ id, id ≠ .keccak sponge → id ≠ .bigint flavour →
    FamilyMembersFromTensors contracts ids preceding project host members data id

/-- **The two-family exit's members from true tensor claims.** The earlier record members, the
Keccak family, the Xbigint family and the crossing families together give `MembersFromTensors`.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
theorem membersFromTensors_two_family (sponge : Bool) (flavour : Fin 10)
    (records : RecordMembersFromTensors contracts ids preceding project host members data)
    (keccak : KeccakMembersFromTensors contracts ids preceding project host members data sponge)
    (bigint : BigintMembersFromTensors contracts ids preceding project host members data flavour)
    (crossing : CrossingMembersFromTensors contracts ids preceding project host members data
      sponge flavour) :
    MembersFromTensors project host members data := by
  refine membersFromTensors_of_families contracts ids preceding project host members data records
    fun id => ?_
  by_cases isKeccak : id = .keccak sponge
  · exact isKeccak ▸ keccak
  by_cases isBigint : id = .bigint flavour
  · exact isBigint ▸ bigint
  exact crossing id isKeccak isBigint

end TwoFamily

end BinaryJoltQed.Piop.Binary
