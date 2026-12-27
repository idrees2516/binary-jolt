import BinaryJoltQed.Piop.Binary.Proofs.FamilyTensors

/-!
# Families that own no members give their outputs vacuously

`FamilyMembersFromTensors id` asks that true tensor claims fix the outputs of the members in the
block of the family `id`. A family that the batch does not list owns no block, so the fact
holds with nothing to prove. This file proves that, and applies it to the crossing families of
the two-family exit.

The two-family exit lists the Keccak family and one Xbigint family
(`PortInventory.holds_checked_of_keccak_bigint`). Every other family is a crossing family, and
none of them is listed. So `CrossingMembersFromTensors` holds there:
`crossingMembersFromTensors_of_listed`. In Rust a family that is not occupied sends no
endpoint, so the cycle reduction receives no claim for it
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::build`).

## Main results

* `portOwner_mem`: the family that owns a port member is listed.
* `familyMembersFromTensors_of_unlisted`: an unlisted family's fact holds.
* `crossingMembersFromTensors_of_listed`: the crossing families' fact, when only the Keccak and
  the Xbigint family are listed.
* `membersFromTensors_of_keccak_bigint`: `MembersFromTensors` for such a batch from the record,
  Keccak and Xbigint facts alone.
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

section Owner

variable {S : Type} (contracts : PortId → PortFamilyContract O S)

/-- **The family that owns a port member is listed.** If `portOwner ids k` names the family
`id`, then `id` is one of `ids`.

How to read it. `portOwner` walks the listed families' blocks in order. It can only return a
family it walks past.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem portOwner_mem (ids : List PortId) (k : ℕ) (id : PortId)
    (owner : portOwner contracts ids k = some id) : id ∈ ids := by
  induction ids generalizing k with
  | nil => simp [portOwner] at owner
  | cons head rest ih =>
    simp only [portOwner] at owner
    split at owner
    · cases owner
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ owner)

end Owner

section Facts

variable {S : Type} (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  (preceding : List (HostedClaim O))
  (project : X → ConfiguredInput view sh)
  (host : X → HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
  (members : X → HostedMembers O (claimShapes preceding ++ portShapes contracts ids))
  (data : O.Data)

/-- **An unlisted family's members give their outputs.** A family that the batch does not list
owns no port member, so its fact holds.

Why the premise is there. `unlisted` says `id` is not among the batch's families. -/
theorem familyMembersFromTensors_of_unlisted (id : PortId) (unlisted : id ∉ ids) :
    FamilyMembersFromTensors contracts ids preceding project host members data id :=
  fun _ _ owner _ => absurd (portOwner_mem contracts ids _ id owner) unlisted

/-- **The crossing families' members give their outputs when only two families are listed.**
If every listed family is the Keccak family or the Xbigint family, no crossing family owns a
member. So `CrossingMembersFromTensors` holds.

Why the premise is there. `listed` says the batch lists the Keccak and the Xbigint family only,
as the two-family exit does.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::build` -/
theorem crossingMembersFromTensors_of_listed (sponge : Bool) (flavour : Fin 10)
    (listed : ∀ id ∈ ids, id = .keccak sponge ∨ id = .bigint flavour) :
    CrossingMembersFromTensors contracts ids preceding project host members data sponge
      flavour := by
  intro id notKeccak notBigint
  refine familyMembersFromTensors_of_unlisted contracts ids preceding project host members data
    id fun mem => ?_
  rcases listed id mem with same | same
  · exact notKeccak same
  · exact notBigint same

/-- **The members of a Keccak and Xbigint batch from true tensor claims.** If the batch lists only
the Keccak and the Xbigint family, the record, Keccak and Xbigint facts give
`MembersFromTensors`.

Why each premise is there. `listed` makes the crossing fact hold. `records`, `keccak` and
`bigint` are the named facts that remain.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
theorem membersFromTensors_of_keccak_bigint (sponge : Bool) (flavour : Fin 10)
    (listed : ∀ id ∈ ids, id = .keccak sponge ∨ id = .bigint flavour)
    (records : RecordMembersFromTensors contracts ids preceding project host members data)
    (keccak : KeccakMembersFromTensors contracts ids preceding project host members data sponge)
    (bigint : BigintMembersFromTensors contracts ids preceding project host members data
      flavour) :
    MembersFromTensors project host members data :=
  membersFromTensors_two_family contracts ids preceding project host members data sponge flavour
    records keccak bigint
    (crossingMembersFromTensors_of_listed contracts ids preceding project host members data sponge
      flavour listed)

end Facts

end BinaryJoltQed.Piop.Binary
