import BinaryJoltQed.Piop.Binary.Proofs.ExitTensors.Fields

/-!
# The port exit's family claims from Rust's groups, Keccak and Xbigint

The port exit takes its family claims as a function `family` of the earlier output and the port
packet. This file builds that function as Rust does: from the registered groups, in Rust's order
(`familyOfGroups`). It then places each ported family's field claims in its group.

## What Rust does

* The port batch builds the port claims with `PortClaims::new_fused`
  (`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims`).
* `PortClaims::join` appends the Keccak port claims to the routed Keccak claims, and the Xbigint
  port claims to the advice and bridge claims
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::join`).
* `extend_keccak` registers the routed claims as the Keccak group, and `extend_bigint` registers
  the Xbigint claims as the Xbigint group
  (`family/claims.rs::FamilyClaims::extend_keccak`,
  `family/claims.rs::FamilyClaims::extend_bigint`).

## Main definitions

* `exitFamily`: the exit's family claims from groups.
* `keccakPortRouted`: the Keccak routed claims whose port part is the field claims.
* `bigintPortGroup`: the Xbigint group whose tail is the field claims.

## Main statements

* `keccakMembersFromTensors_of_fields`: `KeccakMembersFromTensors` for these claims.
* `bigintMembersFromTensors_of_fields`: `BigintMembersFromTensors` for these claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Hosted
open Reduce.Cycles (SizedTable TableView BatchShape ConfiguredInput TensorClaim familySize)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open Reduce.Ports.Ported (FamilyGroup orderedFamilyClaims familyOfGroups mem_orderedFamilyClaims
  KeccakRoutedGroups KeccakEarlyEndpoint)
open BinaryJoltQed.Piop.Ports (PortId)

variable {admitted : Verifier.Admitted} {O : OracleBundle} {S A : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId} {sh : BatchShape admitted}

section Family

variable {logT : ℕ} {view : SizedTable logT O}

/-- **The exit's family claims from registered groups.** At the earlier output `a` and the port
packet `out`, the claims are those of the groups `groups a out`, in Rust's order.

Why `size` is there. The cycle stage fixes how many coefficients the family member draws, `n`
(`familySize` of its batch shape). Rust draws one per ordered claim.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::ordered` -/
def exitFamily {n : ℕ} (groups : A → PortOutput contracts ids → List (FamilyGroup view))
    (size : ∀ a out, (orderedFamilyClaims (groups a out)).length = n) :
    A → PortOutput contracts ids → Fin n → TensorClaim view :=
  fun a out => familyOfGroups (groups a out) (size a out)

/-- **A claim of a registered group is one of the exit's family claims.** -/
theorem exitFamily_of_mem {n : ℕ} {groups : A → PortOutput contracts ids → List (FamilyGroup view)}
    {size : ∀ a out, (orderedFamilyClaims (groups a out)).length = n}
    {a : A} {out : PortOutput contracts ids} {group : FamilyGroup view}
    (registered : group ∈ groups a out) {claim : TensorClaim view} (listed : claim ∈ group.claims) :
    ∃ i, exitFamily groups size a out i = claim := by
  obtain ⟨index, found⟩ := List.mem_iff_get.1 (mem_orderedFamilyClaims registered listed)
  exact ⟨Fin.cast (size a out) index, by simpa [exitFamily, familyOfGroups] using found⟩

end Family

/-! The Keccak and Xbigint groups read the table at an admitted statement: the port family's
field claims (`FieldTensors`) and the cycle reduction's input (`ConfiguredInput`) are stated
there. -/

variable {view : TableView admitted O}

section Keccak

/-- **The Keccak routed claims with the port family's field claims as their port part.** The
early and GKR claims and the deferred port claims come from the earlier output `a`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join` -/
def keccakPortRouted (early : A → List (KeccakEarlyEndpoint view))
    (gkr deferred : A → List (TensorClaim view)) {sponge : Bool}
    (fields : FieldTensors contracts ids view (.keccak sponge)) (a : A)
    (out : PortOutput contracts ids) : KeccakRoutedGroups view :=
  ⟨early a, gkr a, fields.claims out, deferred a⟩

/-- **True tensor claims give the Keccak port family's member outputs.** Let the exit's family
claims come from groups that hold the Keccak group of `keccakPortRouted`. Then
`KeccakMembersFromTensors` holds on the linked exit outputs.

Why each premise is there.
* `nodup`, `restSilent`: only the family's first member has outputs.
* `reads`: the field weights compute the first member's outputs.
* `registered`: the Keccak link registered its group (`extend_keccak`).
* `family_eq`: the cycle reduction's input reads the exit's family claims.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak` -/
theorem keccakMembersFromTensors_of_fields {shape : NativeShape} {preceding : List (HostedClaim O)}
    (nodup : ids.Nodup) {sponge : Bool}
    (restSilent : ∀ s ∈ (contracts (.keccak sponge)).shapes.tail, s.outputCount = 0)
    (fields : FieldTensors contracts ids view (.keccak sponge)) (reads : fields.Reads shape preceding)
    (early : A → List (KeccakEarlyEndpoint view)) (gkr deferred : A → List (TensorClaim view))
    (groups : A → PortOutput contracts ids → List (FamilyGroup view))
    (size : ∀ a out, (orderedFamilyClaims (groups a out)).length = familySize sh)
    (registered : ∀ a out, (keccakPortRouted early gkr deferred fields a out).group ∈ groups a out)
    (project : LinkedExitOutput contracts ids A shape preceding → ConfiguredInput view sh)
    (family_eq : ∀ x, (project x).family = exitFamily groups size x.val.1 x.val.2.1)
    (statement : A → S) (data : O.Data) :
    KeccakMembersFromTensors contracts ids preceding project (fun x => x.val.2.2)
      (fun x => membersAt contracts ids preceding (statement x.val.1) x.val.2.1.draws) data sponge :=
  familyMembersFromTensors_of_fields contracts nodup restSilent fields reads project statement data
    fun x claim listed => by
      rw [family_eq]
      refine exitFamily_of_mem (registered x.val.1 x.val.2.1) ?_
      simp only [KeccakRoutedGroups.group, KeccakRoutedGroups.toRouted_claims]
      exact List.mem_append_right _ listed

end Keccak

section Bigint

/-- **The Xbigint group with the port family's field claims at its tail.** The advice and bridge
claims `before` and the deferred claims come from the earlier output `a`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_bigint` -/
def bigintPortGroup (before deferred : A → List (TensorClaim view)) {flavour : Fin 10}
    (fields : FieldTensors contracts ids view (.bigint flavour)) (a : A)
    (out : PortOutput contracts ids) : FamilyGroup view :=
  ⟨Full.FamilyKind.code .bigint, before a ++ fields.claims out, deferred a⟩

/-- **True tensor claims give the Xbigint port family's member outputs.** Let the exit's family
claims come from groups that hold the Xbigint group of `bigintPortGroup`. Then
`BigintMembersFromTensors` holds on the linked exit outputs.

Why each premise is there. They are those of `keccakMembersFromTensors_of_fields`, with the
Xbigint group in place of the Keccak group.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_bigint` -/
theorem bigintMembersFromTensors_of_fields {shape : NativeShape} {preceding : List (HostedClaim O)}
    (nodup : ids.Nodup) {flavour : Fin 10}
    (restSilent : ∀ s ∈ (contracts (.bigint flavour)).shapes.tail, s.outputCount = 0)
    (fields : FieldTensors contracts ids view (.bigint flavour))
    (reads : fields.Reads shape preceding) (before deferred : A → List (TensorClaim view))
    (groups : A → PortOutput contracts ids → List (FamilyGroup view))
    (size : ∀ a out, (orderedFamilyClaims (groups a out)).length = familySize sh)
    (registered : ∀ a out, bigintPortGroup before deferred fields a out ∈ groups a out)
    (project : LinkedExitOutput contracts ids A shape preceding → ConfiguredInput view sh)
    (family_eq : ∀ x, (project x).family = exitFamily groups size x.val.1 x.val.2.1)
    (statement : A → S) (data : O.Data) :
    BigintMembersFromTensors contracts ids preceding project (fun x => x.val.2.2)
      (fun x => membersAt contracts ids preceding (statement x.val.1) x.val.2.1.draws) data
      flavour :=
  familyMembersFromTensors_of_fields contracts nodup restSilent fields reads project statement data
    fun x claim listed => by
      rw [family_eq]
      exact exitFamily_of_mem (registered x.val.1 x.val.2.1) (List.mem_append_right _ listed)

end Bigint

end BinaryJoltQed.Piop.Binary
