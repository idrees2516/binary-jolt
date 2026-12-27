import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.RoutedFamily

/-!
# A deferred port family as production keeps it

Production Rust never turns a deferred port family into tensor claims. It keeps the family's sent
`values`, draws one coefficient per value, and checks the family at the terminal. This file states
a deferred family as its values and one read weight per value. Its claims are then its values by
construction, with no premise.

## What Rust does

* A deferred family keeps its sent `values`; `claim_count` is their number
  (`stages/reduce/ports/batch/deferred.rs::DeferredPortFamily::claim_count`).
* `split_ordered` keeps the deferred families whole, and counts their values
  (`family/claims.rs::FamilyClaims::split_ordered`).
* Each value is the claimed sum of one field read. The terminal evaluates these reads at the
  final point (`batch/deferred.rs::evaluate_deferred_ports`).

## How to read the model

`DeferredFamily.weight index` is the cell weight of the read behind the value at `index`. It is
an input: no statement here ties it to Rust's read geometry. It is not a claim: Rust counts the
family's claims as its values
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/deferred.rs::claim_count`).
The model pairs the weight with the value so the cycle stage can index it.
`RegisteredGroup` is one registered group with its deferred families kept whole.
`RegisteredGroup.toFamilyGroup` gives the cycle stage's `FamilyGroup`, one claim per value.

## Main definitions

* `DeferredFamily`, `DeferredFamily.claims`: a deferred family, and its claims in value order.
* `RegisteredGroup`, `RegisteredGroup.toFamilyGroup`: a registered group with its families.
* `KeccakRoutedGroups.registered`: the Keccak group with its deferred port families.

## Main statements

* `DeferredFamily.claims_values`: a family's claims carry its values, in order.
* `KeccakRoutedGroups.registered_claims`: the Keccak group's claims are the routed claims.
* `routedClaimsInFamily_of_registered`: a family built from registered groups that hold the
  Keccak group meets `RoutedClaimsInFamily`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle} {view : Cycles.SizedTable logT O}

/-- **A deferred port family**: its sent values, and the cell weight of the read behind each.

How to read it. `values` is what the prover sends, in field order. `weight index` is the cell
weight $\hat\omega(j, z)$ of the read whose claimed sum is the value at `index`. Weights past the
last value are never used.

`weight` is an input. No statement here ties it to the weight that Rust's segment and span pass
applies from the family's geometry, segment widths and scales
(`batch/deferred.rs::DeferredPortFamily::evaluate_with_scratch`). That statement belongs with a
model of the fused pass, beside `FamilyTerminal.lean`, and is not yet written.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/deferred.rs::DeferredPortFamily` -/
structure DeferredFamily (view : Cycles.SizedTable logT O) where
  /-- The sent values, in field order. -/
  values : List F128
  /-- The cell weight of the read behind the value at each index, an input of the model. -/
  weight : ℕ → Fin (2 ^ logT) → Fin (256 * 2 ^ view.logCommittedSheets) → F128

namespace DeferredFamily

variable (family : DeferredFamily view)

/-- **The family's claims**, one per sent value: the value with the weight of its read.

Rust never builds this list. It is the model's way to index the family's reads. -/
def claims : List (Cycles.TensorClaim view) :=
  family.values.mapIdx fun index value => ⟨family.weight index, value⟩

/-- **A family has one claim per sent value.** `claim_count` counts the values.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/deferred.rs::claim_count` -/
@[simp] theorem claims_length : family.claims.length = family.values.length := by
  simp [claims]

/-- **A family's claims carry its values**, in order. No premise is needed: the claims are built
from the values. -/
@[simp] theorem claims_values : family.claims.map (·.value) = family.values := by
  refine List.ext_getElem (by simp) fun index _ _ => ?_
  simp [claims]

end DeferredFamily

/-- **One registered group, with its deferred families kept whole**: its catalogue code, its
tensor claims, and its deferred port families in registration order.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims` -/
structure RegisteredGroup (view : Cycles.SizedTable logT O) where
  /-- The family's catalogue code. -/
  code : ℕ
  /-- The group's tensor claims, in registration order. -/
  claims : List (Cycles.TensorClaim view)
  /-- The group's deferred port families, in registration order. -/
  families : List (DeferredFamily view)

namespace RegisteredGroup

/-- **The cycle stage's group**: the group's claims, then one claim per deferred value. -/
def toFamilyGroup (group : RegisteredGroup view) : FamilyGroup view :=
  ⟨group.code, group.claims, group.families.flatMap DeferredFamily.claims⟩

/-- **The deferred values of a group**: each family's `values`, in registration order. -/
def familyValues (group : RegisteredGroup view) : List (List F128) :=
  group.families.map DeferredFamily.values

/-- **The group's deferred claims carry its families' values**, in order. -/
theorem toFamilyGroup_deferred_values (group : RegisteredGroup view) :
    group.toFamilyGroup.deferred.map (·.value) = group.familyValues.flatten := by
  simp [toFamilyGroup, familyValues, List.map_flatMap, List.flatten_eq_flatMap,
    List.flatMap_map]

end RegisteredGroup

namespace KeccakRoutedGroups

/-- **The Keccak group with its deferred port families**: the routed claims under the Keccak code.

How to read it. `families` are the deferred Keccak port families that the port batch keeps.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak` -/
def registered (routed : KeccakRoutedGroups view) (families : List (DeferredFamily view)) :
    RegisteredGroup view :=
  ⟨Full.FamilyKind.code .keccak, routed.toRouted.claims, families⟩

/-- **The Keccak group's claims are the routed claims**, and its code is the Keccak code. -/
theorem registered_claims (routed : KeccakRoutedGroups view)
    (families : List (DeferredFamily view)) :
    (routed.registered families).toFamilyGroup.claims = routed.group.claims ∧
      (routed.registered families).toFamilyGroup.code = routed.group.code :=
  ⟨rfl, rfl⟩

end KeccakRoutedGroups

/-- **Each routed claim is a family claim**, when the family is built from registered groups that
hold the Keccak group.

Why each premise is there. `registered`: the Keccak link registered its group. `family_eq`: the
cycle stage's family claims are those of the groups, in Rust's order. -/
theorem routedClaimsInFamily_of_registered {n : ℕ} (family : Fin n → Cycles.TensorClaim view)
    (routed : KeccakRoutedGroups view)
    (families : List (DeferredFamily view)) (groups : List (RegisteredGroup view))
    (registered : routed.registered families ∈ groups)
    (familySize_eq : (orderedFamilyClaims (groups.map RegisteredGroup.toFamilyGroup)).length = n)
    (family_eq : family = familyOfGroups (groups.map RegisteredGroup.toFamilyGroup)
      familySize_eq) :
    RoutedClaimsInFamily view family routed.toRouted := by
  intro claim listed
  obtain ⟨index, found⟩ := List.mem_iff_get.1 (mem_orderedFamilyClaims
    (List.mem_map_of_mem (f := RegisteredGroup.toFamilyGroup) registered) (claim := claim) listed)
  exact ⟨Fin.cast familySize_eq index, by rw [family_eq]; simpa [familyOfGroups] using found⟩

end BinaryJoltQed.Piop.Reduce.Ports.Ported
