import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.DeferredFamily

/-!
# The cycle stage's family claims as production counts them

Production Rust never materializes a deferred family's claims. It keeps each family's sent values,
draws one coefficient per value, and checks the families directly at the terminal. The model
follows it: a deferred family is its values (`DeferredFamily`). This file states the values and
counts production uses, and proves that the model's family has exactly those values, in that
order. No premise is needed.

## What Rust does

* `FamilyClaims::split_ordered` sorts the groups by code. It keeps each group's claims, moves its
  deferred families aside, and records the pair of counts $(t, d)$: the group's claims, and the
  total `claim_count` of its deferred families
  (`family/claims.rs::FamilyClaims::split_ordered`).
* `claim_count` is the length of the family's `values`
  (`stages/reduce/ports/batch/deferred.rs::DeferredPortFamily::claim_count`).
* The family member draws, for each group in order, $t$ coefficients and then $d$ coefficients
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::bind`).
* Its input claim pairs the regular coefficients with the claims' values, and the deferred
  coefficients with the families' `values`, in order
  (`family/hosted.rs::FamilyMember::input_claim`).

So the $k$-th coefficient drawn multiplies the $k$-th entry of `splitOrderedValues`.

## Where the model's family enters

The model's family claims are `orderedFamilyClaims` of the groups. Only these modules use it,
through `orderedFamilyClaims` and `familyOfGroups`.

* `Link/RoutedFamily.lean`: `FamilyGroup`, `orderedFamilyClaims`, `familyOfGroups`,
  `KeccakRoutedGroups.group`, `routedClaimsInFamily_of_groups`,
  `routedClaimsInFamily_projectInput`.
* `Link/DeferredFamily.lean` and this file.
* The port exit's `Binary/Proofs/ExitTensors/Groups.lean`: `exitFamily`, `exitFamily_of_mem`,
  `keccakPortRouted`, `keccakMembersFromTensors_of_fields`, `bigintPortGroup`,
  `bigintMembersFromTensors_of_fields`. They hold for any deferred claims, so they hold for
  those that `RegisteredGroup.toFamilyGroup` builds from the values.

No other module imports these files. No top statement and no ledger definition depends on them.
The ledger's `Epoch1.FamilyGroup` is a different type: a family's tag, with its counts.

## Main definitions

* `sortedGroups`: the registered groups in code order.
* `splitOrderedValues`: the values production pairs with the family coefficients, in draw order.
* `splitOrderedSchedule`: production's draw schedule, one pair of counts per group.

## Main statements

* `orderedFamilyClaims_values`: the model's family values are production's values.
* `orderedFamilyClaims_length`: the model's family size is the schedule's total.
* `familyOfGroups_value`: claim `i` of the model's family has production's `i`-th value.
* `KeccakRoutedGroups.registered_values`: the Keccak group's values are the early, GKR and port
  claims' values, then the deferred Keccak port families' values.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle} {view : Cycles.SizedTable logT O}

/-- **The groups in code order**, a stable sort, as `split_ordered` and `ordered` both sort them.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::split_ordered` -/
def sortedGroups (groups : List (RegisteredGroup view)) : List (RegisteredGroup view) :=
  groups.mergeSort fun first second => decide (first.code ≤ second.code)

/-- **The values production pairs with the family coefficients**, in draw order: for each group in
code order, its claims' values, then each deferred family's `values`.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::split_ordered`,
`family/hosted.rs::FamilyMember::input_claim` -/
def splitOrderedValues (groups : List (RegisteredGroup view)) : List F128 :=
  (sortedGroups groups).flatMap fun group =>
    group.claims.map (·.value) ++ group.familyValues.flatten

/-- **Production's draw schedule**: for each group in code order, the number of its claims and the
total number of its deferred families' values.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::split_ordered` -/
def splitOrderedSchedule (groups : List (RegisteredGroup view)) : List (ℕ × ℕ) :=
  (sortedGroups groups).map fun group =>
    (group.claims.length, (group.familyValues.map List.length).sum)

/-- **Sorting commutes with forgetting the families.** The cycle stage's groups, sorted, are the
sorted registered groups' cycle stage groups. -/
theorem sortedGroups_toFamilyGroup (groups : List (RegisteredGroup view)) :
    (sortedGroups groups).map RegisteredGroup.toFamilyGroup =
      (groups.map RegisteredGroup.toFamilyGroup).mergeSort
        fun first second => decide (first.code ≤ second.code) :=
  List.map_mergeSort fun _ _ _ _ => rfl

/-- **The model's family claims, group by group**: for each registered group in code order, its
claims, then its families' claims. -/
theorem orderedFamilyClaims_registered (groups : List (RegisteredGroup view)) :
    orderedFamilyClaims (groups.map RegisteredGroup.toFamilyGroup) =
      (sortedGroups groups).flatMap fun group =>
        group.claims ++ group.families.flatMap DeferredFamily.claims := by
  rw [orderedFamilyClaims, ← sortedGroups_toFamilyGroup, List.flatMap_map]
  rfl

/-- **The model's family values are production's values**, in draw order. -/
theorem orderedFamilyClaims_values (groups : List (RegisteredGroup view)) :
    (orderedFamilyClaims (groups.map RegisteredGroup.toFamilyGroup)).map (·.value) =
      splitOrderedValues groups := by
  rw [orderedFamilyClaims_registered, splitOrderedValues, List.map_flatMap]
  refine List.flatMap_congr fun group _ => ?_
  rw [List.map_append, ← group.toFamilyGroup_deferred_values]
  rfl

/-- **The model's family size is the schedule's total**: the sum of $t + d$ over the groups. -/
theorem orderedFamilyClaims_length (groups : List (RegisteredGroup view)) :
    (orderedFamilyClaims (groups.map RegisteredGroup.toFamilyGroup)).length =
      ((splitOrderedSchedule groups).map fun counts => counts.1 + counts.2).sum := by
  rw [← List.length_map (f := (·.value)), orderedFamilyClaims_values]
  simp only [splitOrderedValues, splitOrderedSchedule, List.length_flatMap, List.length_append,
    List.length_map, List.length_flatten, List.map_map]
  rfl

/-- **Claim `i` of the model's family has production's `i`-th value.**

How to read it. `familyOfGroups` indexes the family claims as the cycle stage does. Production
multiplies its `i`-th drawn coefficient by the `i`-th entry of `splitOrderedValues`. -/
theorem familyOfGroups_value {n : ℕ} (groups : List (RegisteredGroup view))
    (familySize_eq : (orderedFamilyClaims (groups.map RegisteredGroup.toFamilyGroup)).length = n)
    (index : Fin n) :
    (familyOfGroups _ familySize_eq index).value =
      (splitOrderedValues groups)[index.val]'(by
        rw [← orderedFamilyClaims_values, List.length_map, familySize_eq]
        exact index.isLt) := by
  simp only [familyOfGroups, ← orderedFamilyClaims_values, List.getElem_map]
  rfl

/-- **The Keccak group's values**: the early claims' values, the GKR claims' values and the port
claims' values, then the values of the deferred Keccak port families.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak` -/
theorem KeccakRoutedGroups.registered_values (routed : KeccakRoutedGroups view)
    (families : List (DeferredFamily view)) :
    (routed.registered families).claims.map (·.value) ++
        (routed.registered families).familyValues.flatten =
      (routed.partitions.flatMap fun endpoint =>
          endpoint.claims.map EarlyTensorClaim.toCycles).map (·.value) ++
        routed.gkr.map (·.value) ++ routed.ports.map (·.value) ++
        (families.map DeferredFamily.values).flatten := by
  simp only [KeccakRoutedGroups.registered, RegisteredGroup.familyValues, toRouted_claims,
    List.map_append, List.append_assoc]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
