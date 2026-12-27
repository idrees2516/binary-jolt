import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.RoutedClaims
import BinaryJoltQed.Spec.Full.Defs.Registration

/-!
# The cycle stage's family claims from Rust's groups

The cycle reduction takes its family claims as a free field (`Cycles.Upstream.family`). This file
builds them as Rust does, from the groups its producers register. The Keccak link stage's routed
claims then lie among them, so `RoutedClaimsInFamily` holds by membership.

## What Rust does

* Each producer registers one group of tensor claims under its family's catalogue code. The
  Keccak link registers its routed claims as the Keccak group, and its deferred port families
  apart (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak`;
  `crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims`).
* Before that, the port batch appends the Keccak port claims to the routed claims, and the
  deferred Keccak port families to its deferred list
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join`).
* `FamilyClaims::ordered` sorts the groups by code. It lists each group's claims, then the
  claims of its deferred families
  (`family/claims.rs::FamilyClaims::ordered`).

## How to read the model

`FamilyGroup.deferred` lists one claim per sent value of the group's deferred families. Rust
never materializes these claims: it keeps the values and checks the reads at the terminal.
`RegisteredGroup.toFamilyGroup` (`DeferredFamily.lean`) builds this field from the values. The
size law `familySize_eq` says that the cycle stage draws one coefficient per listed claim.

## What the early opening still takes

With `KeccakLinkInputs.sentOutputsAreColumns`, `KeccakLinkInputs.flagColumn_eq_keccakFlagBit`
and this file, the early opening of a Keccak partition takes these premises.

* `member`: the partition is a routed partition. The Keccak link stage supplies it.
* `passed`: the checks Rust makes at once pass. The verifier run supplies it.
* `holds`: the cycle reduction's family claims are true. The cycle reduction's soundness gives
  it through `InputClaimsHold.familyClaimsHold`.
* `registered`, `familySize_eq`, `family_eq`: the cycle stage's family is `familyOfGroups` of
  groups that hold the Keccak group. The builder of `Cycles.Upstream` supplies them.
* `ViewReadsFlagCells`: the host's table view reads the flag cells. The host table supplies it.
* The aux reads and the block lifts are fields of `KeccakLinkInputs`. `keccakCycleReads` and
  `cornerCycleBlocks` compute them, and `cornerLinkInputs` assembles a corner's inputs.

## Main definitions

* `FamilyGroup`, `orderedFamilyClaims`, `familyOfGroups`: the groups, and the family claims in
  Rust's order.
* `KeccakRoutedGroups`, `KeccakRoutedGroups.toRouted`, `KeccakRoutedGroups.group`: the Keccak
  link's routed claims in their three parts, and the Keccak group.

## Main statements

* `KeccakRoutedGroups.toRouted_claims`: the routed claims are the early, GKR and port claims.
* `routedClaimsInFamily_of_groups`: a family built from groups that hold the Keccak group meets
  `RoutedClaimsInFamily`.
* `routedClaimsInFamily_projectInput`: the same for each record of an upstream.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle}

/-- **One registered group of family claims**: its catalogue code, its claims, and the claims of
its deferred families.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims` -/
structure FamilyGroup (view : Cycles.SizedTable logT O) where
  /-- The family's catalogue code. -/
  code : ℕ
  /-- The group's tensor claims, in registration order. -/
  claims : List (Cycles.TensorClaim view)
  /-- One claim per sent value of the group's deferred families, in Rust's order. -/
  deferred : List (Cycles.TensorClaim view)

/-- **The family claims in Rust's order**: the groups sorted by code, a stable sort, each group's
claims followed by its deferred claims.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::ordered` -/
def orderedFamilyClaims {view : Cycles.SizedTable logT O} (groups : List (FamilyGroup view)) :
    List (Cycles.TensorClaim view) :=
  (groups.mergeSort fun first second => decide (first.code ≤ second.code)).flatMap
    fun group => group.claims ++ group.deferred

/-- **The family claims as the cycle stage indexes them.** Claim `i` is the `i`-th ordered claim.

Why `familySize_eq` is there. The cycle stage fixes how many coefficients the family member
draws, `n` (`Cycles.familySize` of its batch shape). Rust draws one per ordered claim. -/
def familyOfGroups {view : Cycles.SizedTable logT O} {n : ℕ} (groups : List (FamilyGroup view))
    (familySize_eq : (orderedFamilyClaims groups).length = n) :
    Fin n → Cycles.TensorClaim view :=
  fun index => (orderedFamilyClaims groups).get (Fin.cast familySize_eq.symm index)

/-- **The Keccak link stage's routed claims, in their three parts.**

How to read it. `partitions` lists each partition's early link, in partition order. `gkr` lists
the GKR stage's routed claims. `ports` lists the Keccak port claims that the port batch appends.
`deferred` lists the claims of the deferred Keccak port families.

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::RoutedClaims`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join` -/
structure KeccakRoutedGroups (view : Cycles.SizedTable logT O) where
  /-- Each partition's early link at its endpoint, in partition order. -/
  partitions : List (KeccakEarlyEndpoint view)
  /-- The GKR stage's routed claims. -/
  gkr : List (Cycles.TensorClaim view)
  /-- The Keccak port claims. -/
  ports : List (Cycles.TensorClaim view)
  /-- The claims of the deferred Keccak port families. -/
  deferred : List (Cycles.TensorClaim view)

namespace KeccakRoutedGroups

variable {view : Cycles.SizedTable logT O} (routed : KeccakRoutedGroups view)

/-- **The routed claims after the port batch's join**: the GKR claims followed by the port
claims, after the early claims. -/
def toRouted : KeccakRoutedClaims view :=
  ⟨routed.partitions, routed.gkr ++ routed.ports⟩

/-- **The routed claims are the early claims, then the GKR claims, then the port claims.**

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::prepend_record_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join` -/
theorem toRouted_claims : routed.toRouted.claims =
    routed.partitions.flatMap (fun endpoint => endpoint.claims.map EarlyTensorClaim.toCycles) ++
      routed.gkr ++ routed.ports := by
  simp [KeccakRoutedGroups.toRouted, KeccakRoutedClaims.claims, List.append_assoc]

/-- **The Keccak group** that `extend_keccak` registers: the routed claims under the Keccak
code, with the deferred port claims.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak` -/
def group : FamilyGroup view :=
  ⟨Full.FamilyKind.code .keccak, routed.toRouted.claims, routed.deferred⟩

end KeccakRoutedGroups

/-- **A claim of a registered group is among the ordered family claims.** -/
theorem mem_orderedFamilyClaims {view : Cycles.SizedTable logT O}
    {groups : List (FamilyGroup view)} {group : FamilyGroup view} (registered : group ∈ groups)
    {claim : Cycles.TensorClaim view} (listed : claim ∈ group.claims) :
    claim ∈ orderedFamilyClaims groups :=
  List.mem_flatMap.2 ⟨group, List.mem_mergeSort.2 registered, List.mem_append_left _ listed⟩

/-- **Each routed claim is a family claim**, when the family is built from groups that hold the
Keccak group.

Why each premise is there. `registered`: the Keccak link registered its group. `family_eq`: the
cycle stage's family claims are those of the groups, in Rust's order. -/
theorem routedClaimsInFamily_of_groups {view : Cycles.SizedTable logT O} {n : ℕ}
    (family : Fin n → Cycles.TensorClaim view)
    (routed : KeccakRoutedGroups view) (groups : List (FamilyGroup view))
    (registered : routed.group ∈ groups)
    (familySize_eq : (orderedFamilyClaims groups).length = n)
    (family_eq : family = familyOfGroups groups familySize_eq) :
    RoutedClaimsInFamily view family routed.toRouted := by
  intro claim listed
  obtain ⟨index, found⟩ :=
    List.mem_iff_get.1 (mem_orderedFamilyClaims registered (claim := claim) listed)
  exact ⟨Fin.cast familySize_eq index, by rw [family_eq]; simpa [familyOfGroups] using found⟩

/-- **Each routed claim is a family claim, for each record of an upstream** whose family is built
from Rust's groups.

How to read it. For each record `r`, `groups r` are the groups registered for that record, and
`keccak r` is the Keccak link's routed claims. The cycle stage's input at `r` is
`Cycles.projectInput upstream r`.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
theorem routedClaimsInFamily_projectInput {R : Type} {admitted : Admitted}
    {view : Cycles.TableView admitted O} {batch : Cycles.BatchShape admitted}
    (upstream : Cycles.Upstream R view batch)
    (keccak : R → KeccakRoutedGroups view) (groups : R → List (FamilyGroup view))
    (registered : ∀ r, (keccak r).group ∈ groups r)
    (familySize_eq : ∀ r, (orderedFamilyClaims (groups r)).length = Cycles.familySize batch)
    (family : ∀ r, upstream.family r = familyOfGroups (groups r) (familySize_eq r)) (r : R) :
    RoutedClaimsInFamily view (Cycles.projectInput upstream r).family (keccak r).toRouted :=
  routedClaimsInFamily_of_groups _ _ _ (registered r) (familySize_eq r) (family r)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
