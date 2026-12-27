import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry
import Mathlib.Data.List.Nodup

/-!
# The providers of a port exit and the residual each one reads

A provider is a Keccak partition or an Xbigint class that the run occupies. Each one sends one
increment claim $c_{\Delta,P}$ in the port exit, in Rust's provider order. The port reduction
then reads that claim as the family's residual.

This file computes the providers of a run with one Xbigint class and one Keccak partition. It
also builds a family's layout claims with the residual that Rust reads from the port prefix.

## Main definitions

* `PortInventory.prefixDelta`: the increment claim that the port exit sends for a family.
* `PortInventory.layoutClaims`: a family's layout claims with that claim as the residual.

## Main statements

* `PortInventory.providerIds_of_two`: the providers are the Xbigint class, then the partition.
* `PortInventory.slots_of_two`: the two provider slots, with their families.
* `PortInventory.layoutClaims_residual`: a provider's residual is its slot's increment claim.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)

namespace PortInventory

variable {O : OracleBundle} (inventory : PortInventory O)

/-- Rust's provider order lists each family once. -/
theorem providerOrder_nodup : providerOrder.Nodup := by
  decide

/-- The providers of a run are distinct families. -/
theorem providerIds_nodup : inventory.providerIds.Nodup :=
  providerOrder_nodup.filter _

/-- A family has a RAM use exactly when the run has it. -/
theorem ramUse_isSome (id : PortId) : (inventory.ramUse id).isSome = inventory.present id := by
  unfold ramUse
  cases inventory.present id <;> rfl

/-- In provider order, the class `flavour` comes before the partition `sponge`. -/
theorem providerOrder_filter_pair (sponge : Bool) (flavour : Fin 10) :
    providerOrder.filter (fun id => decide (id = .bigint flavour ∨ id = .keccak sponge)) =
      [.bigint flavour, .keccak sponge] := by
  cases sponge <;> revert flavour <;> decide

/-- **The providers of a run with one Xbigint class and one Keccak partition.** When the run
has class `flavour` and partition `sponge`, and no other Keccak partition or Xbigint class, the
providers are the class and then the partition.

Why the premise is there. `occupied` says which families other than the crossing families the
run has. Crossing families are never providers, so the premise does not mention them.

`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit` (its `deltas` field) -/
theorem providerIds_of_two (sponge : Bool) (flavour : Fin 10)
    (occupied : ∀ id : PortId, id.straddle? = none →
      (inventory.present id = true ↔ id = .bigint flavour ∨ id = .keccak sponge)) :
    inventory.providerIds = [.bigint flavour, .keccak sponge] := by
  have same : providerOrder.filter (fun id => (inventory.ramUse id).isSome) =
      providerOrder.filter (fun id => decide (id = .bigint flavour ∨ id = .keccak sponge)) := by
    refine List.filter_congr fun id mem => ?_
    have notCrossing : id.straddle? = none := by
      rcases id with _ | _ | _ | _ <;> simp [providerOrder, PortId.straddle?] at mem ⊢
    rw [ramUse_isSome]
    exact Bool.eq_iff_iff.mpr (by simpa using occupied id notCrossing)
  unfold providerIds
  rw [same]
  exact providerOrder_filter_pair sponge flavour

/-- **The two provider slots of a run with one Xbigint class and one Keccak partition.** There
are two slots, one holding partition `sponge` and the other class `flavour`.

Why the premise is there. `providers` is `providerIds_of_two`'s conclusion. -/
theorem slots_of_two {sponge : Bool} {flavour : Fin 10}
    (providers : inventory.providerIds = [.bigint flavour, .keccak sponge]) :
    ∃ keccakSlot bigintSlot : Fin inventory.providerCount,
      (∀ k, k = keccakSlot ∨ k = bigintSlot) ∧
        inventory.providerId keccakSlot = .keccak sponge ∧
          inventory.providerId bigintSlot = .bigint flavour := by
  have count : inventory.providerCount = 2 := by
    rw [providerCount, providers]
    rfl
  refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, fun k => ?_, ?_, ?_⟩
  · have := k.isLt
    rcases Nat.lt_or_ge k.val 1 with h | h
    · exact Or.inr (Fin.ext (by simp; omega))
    · exact Or.inl (Fin.ext (by simp; omega))
  · exact (List.getElem_of_eq providers _).trans rfl
  · exact (List.getElem_of_eq providers _).trans rfl

/-- **The increment claim that the port exit sends for family `id`.** It is the claim at the
family's provider slot, or zero when the family is not a provider. A crossing family has no
output port, so Rust gives it the delta zero too.

How to read it. `idxOf` finds the family's slot in `providerIds`, which is Rust's provider
order.

`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortPrefix::new` -/
def prefixDelta (claims : PortedClaims inventory.providerCount) (id : PortId) : F128 :=
  if mem : id ∈ inventory.providerIds then
    claims.increments ⟨inventory.providerIds.idxOf id, List.idxOf_lt_length_of_mem mem⟩
  else 0

/-- **A provider's prefix delta is its slot's increment claim.** -/
theorem prefixDelta_providerId (claims : PortedClaims inventory.providerCount)
    (k : Fin inventory.providerCount) :
    inventory.prefixDelta claims (inventory.providerId k) = claims.increments k := by
  unfold prefixDelta
  split
  · rename_i mem
    congr 1
    apply Fin.ext
    have found := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
    exact inventory.providerIds_nodup.getElem_inj_iff.mp found
  · exact absurd (List.getElem_mem _) ‹_›

/-- **A family's layout claims with the residual from the port prefix.** The residual claim
$c_{\Delta,P}$ is the increment claim that the port exit sends for family `id`. The other four
claims are those of `members`, the earlier stages' claims that the members' targets read.

Why it is built this way. Rust sets a family's residual to the delta of its port weights. The
port prefix takes the deltas, in provider order, from the port exit's fields.

`batch/pipeline.rs::PortBatchInputs::new` -/
def layoutClaims {S : Type} (claims : PortedClaims inventory.providerCount) (id : PortId)
    (members : Reduce.Ports.Ported.PortedClaims S) : Reduce.Ports.Ported.PortedClaims S :=
  { members with residualClaim := fun _ => inventory.prefixDelta claims id }

/-- **A provider's layout claims send its slot's increment claim as the residual.** -/
theorem layoutClaims_residual {S : Type} (claims : PortedClaims inventory.providerCount)
    {k : Fin inventory.providerCount} {id : PortId} (named : inventory.providerId k = id)
    (members : Reduce.Ports.Ported.PortedClaims S) (statement : S) :
    (inventory.layoutClaims claims id members).residualClaim statement = claims.increments k := by
  subst named
  exact inventory.prefixDelta_providerId claims k

end PortInventory

end BinaryJoltQed.Piop.Binary
