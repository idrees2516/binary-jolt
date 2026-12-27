import BinaryJoltQed.Piop.Memory.Read.Defs.General
import BinaryJoltQed.Piop.Memory.Read.Defs.PortLanguages

/-!
# The memory read port plan over named port families

The occupied families of `PortId.all` are distinct and in key order, as Rust lists them. Under
Zicclsm occupancy they are the straddle families, load before store. Every entry of the plan is
occupied when every listed family reads virtually or writes.

The security of the read batch at these plans is in `Composition.Proofs.Reduction.GeneralReads`,
because the epoch-1 proofs it reuses live in the composition layer.

## Main statements

* `occupiedIds_nodup`, `zicclsmIds_nodup`: the occupied families are distinct.
* `zicclsm_occupiedIds`: Zicclsm occupancy selects today's straddle families.
* `portReadPlan_occupied`: the plan has no empty entry when every family reads or writes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read.General

open Interactive Interaction OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Reduce.Ports (PortGeometry occupiedFamilies)
open BinaryJoltQed.Piop.Memory.Read.Epoch1 (ReadFamily ReadPlan crossingFamily targetPresent)

/-- **The catalogue lists every family once.** -/
theorem all_nodup : PortId.all.Nodup := by
  decide

/-- **The occupied families are distinct**, so each has one slice of draws and one block of
fields in the port batch.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
theorem occupiedIds_nodup (occupied : PortId → Bool) : (occupiedIds occupied).Nodup :=
  all_nodup.filter _

/-- **Zicclsm occupancy selects today's families.** Filtering `PortId.all` by the straddle
occupancy bits gives the occupied straddle families, load before store.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
theorem zicclsm_occupiedIds (geometry : PortGeometry) :
    occupiedIds (zicclsmOccupied geometry) = zicclsmIds geometry := by
  unfold occupiedIds zicclsmIds occupiedFamilies
  cases hl : geometry.occupied Reduce.Ports.StraddleFamily.load <;>
    cases hs : geometry.occupied Reduce.Ports.StraddleFamily.store <;>
    simp [PortId.all, zicclsmOccupied, PortId.straddle?, List.filter_map,
      Function.comp_def, hl, hs, PortId.ofStraddle]

/-- **The Zicclsm families are distinct.** -/
theorem zicclsmIds_nodup (geometry : PortGeometry) : (zicclsmIds geometry).Nodup := by
  rw [← zicclsm_occupiedIds]
  exact occupiedIds_nodup _

/-- **Every entry of the plan is occupied** when every listed family reads virtually or writes.
This is the occupancy premise of the configured batch's security statements.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
theorem portReadPlan_occupied (reads : PortId → ReadFamily) (ids : List PortId)
    (active : ∀ id ∈ ids, ((reads id).readsVirtually || (reads id).writes) = true) :
    PlanOccupied (portReadPlan reads ids).toPortPlan := by
  intro family mem
  simp only [Epoch1.ReadPlan.toPortPlan, portReadPlan, List.map_map, List.mem_map] at mem
  obtain ⟨id, listed, rfl⟩ := mem
  refine ⟨?_, fun shape h => ?_⟩
  · simpa [Epoch1.ReadFamily.toPort] using active id listed
  · simp [Epoch1.ReadFamily.toPort] at h

end BinaryJoltQed.Piop.Memory.Read.General
