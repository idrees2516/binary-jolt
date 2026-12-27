import BinaryJoltQed.Piop.Reduce.Ports.Defs.General
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Epoch1.Protocol

/-!
# The straddle families as port-family contracts

Today's batch hosts the two straddle families. This file gives each of them a port-family
contract, so the general batch over named families covers them. The contract reads the family's
parameters from its own slice with `Epoch1.sliceParameters`, the decoder of today's batch. It
builds each member's claim with `Epoch1.familyClaim`, the constructor of today's batch. The
family law and the equalities with today's batch are in
`Composition.Proofs.Reduction.ZicclsmPorts`.

## Main definitions

* `zicclsmContract`, `zicclsmContracts`: the straddle families as contracts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle}

open Epoch1 (Geometry Input Tables kinds familyClaim sliceParameters)

variable (geometry : Geometry) (family : StraddleFamily)

/-- **A straddle family as a port-family contract.** Its groups, shapes and claims are those of
today's batch, with the draws read from the family's own slice.

The packet point has the lane and the record point, so it has `m_P + 1` coordinates.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
def zicclsmContract (view : O.Data → Tables geometry) :
    PortFamilyContract O (Input geometry) where
  parameterGroups := Epoch1.parameterGroups geometry family
  shapes := (kinds family).map fun kind => kind.shape geometry family
  pointBits := geometry.recordBits family + 1
  claims input slice first :=
    (kinds family).map (familyClaim geometry family view input
      (sliceParameters geometry family (sliceAt slice)) first)
  claims_shapes _ _ _ := by
    simp only [claimShapes, List.map_map]
    rfl

/-- **The contracts of a Zicclsm-only batch.** Each straddle family has its contract, and every
other family is idle.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
def zicclsmContracts (view : O.Data → Tables geometry) (id : PortId) :
    PortFamilyContract O (Input geometry) :=
  match id.straddle? with
  | some family => zicclsmContract geometry family view
  | none => idleContract

end BinaryJoltQed.Piop.Reduce.Ports.General
