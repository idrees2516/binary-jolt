import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkMembers
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.FromDescriptor
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry

/-!
# The port reduction's round shape does not read the ported points

A layout geometry (`PortedGeometry.ofLayouts`) reads the points $a_{\rm ram}$, $r_4$, $r_5$
and $b$ (`PortedPoints`). Rust takes $a_{\rm ram}$ and $r_4$ from the memory read output and
$r_5$ from the memory value output. So the honest points depend on the memory output `a`.
A composed protocol needs one round shape, and a fixed family map would fix the points too.
`holds_checked_of_reshaped_ports` instead rebuilds the contracts at each `a` on one round shape.

This file proves that the points never change the round shape. Two contracts with the same
challenge groups and member shapes (`PortFamilyContract.SameShape`) give the same protocol spec
(`portProtocolSpec_eq_of_sameShape`). Their outputs correspond one to one
(`portOutputEquiv`). Two layout families that differ only in their points have the same shape
(`ofLayouts_sameShape`). So one fixed round shape can carry points chosen from `a`.

## The smallest change to `ofLayouts` that lets the points follow `a`

The claims of a layout geometry already read the statement: `PortedClaims` holds functions of
`S`. The points do not. The smallest change is to read them from the statement too.

* `ofLayouts` takes `points : S → PortedPoints` in place of `points : PortedPoints`.
* The geometry fields that read the points take the statement first, as `mirrorTarget` already
  does. These are `fieldValues`, `cycle`, `head`, `carry`, `baseDirect`, `baseMirror` and the
  endpoint reads `selectorValue` to `paddingValue`.
* The shape fields stay as they are. These are `protects`, `mirrorDraws`, `pointBits`,
  `fieldCount`, the chunk and term counts, and the degrees.

The descriptor's members then read `points statement`, and the port statement of `a` carries
the points of `a`. The lemmas here say the spec would not move.

## What else the port reduction reads from `a`

* The earlier claims (`preceding`). Rust hosts the early Keccak link, the integer records, the
  binary record products and the Xbigint records before the port members
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). The
  binary record products read $\mathrm{inc}_{\rm hi}$ and $r_5$ of the memory value output
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:149-155`). So `preceding`
  depends on `a` as well. The other three read only earlier stages.
* The BitZ bridge's record checks. The port prefix reads the bridge's deltas and the cycle
  stage's draws (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
  `:167-175`). It reads nothing of the memory output.

## Main results

* `PortFamilyContract.SameShape`: two contracts with the same groups and member shapes.
* `portProtocolSpec_eq_of_sameShape`: such contracts give the same protocol spec.
* `portOutputEquiv`: their port outputs correspond one to one.
* `ofLayouts_sameShape`: layout families that differ only in points have the same shape.

`batch/pipeline.rs::PortBatchInputs::new`
-/

namespace BinaryJoltQed.Piop.Reduce.Ports

open Interactive
open BinaryJoltQed.Piop.Ports (PortId)

namespace General

variable {O : OracleBundle} {S : Type}

/-- **Two contracts with the same round shape**: the same challenge groups and the same member
shapes. Their claims and their packet's point length may differ. -/
def PortFamilyContract.SameShape (c c' : PortFamilyContract O S) : Prop :=
  c.parameterGroups = c'.parameterGroups ∧ c.shapes = c'.shapes

/-- Every contract has its own shape. -/
theorem PortFamilyContract.SameShape.refl (c : PortFamilyContract O S) : c.SameShape c :=
  ⟨rfl, rfl⟩

variable {contracts contracts' : PortId → PortFamilyContract O S} {ids : List PortId}

/-- Contracts of the same shape send the same number of fields. -/
theorem fieldCount_eq_of_sameShape {c c' : PortFamilyContract O S} (same : c.SameShape c') :
    c.fieldCount = c'.fieldCount := by
  unfold PortFamilyContract.fieldCount
  rw [same.2]

/-- Families of the same shape draw the same number of late parameters. -/
theorem drawCount_eq_of_sameShape (same : ∀ id, (contracts id).SameShape (contracts' id)) :
    drawCount contracts ids = drawCount contracts' ids := by
  unfold drawCount
  rw [show (fun id => (contracts id).drawCount) = fun id => (contracts' id).drawCount from
    funext fun id => congrArg groupDrawCount (same id).1]

/-- Families of the same shape list the same member shapes. -/
theorem portShapes_eq_of_sameShape (same : ∀ id, (contracts id).SameShape (contracts' id)) :
    portShapes contracts ids = portShapes contracts' ids := by
  unfold portShapes
  rw [show (fun id => (contracts id).shapes) = fun id => (contracts' id).shapes from
    funext fun id => (same id).2]

/-- **Families of the same shape give the same protocol spec.** The spec is the draw phase and
one host over the members. Both read only the groups and the member shapes.

How to read it. `same` says each family's contract has the shape of the other's. The native
shape and the earlier claims' shapes are shared. -/
theorem portProtocolSpec_eq_of_sameShape
    (same : ∀ id, (contracts id).SameShape (contracts' id)) (nativeShape : Hosted.NativeShape)
    (preceding : List Hosted.MemberShape) :
    portProtocolSpec contracts ids nativeShape preceding =
      portProtocolSpec contracts' ids nativeShape preceding := by
  unfold portProtocolSpec drawSpec Draws
  rw [drawCount_eq_of_sameShape same, portShapes_eq_of_sameShape same]

/-- **The port outputs of families of the same shape correspond one to one.** The draws and
each family's fields keep their values. Only the index types change, by equal lengths. -/
def portOutputEquiv (same : ∀ id, (contracts id).SameShape (contracts' id)) :
    PortOutput contracts ids ≃ PortOutput contracts' ids where
  toFun out :=
    { draws := fun i => out.draws (Fin.cast (drawCount_eq_of_sameShape same).symm i)
      hostPoint := out.hostPoint
      fields := fun id i => out.fields id (Fin.cast (fieldCount_eq_of_sameShape (same id)).symm i) }
  invFun out :=
    { draws := fun i => out.draws (Fin.cast (drawCount_eq_of_sameShape same) i)
      hostPoint := out.hostPoint
      fields := fun id i => out.fields id (Fin.cast (fieldCount_eq_of_sameShape (same id)) i) }
  left_inv _ := rfl
  right_inv _ := rfl

end General

namespace Ported

open General Verifier.Transcript

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits) (links : List (LinkMember O S))

/-- The descriptor of a layout geometry at the points `points`. -/
local notation "layoutAt" points => PortedDescriptor.ofGeometry laneBits recordBits flavours ports
  words routes selector increment inWeight outWeight (PortedGeometry.ofLayouts layouts points
    indicator words routes selector increment plan pointBits claims degrees)

/-- The challenge groups of a layout family, written without the points. -/
private theorem ofLayouts_groups (points : PortedPoints) (laws : (layoutAt points).DegreeLaws) :
    ((PortedFamily.ofDescriptor _ laws).withLinks links).contract.parameterGroups =
      portedGroups layouts.protects recordBits ports layouts.mirrorDraws :=
  rfl

/-- The member shapes of a layout family, written without the points. The positivity proofs are
arguments, so that two families can share them. -/
private theorem ofLayouts_shapes (points : PortedPoints) (laws : (layoutAt points).DegreeLaws)
    (access : ∀ round, 0 < degrees.access round) (write : ∀ round, 0 < degrees.write round)
    (bounds : ∀ round, 0 < degrees.bounds round) (oneHot : ∀ round, 0 < degrees.oneHot round) :
    ((PortedFamily.ofDescriptor _ laws).withLinks links).contract.shapes =
      [⟨laneBits + recordBits, degrees.access, access, (plan.groups layouts words routes).length,
          false⟩] ++
        ⟨laneBits + recordBits, degrees.write, write, 0, false⟩ ::
          ([⟨recordBits, degrees.bounds, bounds, 0, false⟩,
            ⟨recordBits, degrees.oneHot, oneHot, 0, false⟩] ++ links.map LinkMember.shape) :=
  rfl

/-- **Layout families that differ only in their points have the same shape.** The groups count
the record bits, ports and mirror draws. The member shapes read the degrees, the field count
and the links. None of these reads the points.

How to read it. Both families come from the same layouts, indicator columns, lowering, weights,
plan, degrees and links. Only `points` and `points'` differ. Each side has its own degree
laws. -/
theorem ofLayouts_sameShape (points points' : PortedPoints)
    (laws : (layoutAt points).DegreeLaws) (laws' : (layoutAt points').DegreeLaws) :
    ((PortedFamily.ofDescriptor _ laws).withLinks links).contract.SameShape
      ((PortedFamily.ofDescriptor _ laws').withLinks links).contract := by
  have access : ∀ round, 0 < degrees.access round := laws.accessPositive
  have write : ∀ round, 0 < degrees.write round := laws.writePositive
  have bounds : ∀ round, 0 < degrees.bounds round := laws.boundsPositive
  have oneHot : ∀ round, 0 < degrees.oneHot round := laws.oneHotPositive
  refine ⟨?_, ?_⟩
  · rw [ofLayouts_groups, ofLayouts_groups]
  · rw [ofLayouts_shapes (access := access) (write := write) (bounds := bounds)
      (oneHot := oneHot), ofLayouts_shapes (access := access) (write := write) (bounds := bounds)
      (oneHot := oneHot)]

end Ported

end BinaryJoltQed.Piop.Reduce.Ports
