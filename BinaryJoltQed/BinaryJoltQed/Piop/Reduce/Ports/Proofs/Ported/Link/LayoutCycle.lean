import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LayoutOpens
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkWeights

/-!
# A layout geometry's readers give the link cycle digits

An Xbigint class's `LinkWeights` member reads each cycle digit at the class link cycle $r_3$.
Its readers sit at the family's endpoint: the plan's reads of the keys `.cycle .link u`. This
file builds those reads from the pointer layouts and proves the member's reader law
`OpensLinkCycle` for `PortedGeometry.ofLayouts`.

Three facts give the law.
* The plan lists the keys `.cycle .link u` when the batch has a class link, the family's
  selector is a live tile, and it is not a straddle family (`PortedPlan.linkCycle_mem`).
* The plan's alias law `AliasesShareLinearParts`. It stays a premise, as for the record members.
* A cycle key's linear part plus its constant is its digit read on any indicator columns
  (`PortedLayouts.keyRead_cycle_value`).

## Main definitions

* `PortedLayouts.classLinkReads`: the `LinkWeights` reads of a layout geometry.

## Main statements

* `PortedPlan.link_mem_cyclePlaces`, `PortedPlan.linkCycle_mem`: the plan lists the link cycle.
* `classLinkReads_opensLinkCycle`: the readers give the cycle digits at $r_3$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)

namespace PortedPlan

variable {recordBits flavours ports : ℕ} (plan : PortedPlan recordBits flavours ports)
  (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)

/-- **A family reads the link cycle** when the batch has a class link, its selector is a live
tile, and it is not a straddle family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem link_mem_cyclePlaces
    (linkable : (plan.linked && plan.tiled && !plan.shape.straddle) = true) :
    CyclePlace.link ∈ plan.cyclePlaces := by
  unfold cyclePlaces EndpointShape.places
  rw [linkable]
  simp

/-- **The plan lists every link cycle digit**, under the conditions of `link_mem_cyclePlaces`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem linkCycle_mem (linkable : (plan.linked && plan.tiled && !plan.shape.straddle) = true)
    (u : ℕ) (hu : u < layouts.cycleWidths.length) :
    (EndpointKey.cycle .link u, some (PointerOf.cycle, u)) ∈
      plan.candidateReads layouts words routes := by
  unfold candidateReads EndpointShape.candidates
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨.link, plan.link_mem_cyclePlaces linkable,
    List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩⟩

end PortedPlan

/-- **The `LinkWeights` reads of a layout geometry.** Digit `u` of the cycle pointer at $r_3$
is the plan's digit read of key `.cycle .link u` on the committed indicator columns. Its reader
at the endpoint is the plan's reader of the same key.

How to read it. `linkPoint`, `tile` and `weight` are the class link's record point, the class's
live tile and the sent weight $w_c$. The router and the tiles give them, not the layouts.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::PortReads::read` -/
def PortedLayouts.classLinkReads {O : OracleBundle} {S : Type}
    {laneBits recordBits flavours ports : ℕ} (layouts : PortedLayouts ports)
    (points : PortedPoints) (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (plan : PortedPlan recordBits flavours ports) (linkPoint : S → Fin recordBits → F128)
    (tile : Vertex recordBits → F128) (weight : S → F128) : ClassLinkReads O S recordBits where
  cycleChunks := layouts.cycleWidths.length
  linkPoint := linkPoint
  tile := tile
  cycle data u g := layouts.digitValue points plan.origin 0 (indicator data) (.cycle .link u) g
  cycleValue e u := plan.read (laneBits := laneBits) layouts points words routes e (.cycle .link u)
  weight := weight

section Opens

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits)

/-- The ported descriptor of a layout geometry. -/
local notation "layoutDescriptor" => PortedDescriptor.ofGeometry laneBits recordBits flavours
  ports words routes selector increment inWeight outWeight (PortedGeometry.ofLayouts layouts
  points indicator words routes selector increment plan pointBits claims degrees)

/-- **A layout geometry's readers give the link cycle digits at $r_3$**: the law
`OpensLinkCycle` for `classLinkReads`.

Why each premise is there:
* `linkable`: the plan reads the link cycle. Rust reads it only when the batch has a class link,
  the selector is a live tile and the family is not a straddle family. An Xbigint class
  meets all three.
* `aliases`: the plan's alias law, the same premise as for the record members.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
theorem classLinkReads_opensLinkCycle
    (linkable : (plan.linked && plan.tiled && !plan.shape.straddle) = true)
    (aliases : ∀ data draws, AliasesShareLinearParts plan.constantRead plan.aliasClass
      (plan.candidateReads layouts words routes)
      (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
        (indicator data) draws))
    (linkPoint : S → Fin recordBits → F128) (tile : Vertex recordBits → F128)
    (weight : S → F128) :
    (layouts.classLinkReads (laneBits := laneBits) points indicator words routes plan linkPoint
      tile weight).OpensLinkCycle (layoutDescriptor) := by
  intro data mirror n point fits u
  refine (ofLayouts_read (S := S) layouts points indicator words routes selector increment plan
    pointBits claims degrees data mirror point fits (aliases data mirror) _
    (plan.linkCycle_mem layouts words routes linkable u u.isLt)
    (fun _ g => layouts.digitValue points plan.origin 0 (indicator data) (.cycle .link u) g)
    fun lane g => layouts.keyRead_cycle_value points _ words routes _ _ _ _ .link u lane g).trans ?_
  exact eval_gridColumn_recordOnly point fits _

end Opens

end BinaryJoltQed.Piop.Reduce.Ports.Ported
