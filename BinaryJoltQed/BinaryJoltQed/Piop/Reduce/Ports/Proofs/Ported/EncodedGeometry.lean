import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LayoutReads
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.PointerHonest

/-!
# On columns that encode pointers, the layout geometry is the number-based one

`PortedGeometry.ofLayouts` takes general committed indicator columns. Its summand columns are
the values of the plan's reads on them. This file specializes the geometry to columns that
encode the records' pointers (`PortedRecords.Encodes`). Each column is then the number-based
read of `Layouts.lean`. The head and carry products are then those of `PointerProducts.lean`,
and the identities of `PointerHonest.lean` give what they read.

## Main statements

* `ofLayouts_cycle_of_encodes`, `ofLayouts_head_of_encodes`, `ofLayouts_carry_of_encodes`,
  `ofLayouts_baseDirect_of_encodes`, `ofLayouts_baseMirror_of_encodes`,
  `ofLayouts_basePadding_of_encodes`: each summand column on encoding columns.
* `ofLayouts_headProduct_of_encodes`, `ofLayouts_carryProduct_of_encodes`: the products.
* `ofLayouts_headSum_of_encodes`, `ofLayouts_carrySum_of_encodes`: the head reads
  $\mathrm{eq}(a_{\rm ram}, A + \ell)$ and the bound reads the final carry.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

section Honest

variable {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (records : PortedRecords O recordBits ports)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
  (degrees : PortedDegrees laneBits recordBits)
  (encoded : records.Encodes layouts indicator) (data : O.Data)

/-- The layout geometry, with the arguments of this section. -/
local notation "layoutGeometry" => PortedGeometry.ofLayouts (S := S) (laneBits := laneBits)
  layouts points indicator words routes selector increment plan pointBits claims degrees

include encoded

/-- **On encoding columns, a cycle column is the cycle pointer's digit read.** -/
theorem ofLayouts_cycle_of_encodes (e : CycleEndpoint) (u : Fin layouts.cycleWidths.length)
    (g : Vertex recordBits) :
    (layoutGeometry).cycle data e u g =
      digitRead layouts.cycleWidths (points.cycle e) (records.cycle data g) u := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show layouts.digitValue points plan.origin 0 (records.indicator layouts data) (.cycle e.place u)
    g = _
  rw [layouts.digitValue_of_found points plan.origin _ 0 _ g .cycle u _ rfl,
    records.digitReadOf_value_indicator]
  cases e <;> rfl

/-- **On encoding columns, a head column is the head entry of the base pointer.** -/
theorem ofLayouts_head_of_encodes (π : Fin ports) (t : Fin (layouts.paths π).length)
    (k : Fin (layouts.baseWidths π).length) (lane : Vertex laneBits) (g : Vertex recordBits) :
    (layoutGeometry).head data π t k lane g =
      headEntry (layouts.baseWidths π) (layouts.portLaneBits π) points.address
        (records.base data π g) (vertexIndex lane) k (pathCarryIn ((layouts.paths π).get t) k)
        (((layouts.paths π).get t).getD k false) := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show layouts.digitValue points plan.origin (vertexIndex lane) (records.indicator layouts data)
    (.head π k (pathCarryIn ((layouts.paths π).get t) k) (((layouts.paths π).get t).getD k false))
    g = _
  rw [layouts.digitValue_of_found points plan.origin _ _ _ g (.base π) k _
    (by simp [PortedLayouts.keyDigitRead]; rfl), records.digitReadOf_value_indicator]
  simp [PortedRecords.pointerValue, headEntry, headWeight]

/-- **On encoding columns, a carry column is the carry read of the base pointer.** -/
theorem ofLayouts_carry_of_encodes (f : Fin flavours) (π : Fin ports)
    (j : Fin (layouts.generators π (words f π)).length)
    (k : Fin ((layouts.baseWidths π).length - (layouts.generators π (words f π)).get j))
    (g : Vertex recordBits) :
    (layoutGeometry).carry data f π j k g =
      carryRead (layouts.baseWidths π) (records.base data π g)
        ((layouts.generators π (words f π)).get j + k)
        (boundAddend (layouts.baseWidths π) (words f π)
          ((layouts.generators π (words f π)).get j + k)) (k.val == 0) := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show layouts.digitValue points plan.origin 0 (records.indicator layouts data)
    (.carry π ((layouts.generators π (words f π)).get j + k) (k.val == 0)
      (boundAddend (layouts.baseWidths π) (words f π)
        ((layouts.generators π (words f π)).get j + k))) g = _
  rw [layouts.digitValue_of_found points plan.origin _ _ _ g (.base π)
    ((layouts.generators π (words f π)).get j + k) _
    (by simp [PortedLayouts.keyDigitRead]; rfl)]
  exact (records.digitReadOf_value_indicator layouts data (.base π) _ _ g).trans
    (by simp [PortedRecords.pointerValue, carryRead, carryWeight])

/-- **On encoding columns, a direct column is the base digit's equality read.** -/
theorem ofLayouts_baseDirect_of_encodes (π : Fin ports) (u : Fin (layouts.baseWidths π).length)
    (g : Vertex recordBits) :
    (layoutGeometry).baseDirect data π u g =
      digitRead (layouts.baseWidths π) points.address (records.base data π g) u := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show layouts.digitValue points plan.origin 0 (records.indicator layouts data) (.direct π u) g = _
  rw [layouts.digitValue_of_found points plan.origin _ _ _ g (.base π) u _
    (by simp [PortedLayouts.keyDigitRead]; rfl), records.digitReadOf_value_indicator]
  simp [PortedRecords.pointerValue, digitRead]

/-- **On encoding columns, a mirror column is the base digit's mirrored read.** -/
theorem ofLayouts_baseMirror_of_encodes (π : Fin ports) (u : Fin (layouts.baseWidths π).length)
    (g : Vertex recordBits) :
    (layoutGeometry).baseMirror data π u g =
      mirroredWeight points.address (digitStart (layouts.baseWidths π) u)
        (digitWidth (layouts.baseWidths π) u)
        (digitOf (layouts.baseWidths π) (records.base data π g) u) := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show layouts.digitValue points plan.origin 0 (records.indicator layouts data) (.mirror π u) g = _
  rw [layouts.digitValue_of_found points plan.origin _ _ _ g (.base π) u _
    (by simp [PortedLayouts.keyDigitRead]; rfl), records.digitReadOf_value_indicator]
  simp [PortedRecords.pointerValue]

/-- **On encoding columns, a padding column is the base digit's padding read.** -/
theorem ofLayouts_basePadding_of_encodes (π : Fin ports) (u : Fin (layouts.baseWidths π).length)
    (g : Vertex recordBits) :
    (layoutGeometry).basePadding data π u g =
      PortedLayouts.paddingRead (layouts.baseWidths π) (records.base data π g) u := by
  obtain rfl : indicator = fun data => records.indicator layouts data := funext encoded
  show (layouts.digitReadOf (.base π) u paddingWeight).value
    (records.indicator layouts data (.base π) u g) = _
  rw [records.digitReadOf_value_indicator]
  simp [PortedRecords.pointerValue, PortedLayouts.paddingRead, paddingWeight]

/-- **On encoding columns, each head product is `headProduct`** of `PointerProducts.lean`, on the
record's base and lane. -/
theorem ofLayouts_headProduct_of_encodes (π : Fin ports) (t : Fin (layouts.paths π).length)
    (lane : Vertex laneBits) (g : Vertex recordBits) :
    ∏ k : Fin (layouts.baseWidths π).length, (layoutGeometry).head data π t k lane g =
      layouts.headProduct points.address π (records.base data π g) (vertexIndex lane)
        ((layouts.paths π).get t) := by
  rw [PortedLayouts.headProduct]
  exact Finset.prod_congr rfl fun k _ =>
    ofLayouts_head_of_encodes layouts points records indicator words routes selector increment
      plan pointBits claims degrees encoded data π t k lane g

/-- **On encoding columns, the head of port `π` reads $\mathrm{eq}(a_{\rm ram}, A + \ell)$**,
by `PortedLayouts.headProductsHonest`.

Why each premise is there. `lanes` and `fits` are the premises of that identity, on the
record's base $A$ and lane $\ell$. -/
theorem ofLayouts_headSum_of_encodes (π : Fin ports) (lane : Vertex laneBits) (g : Vertex recordBits)
    (lanes : vertexIndex lane < 2 ^ layouts.portLaneBits π)
    (fits : records.base data π g + vertexIndex lane < 2 ^ (layouts.baseWidths π).sum) :
    ∑ t : Fin (layouts.paths π).length, ∏ k : Fin (layouts.baseWidths π).length,
        (layoutGeometry).head data π t k lane g =
      digitWeight points.address 0 (layouts.baseWidths π).sum
        (records.base data π g + vertexIndex lane) := by
  rw [← layouts.headProductsHonest points.address π _ _ lanes fits, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun t _ =>
    ofLayouts_headProduct_of_encodes layouts points records indicator words routes selector
      increment plan pointBits claims degrees encoded data π t lane g

/-- **On encoding columns, each carry product is `carryProduct`** of `PointerProducts.lean`, on
the record's base. -/
theorem ofLayouts_carryProduct_of_encodes (f : Fin flavours) (π : Fin ports)
    (j : Fin (layouts.generators π (words f π)).length) (g : Vertex recordBits) :
    ∏ k : Fin ((layouts.baseWidths π).length - (layouts.generators π (words f π)).get j),
        (layoutGeometry).carry data f π j k g =
      layouts.carryProduct π (words f π) (records.base data π g)
        ((layouts.generators π (words f π)).get j) := by
  rw [PortedLayouts.carryProduct, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun k _ =>
    ofLayouts_carry_of_encodes layouts points records indicator words routes selector increment
      plan pointBits claims degrees encoded data f π j k g

/-- **On encoding columns, the carry products of a used port read its final carry**, by
`PortedLayouts.carryProductsHonest`.

Why each premise is there. `used`, `fitsWords` and `fitsBase` are the premises of that
identity, for the port's word count $n$ and the record's base $A$. -/
theorem ofLayouts_carrySum_of_encodes (f : Fin flavours)
    (π : Fin ports) (g : Vertex recordBits) (used : 0 < words f π)
    (fitsWords : words f π ≤ 2 ^ (layouts.baseWidths π).sum)
    (fitsBase : records.base data π g < 2 ^ (layouts.baseWidths π).sum) :
    ∑ j : Fin (layouts.generators π (words f π)).length,
        ∏ k : Fin ((layouts.baseWidths π).length - (layouts.generators π (words f π)).get j),
          (layoutGeometry).carry data f π j k g =
      if 2 ^ (layouts.baseWidths π).sum ≤ records.base data π g + (words f π - 1) then 1
      else 0 := by
  rw [← layouts.carryProductsHonest π _ _ used fitsWords fitsBase, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun j _ =>
    ofLayouts_carryProduct_of_encodes layouts points records indicator words routes selector
      increment plan pointBits claims degrees encoded data f π j g

end Honest

end BinaryJoltQed.Piop.Reduce.Ports.Ported
