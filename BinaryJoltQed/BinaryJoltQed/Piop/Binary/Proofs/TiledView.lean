import BinaryJoltQed.Piop.Binary.Defs.TiledView
import BinaryJoltQed.Piop.Binary.Proofs.SuccinctWeight

/-!
# The view of a placed family is the view on the placement

`BinaryView.onPlacedFamily` takes its live count and classes from the class census of the
statement. `BinaryView.onPlacement` keeps those of a base view and takes the bound `hLive` as a
premise. This file shows that the two agree when the base view is tiled by the census. Then the
bound is proved, not assumed.

## Main statements

* `PlacedBinaryFamily.binaryRectsOf_pointer`: the family's pointer sits on its placement.
* `PlacedBinaryFamily.layout_fits`: the family's digit columns fit its auxiliary width.
* `PlacedBinaryFamily.pointer_cell_eq`: at each cell the pointer locates, it reads the
  committed table.
* `BinaryView.onPlacedFamily_tiledBy`: the view's classes are those of the census.
* `BinaryView.live_le_of_tiledBy`: a view tiled by the census meets `hLive`.
* `BinaryView.onPlacedFamily_eq_onPlacement`: for such a base view, the view of the placed
  family is `BinaryView.onPlacement` with the proved bound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool} {gf : Bool}

/-- **The family's pointer sits on its placement**: its family and rectangles are those that
the placement gives for `gf`. This is the premise `hPlaced` of the placed segments. -/
theorem PlacedBinaryFamily.binaryRectsOf_pointer {logT : ℕ}
    (family : PlacedBinaryFamily O table logT gf) :
    Full.Epoch1.binaryRectsOf family.placement logT family.logKRam family.logKBytecode
        family.entries gf =
      some (family.pointer.family, family.pointer.rects) :=
  CommittedPointer.binaryRectsOf_ofPlacement family.layout family.placement family.logKRam
    family.logKBytecode family.entries gf family.present family.cell

/-- **The family's digit columns fit its auxiliary width**: the $2^{w_u}$ columns of the digits
add up to at most the auxiliary width. Rust rounds their sum up to a power of two.
`binary/descriptor.rs::PointerLayout::without_flags` -/
theorem PlacedBinaryFamily.layout_fits {logT : ℕ}
    (family : PlacedBinaryFamily O table logT gf) :
    ∑ digit, 2 ^ family.layout.width digit ≤ family.pointer.aux := by
  have hWidths : List.ofFn family.layout.width =
      Protocol.Layout.balancedWidths logT family.digits :=
    DigitLayout.ofFn_balanced_width logT family.digits
      (DigitLayout.pos_le_of_mem_pointerDigitCounts family.digitsSearched).1
      (DigitLayout.pos_le_of_mem_pointerDigitCounts family.digitsSearched).2
  have hSum : ∑ digit, 2 ^ family.layout.width digit =
      ((List.ofFn family.layout.width).map (2 ^ ·)).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hWidths] at hSum
  show _ ≤ (family.placement.pointerDigits.map (Full.Epoch1.binaryPointerColumns logT)).getD 0
  rw [family.pointerDigits, hSum]
  exact Full.le_two_pow_clog2 _

/-- **At each cell the pointer locates, it reads the committed table.** The cell is that of
column `column` of group `group` at family rank `rank`.
`binary/descriptor.rs::BinaryRecordShape::encode_record_into` -/
theorem PlacedBinaryFamily.pointer_cell_eq {logT : ℕ}
    (family : PlacedBinaryFamily O table logT gf)
    {group column rank : ℕ} {c : ℕ × ℕ}
    (h : family.pointer.family.cell family.pointer.aux family.pointer.rects group column rank =
      some c)
    (data : O.Data) : family.pointer.cell data c = table data c := by
  have hNames : family.NamesCell c := by
    refine ⟨group, column, rank, ?_⟩
    rw [Full.Epoch1.binaryCellOf, family.binaryRectsOf_pointer]
    exact h
  show family.cell data c = table data c
  simp [PlacedBinaryFamily.cell, hNames]

namespace BinaryView

variable (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT gf)

/-- **The view of a placed family is tiled by its census**: each record has the class that the
census gives its rank. -/
theorem onPlacedFamily_tiledBy : (base.onPlacedFamily family).TiledBy family.census :=
  fun _ => rfl

/-- **A view tiled by the census meets `hLive`**: its live records fit the record cube of the
family's capacity.

Why the premise: `hTiled` says the base view's classes are those of the statement's class
tiles. Then its live count is the census's (`live_eq_of_tiledBy`). -/
theorem live_le_of_tiledBy (hTiled : base.TiledBy family.census) :
    base.live ≤ 2 ^ Full.clog2 family.pointer.family.capacity :=
  (live_eq_of_tiledBy base family.census hTiled).symm.trans_le family.live_le

/-- **The view of a placed family is the view on the placement**, for a base view tiled by the
census. The bound that `onPlacement` takes is `live_le_of_tiledBy`.

Why the premise: `hTiled` says the base view's classes are those of the statement's class
tiles. Without it the two views differ in their live count or their classes. -/
theorem onPlacedFamily_eq_onPlacement (hTiled : base.TiledBy family.census) :
    base.onPlacedFamily family =
      base.onPlacement family.pointer (live_le_of_tiledBy base family hTiled) := by
  have hLive := live_eq_of_tiledBy base family.census hTiled
  unfold BinaryView.onPlacedFamily BinaryView.onPlacement
  congr! 1
  exact (funext hTiled).symm

end BinaryView

end BinaryJoltQed.Piop.Binary
