import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Packing
import BinaryJoltQed.Piop.Composition.Proofs.Honest.PhysicalCell

/-!
# Physical advice addresses in the epoch-1 suffix

After dropping the prefix rectangles, the packed reader and the tensor
reader locate the same span. The flattened column keeps the sheet index
and the row keeps the cycle index.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCells

open Interactive Integer Integer.Records
open Integer.Bridge (BridgeView committedTable packedPlan)
open private contains covered_span unpack_cell from
  BinaryJoltQed.Piop.Integer.Records.Proofs.Witness.Packing
open private column_bound from BinaryJoltQed.Piop.Composition.Proofs.Pointer

variable {bundle : OracleBundle} {view : BridgeView bundle}

open private cell_value locate_advice shared_sizes shared_covered from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.PhysicalCell

variable (u : FrontPacking) (v : u.ReaderValid)
    {read : bundle.Data → u.packing.placement.Witness}
    (time : view.admitted.logT = u.packing.placement.logT)
    (sheets : view.pointer.committedSheetsLog = u.packing.placement.logSheets)
    (flat : ∀ d j z, view.pointer.cell d j z = read d
      (Fin.ofNat _ (z.val / 256)) (Fin.ofNat _ j.val) (Fin.ofNat 256 z.val))
    (data : bundle.Data)

include time sheets flat in
/-- A valid linear index stays within one sheet column and maps back to the original bit. -/
private theorem rectangle_read (r : Spec.Rect) (inside : r.Inside (u.packing.placement.logT + u.packing.placement.logSheets))
    (i : ℕ) (limit : i < 2 ^ r.logCells) :
    let x := r.column + i % 2 ^ r.logColumns
    let y := r.row + i / 2 ^ r.logColumns
    let addr := (⟨r.column, r.row, r.logColumns⟩ : MRectangle).cell u.packing.placement.logT i
    (∃ j : Fin (2 ^ view.admitted.logT), ∃ z : Fin (256 * 2 ^ (committedTable view).logCommittedSheets),
      some addr = some (j.val, z.val)) ∧
    cellAt (committedTable view) data (some addr) = boolField
      (if hs : y / 2 ^ u.packing.placement.logT < 2 ^ u.packing.placement.logSheets then
        if hc : x < 256 then read data ⟨_, hs⟩ (Fin.ofNat _ y) ⟨_, hc⟩ else false
       else false) := by
  intro x y addr
  have col : x < 256 :=
    (Nat.add_lt_add_left (Nat.mod_lt i (Nat.two_pow_pos r.logColumns)) _).trans_le inside.2.2.2.1
  have bound : 256 * (y / 2 ^ u.packing.placement.logT) + r.column + i % 2 ^ r.logColumns <
      256 * 2 ^ u.packing.placement.logSheets :=
    column_bound u.packing.placement r inside limit
  have sheet : y / 2 ^ u.packing.placement.logT < 2 ^ u.packing.placement.logSheets := by omega
  have tick : y % 2 ^ u.packing.placement.logT < 2 ^ view.admitted.logT := by
    rw [time]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have width : y / 2 ^ u.packing.placement.logT * 256 + x < 256 * 2 ^ (committedTable view).logCommittedSheets := by
    change _ < 256 * 2 ^ view.pointer.committedSheetsLog
    rw [sheets]
    omega
  let j : Fin (2 ^ view.admitted.logT) := ⟨_, tick⟩
  let z : Fin (256 * 2 ^ (committedTable view).logCommittedSheets) := ⟨_, width⟩
  have coords : addr = (j.val, z.val) := Prod.ext rfl (Nat.add_assoc _ _ _)
  refine ⟨⟨j, z, congrArg some coords⟩, ?_⟩
  rw [coords, cell_value, dite_eq_left sheet, dite_eq_left col]
  change boolField (view.pointer.cell data j z) = _
  refine (congrArg boolField (flat data j z)).trans ?_
  have divide : z.val / 256 = y / 2 ^ u.packing.placement.logT := by
    change (y / 2 ^ u.packing.placement.logT * 256 + x) / 256 = _
    rw [mul_comm, Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt col, add_zero]
  have row : Fin.ofNat (2 ^ u.packing.placement.logT) j.val = Fin.ofNat (2 ^ u.packing.placement.logT) y :=
    Fin.ext (Nat.mod_mod _ _)
  have high : Fin.ofNat (2 ^ u.packing.placement.logSheets) (y / 2 ^ u.packing.placement.logT) =
      ⟨_, sheet⟩ := Fin.ext (Nat.mod_eq_of_lt sheet)
  have low : Fin.ofNat 256 z.val = ⟨_, col⟩ := Fin.ext (Nat.mul_add_mod_of_lt col)
  rw [divide, high, row, low]

include v time sheets flat in
/-- Matching span sizes and coverage suffice to identify a physical read in any group. -/
private theorem group_read (blocks : List RecordSpan) (start rank index : ℕ)
    (sizes : ∀ k s, blocks[k]? = some s →
      (u.packing.placement.rectangles.map Spec.Rect.logCells)[start + k]? =
        some (s.logRecords + s.logWidth))
    (covered : ∃ s ∈ blocks, contains s rank index)
    (addr : Option (ℕ × ℕ))
    (located : addr = packedCell (spans blocks (u.packing.placement.rectangles.drop start))
      u.packing.placement.logT rank index) :
    let p := u.packing.placement
    (∃ j : Fin (2 ^ view.admitted.logT), ∃ z : Fin (256 * 2 ^ (committedTable view).logCommittedSheets),
      addr = some (j.val, z.val)) ∧
    cellAt (committedTable view) data addr =
      boolField (p.packedBit (read data) blocks start rank index) := by
  intro p
  subst addr
  unfold spans
  rw [locate_advice]
  let hit : RecordSpan × Spec.Rect → Bool := fun (s, _) =>
    decide (s.first ≤ rank ∧ rank < s.first + 2 ^ s.logRecords ∧
      s.offset ≤ index ∧ index < s.offset + 2 ^ s.logWidth)
  dsimp only [RecordPlacement.packedBit]
  cases found : (blocks.zip (p.rectangles.drop start)).find? hit with
  | none =>
    obtain ⟨s, member, bounds⟩ := covered
    obtain ⟨k, present⟩ := List.mem_iff_getElem?.mp member
    have size := sizes k s present
    rw [List.getElem?_map] at size
    obtain ⟨r, placed, _⟩ := Option.map_eq_some_iff.mp size
    have pair : (s, r) ∈ blocks.zip (p.rectangles.drop start) :=
      List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr
        ⟨present, by rw [List.getElem?_drop]; exact placed⟩⟩
    exact False.elim (List.find?_eq_none.mp found _ pair (decide_eq_true bounds))
  | some pair =>
    obtain ⟨s, r⟩ := pair
    have bounds := List.find?_some found
    simp only [hit, decide_eq_true_eq] at bounds
    obtain ⟨k, present⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    obtain ⟨member, placed⟩ := List.getElem?_zip_eq_some.mp present
    rw [List.getElem?_drop] at placed
    have size := sizes k s member
    change (p.rectangles.map Spec.Rect.logCells)[start + k]? = _ at size
    rw [List.getElem?_map, placed, Option.map_some, Option.some.injEq] at size
    have inside := ((u.admitted v).2.2.2.2.2.2.2.1 r (List.mem_of_getElem? placed)).1
    have limit := (unpack_cell (fun _ _ => false) s rank index bounds).1
    rw [← size] at limit
    exact rectangle_read u time sheets flat data r inside _ limit

include v time sheets flat in
/-- The shared advice tensor reads the packed word, including any interleaved upper half. -/
private theorem shared_cell (rank index : ℕ) (hr : rank < u.packing.placement.ranks)
    (hi : index < 2 ^ u.packing.placement.wordLogStride) :
    let p := u.packing.placement
    let addr := packedCell u.physical.advice (packedPlan u.packing).logT rank index
    (∃ j : Fin (2 ^ view.admitted.logT), ∃ z : Fin (256 * 2 ^ (committedTable view).logCommittedSheets),
      addr = some (j.val, z.val)) ∧
    cellAt (committedTable view) data addr =
      boolField (p.packedBit (read data) p.sharedSpans 0 rank index) := by
  intro p addr
  have blocks : u.physical.advice = spans p.sharedSpans (p.rectangles.drop 0) := by
    simp only [FrontPacking.physical, p, List.drop_zero]
  have domain : (packedPlan u.packing).logT = p.logT := rfl
  have same := congrArg₂ (fun blocks t => packedCell blocks t rank index) blocks domain
  exact group_read u v time sheets flat data p.sharedSpans 0 rank index
    (shared_sizes p (u.admitted v)) (shared_covered p hr hi) addr same

include v time sheets flat in
/-- The upper tensor reads the upper span that contains the compact slot. -/
private theorem upper_cell (rank index : ℕ) (mixed : u.packing.placement.mixed)
    (plain : u.packing.placement.interleaved = false)
    (hr : rank < u.packing.placement.wideCount) (hi : index < 32) :
    let p := u.packing.placement
    let addr := packedCell u.physical.upper (packedPlan u.packing).logT rank index
    (∃ j : Fin (2 ^ view.admitted.logT), ∃ z : Fin (256 * 2 ^ (committedTable view).logCommittedSheets),
      addr = some (j.val, z.val)) ∧
    cellAt (committedTable view) data addr =
      boolField (p.packedBit (read data) p.upperSpans p.sharedSpans.length rank index) := by
  intro p addr
  have upper : p.upperSpans = Integer.Records.recordSpans p.wideCount (2 ^ 5) := by
    simp [RecordPlacement.upperSpans, show p.mixed = true from mixed,
      show p.interleaved = false from plain]
  have same : addr =
      packedCell (spans p.upperSpans (p.rectangles.drop p.sharedSpans.length)) p.logT rank index :=
    rfl
  refine group_read u v time sheets flat data p.upperSpans p.sharedSpans.length rank index ?_ ?_ addr same
  · intro k s present
    have bound := (List.getElem?_eq_some_iff.mp present).choose
    have sizes : p.rectangles.map Spec.Rect.logCells =
        (p.sharedSpans ++ p.upperSpans ++ p.pointerSpans).map
          (fun s => s.logRecords + s.logWidth) := (u.admitted v).2.2.2.2.2.2.1.2.2.2.2
    change (p.rectangles.map Spec.Rect.logCells)[p.sharedSpans.length + k]? = _
    simp only [sizes, List.map_append, List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using bound)]
    simp only [List.getElem?_map, present, Option.map_some]
  · rw [upper]
    exact covered_span hr (lt_of_lt_of_eq hi (by norm_num))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCells
