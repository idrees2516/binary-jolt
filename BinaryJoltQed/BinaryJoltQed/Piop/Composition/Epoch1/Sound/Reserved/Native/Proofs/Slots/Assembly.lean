import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Tables
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Keys
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Slots.Values

/-!
# The slot and cycle group on the reserved wire

With crossing capacity, the key links and the value reads of the sheets give the coverage
identity, as in `CrossingObligations`. The reserved reader tests both. It therefore tests
`SlotCycleHolds`. Without crossing capacity, the lane residuals clear every crossing bit and
`SlotCycleHolds` holds outright.

## Main results

* `clear_of_lanes`: with no crossing rows, the lane residuals clear every crossing bit.
* `sheets_of_values`: the key links and value reads give `SlotCycleHolds`.
* `slot_cycle_checked`: the reserved reader tests `SlotCycleHolds`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotAssembly

open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle reader)
open CrossingRegistration
open Router.Slots (Checked)
open Straddle (Family ValueReads ValueHolds TableKeyLinkAt linkCycleOf)
open Obligations
open CrossingObligations (HasCrossingCapacity)
open NativeObligations (NoCrossingAccess)
open Constraints.Run (laneRow crossingBit)
open Constraints.Run.Epoch1 (CrossingRow RowsStraddle DeltasMatch laneBase scanPairs
  selectedRowsOfFrame reconstruct)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open SheetExtraction (selectedRows rowAt)
open private NativeObligations.crossing_clear from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Tables
open private Obligations.selected_residual Obligations.live_update from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Proofs.Obligations
open private CrossingRegistration.reservation_enabled from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation
open private CrossingObligations.control_count from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store

variable {s : Shape} (i : Instance s) (D : (Bundle s).Data)

/-- **With no crossing rows, the lane residuals clear every crossing bit.** Assume the load and
store crossing tables have no rows in use (`nilRows`). Zero lane residuals and one-hot chunks then
give `NoCrossingAccess`. The argument needs both premises. This is the pure part of the unreserved
zero-capacity argument. -/
theorem clear_of_lanes (nilRows : (i.frame.decodeTable D.2 .load).live ++
      (i.frame.decodeTable D.2 .store).live = [])
    (lanes : LaneResidualZero i D) (one : ChunksHold i D.2) : NoCrossingAccess i D.2 := by
  obtain ⟨pub, low, _, _, valid⟩ := selectedRowsOfFrame i.frame i.base
    i.source i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  rw [low] at valid
  let r := reader i
  let B := D.2 ⟨0, Nat.two_pow_pos _⟩
  have move (t : ℕ) (w : Protocol.Layout.ChunkWidths) (P : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq P (selectedRows i))
      (cfg : Bytecode.Configuration) (hc : cfg = s.configuration) (base : Rv64i.Word)
      (hb : base = i.base.lowestAddress.toBitVec)
      (res : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
        (Constraints.Run.Epoch1.routedWitness w
          (fun j c => ofBool (B (Fin.cast (congrArg (2 ^ ·) ht) j) c)) [] P
          (Router.Slots.canonicalRoutes cfg w base ((portGeometry i.frame).occupied .load)))
          row cycle = 0) : NoCrossingAccess i D.2 := by
    subst t w cfg base
    obtain rfl := eq_of_heq hp
    exact NativeObligations.crossing_clear valid i.scope B _ one res
  unfold LaneResidualZero at lanes
  rw [IndexedOuter.witness_eq, nilRows] at lanes
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm)
    _ r.config _ (congrArg UInt64.toBitVec r.low) lanes

/-- **The key links and value reads give the slot and cycle group.** Several premises are needed.
They are crossing capacity, zero lane residuals, one-hot chunks and the key links of every family
table. `reads` gives, for each family with nonzero rank, a value witness that reads the trace and
satisfies the value identity. The key links and value reads fix the crossing rows and their deltas.
The packed control equation then gives the coverage identity, as in `CrossingObligations`. Coverage
compares counts modulo two, since the field has characteristic two. -/
theorem sheets_of_values (capacity : HasCrossingCapacity i)
    (lanes : LaneResidualZero i D) (chunks : ChunksHold i D.2)
    (key : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key) α b u)
    (reads : ∀ f, i.frame.ranks f ≠ 0 →
      let t := i.frame.decodeTable D.2
      let rows := (t .load).live ++ (t .store).live
      ∃ view v, ValueReads (t f) view (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1)
        (scanPairs (D.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) v ∧
        ValueHolds (t f) view v) :
    SlotCycleHolds i D.2 := by
  let B := D.2 ⟨0, Nat.two_pow_pos _⟩
  let w := i.frame.widths
  let P := selectedRows i
  let t := i.frame.decodeTable D.2
  let rows := (t .load).live ++ (t .store).live
  let cycles := fun n => (rowAt i D.2 (Fin.ofNat _ n)).1
  have values (f : Family) : ∃ view v, ValueReads (t f) view cycles
      (scanPairs B w P rows (t f)) v ∧ ValueHolds (t f) view v := by
    by_cases absent : i.frame.ranks f = 0
    · have empty := Nat.le_zero.mp ((i.frame.census_live_le_ranks f).trans_eq absent)
      exact ⟨0, NativeObligations.value_of_empty _ empty absent 0 _ _⟩
    exact reads f absent
  refine ⟨key, values, ?_⟩
  have index (j : Fin (2 ^ s.logT)) : Fin.ofNat (2 ^ s.logT) j.val = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have decoded (j : Fin (2 ^ s.logT)) : cycles j.val =
      linkCycleOf s.configuration (laneRow s.configuration B w P j)
        (laneBase rows B w P j) (Protocol.laneParts B w j) :=
    congrArg Prod.fst (congrArg (rowAt i D.2) (index j))
  have updates (row : CrossingRow) (mem : row ∈ rows) :
      Bytecode.straddles row.1.kind.width row.1.offset = true ∧
      (row.1.kind.isStore = true → ∀ r, reconstruct B w P rows row = some r →
        row.2.delta.getD 0 = Straddle.deltaPair r) := by
    obtain ⟨f, live⟩ : ∃ f, row ∈ (t f).live :=
      (List.mem_append.mp mem).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
    exact Obligations.live_update B w P rows s.configuration cycles decoded (t f)
      ⟨i.frame.census_live_le_ranks f, i.frame.ranks_le_pow f⟩ (key f) (values f) row live
  have cross : RowsStraddle rows := fun row mem => (updates row mem).1
  have delta : DeltasMatch B w P rows := fun row mem => (updates row mem).2
  obtain ⟨f, reserved⟩ := capacity
  have enabled := CrossingRegistration.reservation_enabled i.frame f
    (List.mem_filter.mpr ⟨by cases f <;> simp, bne_iff_ne.mpr reserved⟩)
  obtain ⟨pub, low, _, _, valid⟩ := selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  rw [low] at valid
  intro j hj
  let k : Fin (2 ^ s.logT) := ⟨j, hj⟩
  have zero := CrossingObligations.control_count valid i.scope enabled B
    ((portGeometry i.frame).occupied .load) rows cross delta chunks
    (Obligations.selected_residual i D lanes pub) k
  change (ofBool (crossingBit s.configuration B w P k) : F128) +
    (Rv64i.StraddleRecord.recordsAt (Constraints.Run.Epoch1.records B w P rows) k.val).length =
      0 at zero
  rw [Constraints.Run.Epoch1.recordsAt_length_eq_coverCount B w P rows (t .load) (t .store)
    rfl cross, Nat.cast_add] at zero
  change Straddle.boolF (rowAt i D.2 (Fin.ofNat _ k.val)).2 +
    ([ (t .load).records, (t .store).records ].map fun T => Straddle.countTable T j).sum =
      (0 : F128)
  rw [index]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Straddle.countTable, Straddle.pushWeight, VirtualOperands.RecordTable.push, Finset.sum_boole]
  exact zero

/-- **The reserved reader tests the slot and cycle group.** With crossing capacity, it tests the
key links and the value reads of the sheets. Without, the lane residuals and one-hot chunks give
the group outright. -/
theorem slot_cycle_checked (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (lanes : LaneResidualZero i D)
    (chunks : ChunksHold i D.2) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) D (SlotCycleHolds i D.2)
      (fun _ _ => True) (ReservedExtraction.reservedRate on) := by
  by_cases capacity : HasCrossingCapacity i
  · exact (ReservedExtraction.checked_and (SlotKeys.keys_checked on cursor π ρ i D chunks)
      fun _ => SlotValues.values_checked on cursor π ρ i D).weaken
      (fun h => sheets_of_values i D capacity lanes chunks h.1 h.2) (fun _ _ ok => ok)
  have empty := CrossingObligations.noCrossingCapacity_of_not capacity
  have live := NativeObligations.census_live_eq_zero empty i D.2
  have nilRows : (i.frame.decodeTable D.2 .load).live ++
      (i.frame.decodeTable D.2 .store).live = [] := by
    rw [NativeObligations.live_eq_nil _ (live .load), NativeObligations.live_eq_nil _ (live .store),
      List.append_nil]
  have holds := NativeObligations.slotCycleHolds_of_noCrossingAccess empty i D.2
    (clear_of_lanes i D nilRows lanes chunks)
  exact (Obligations.held (S := True)).weaken (fun _ => holds) (fun _ _ _ => trivial)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotAssembly
