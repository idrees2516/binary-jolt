import BinaryJoltQed.Piop.Composition.Full.Embedding.SelectionLaw
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PointerExtras
import BinaryJoltQed.Spec.Full.Epoch1.Planner.TabledBucket
import BinaryJoltQed.Spec.Full.Epoch1.ProjectedPlacement

/-!
# The placement mirror as executable Lean

`Full.Epoch1.Mirrors` is the geometry that Rust computes for a header: the allocator, the M
placement, the BitZ plan and the Xbigint call pointer. This module gives each field a definition
that follows the Rust code.

* The allocator is today's allocator `Spec.allocate`, started from the spare columns right of the
  native columns. Rust starts there on every native layout of one sheet, whatever the
  configuration. The selection calls the allocator only on such layouts.
* The M placement, on a configuration in scope, is today's selected placement, lifted to a full
  placement. Outside scope a crossing prefix may hold Xgf128, Zbc or Keccak segments, which today's
  search does not place, and an Xbigint configuration places its classes instead. That case is a
  parameter `OutsidePlacement` of the definition.
* The plan is the planner model `plannerPlan` at the parts `TabledParts.toParts`. Its prime choice,
  pricing and plan fields stay parameters of `TabledParts`.
* The Xbigint call pointer is rule P7 for a 64-bit advice word under the record budget of 128 bits.

## Main definitions

* `todayAllocate`, `liftPlacement`, `capacityHeader`, `todayIntegers`, `bigintPointerGeometry`.
* `placementMirrors`: the mirror built from them.

## Main results

* `basePlacement_liftPlacement`: the lift of today's selected placement projects back to it.
* `selectedPlacement_capacityHeader`: the header that the mirror builds selects the same
  placement as the proof header.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### The fields -/

/-- **The allocator on a native layout of one sheet.** It runs today's allocator from the spare
columns right of the `81 + indicators` native columns, and returns the committed sheet exponent
and one rectangle per segment, in segment order.

Rust's `Site::new` builds the spare list with `Placement::single_spare(layout.used_columns(), _)`
when the layout has one sheet. On one sheet no address chunk is moved to a sheet boundary, so the
used columns are the fixed columns plus the indicators. Neither step reads the configuration. A
layout of two sheets starts from a different spare list, with the gaps of the sheet padding; the
selection never passes one (`Mirrors.placeEmpty` passes the default layout, and the retained and
M searches keep one sheet), and this allocator returns `none` there.

`crates/binary-jolt-arith/src/family/segments.rs::Site::new`,
`crates/binary-jolt-arith/src/family/segments.rs::Placement::spare`,
`crates/binary-jolt-arith/src/family/segments.rs::Site::place`,
`crates/binary-jolt-arith/src/layout.rs::Layout::from_widths` -/
def todayAllocate (_cfg : Configuration) (native : _root_.BinaryJoltQed.Full.NativeLayout)
    (logKBytecode logKRam logT : ℕ) (segments : List ℕ) :
    Option (ℕ × List _root_.BinaryJoltQed.Full.Rect) :=
  if native.logSheets logKBytecode logKRam = 0 then
    (Spec.allocate logT
        (Protocol.Layout.fixedColumns + native.indicators logKBytecode logKRam) segments
        fun _ => false).map
      fun result => (result.1, result.2.map fullRect)
  else none

/-- **Today's selected placement as a full placement.** The native layout has today's chunk
counts. The searched layout and the binary pointer are those of the retained placement `base`.
The first `prefixCount` rectangles are the retained ones and the rest are the M ones. The M
reservation takes the capacities of `entries`, today's advice choice, and is padded when today's
ranks differ from the reserved records. The M pointer has today's chunk count, balanced over the
trace bits. There are no Xbigint rectangles.

`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded` -/
def liftPlacement (logT : ℕ) (entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries)
    (prefixCount : ℕ) (base : _root_.BinaryJoltQed.Full.Placement) (placement : Spec.Placement) :
    _root_.BinaryJoltQed.Full.Placement :=
  let integer := placement.integer.bind fun layout =>
    (Full.Epoch1.integerReservation entries layout.inWord
        (decide (layout.ranks ≠ Full.Epoch1.integerReserved entries))).map fun reservation =>
      (reservation, Protocol.Layout.balancedWidths logT layout.pointerChunks)
  { native :=
      { bytecodeChunks := placement.bytecodeChunks
        ramChunks := placement.ramChunks }
    searched := base.searched
    pointerDigits := base.pointerDigits
    logSheets := placement.logSheets
    integer := integer.map Prod.fst
    integerPointer := integer.map Prod.snd
    integerSegments := fullIntegerSegments integer
    rects := (placement.rects.take prefixCount).map fullRect
    integerRects := (placement.rects.drop prefixCount).map fullRect
    classRects := [] }

/-- The epoch-1 header that today's search reads for a RAM exponent and capacity entries. The
search reads neither the final PC nor the live counts. -/
def capacityHeader (cfg : Configuration) (logT logKRam : ℕ)
    (entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries) : Spec.Epoch1.Header cfg logT :=
  ⟨UInt8.ofNat logKRam, 0, entries⟩

/-- The M placement of the configurations outside today's scope, for a configuration, `logT`,
`logKRam`, `logKBytecode`, the capacity header and the retained placement. Rust places the
crossing prefix of Xgf128, Zbc and Keccak families jointly with the M records
(`statement/integer.rs::FamilyDescriptor::prefix_entries`), and an Xbigint
configuration places its classes in `FamilyDescriptor::place_classes`
(`statement/bigint.rs::FamilyDescriptor::place_classes`). No Lean model of either exists. -/
abbrev OutsidePlacement : Type :=
  Configuration → ℕ → ℕ → ℕ → _root_.BinaryJoltQed.Full.Epoch1.RecordEntries →
    _root_.BinaryJoltQed.Full.Placement → Option _root_.BinaryJoltQed.Full.Placement

/-- **The M placement.** On a configuration in scope it lifts today's selected placement of the
capacity header. Today's search places the crossing prefix and the M records jointly over the
one-sheet layouts, as `RecordPlacement::with_native_entries` does; with no M capacity it keeps
the retained layout. Outside scope it is `outside`.

`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::with_native_entries` -/
def todayIntegers (outside : OutsidePlacement) (cfg : Configuration)
    (logT logKRam logKBytecode : ℕ) (entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries)
    (base : _root_.BinaryJoltQed.Full.Placement) : Option _root_.BinaryJoltQed.Full.Placement :=
  if cfg.InScope then
    let header := capacityHeader cfg logT logKRam entries
    (Spec.Epoch1.selectedPlacement header logKBytecode).map
      (liftPlacement logT entries header.prefix.segments.length base)
  else outside cfg logT logKRam logKBytecode entries base

/-- **The digit widths of the Xbigint call pointer.** Rust's `BigintPointer::geometry` is the
pointer of `RecordLayout::new(64, log_T, 128)`, rule P7 for a 64-bit advice word under the record
budget of the Xbigint version. Rust fails above `LOG_T_MAX`; the empty list stands for that
failure.

`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::geometry`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::bigint_record_layout`,
`crates/binary-jolt-arith/src/integer/record.rs::RecordLayout::new` -/
def bigintPointerGeometry (logT : ℕ) : List ℕ :=
  (p7Pointer 64 logT 128).getD []

/-- **The placement mirror.** The allocator is `todayAllocate`, the M placement `todayIntegers`,
the plan the planner model and the Xbigint pointer `bigintPointerGeometry`.

Read `placementMirrors outside parts`. `outside` is the M placement outside today's scope, and
`parts` holds the three planner callbacks that no Lean model fixes yet: the prime choice, the
pricing and the plan fields.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`admission/descriptor/joint.rs::RegistrationDescriptor::joint_shape` -/
def placementMirrors (outside : OutsidePlacement) (parts : TabledParts) :
    _root_.BinaryJoltQed.Full.Epoch1.Mirrors where
  bigintPointerWidths := bigintPointerGeometry
  allocate := todayAllocate
  placeIntegers := todayIntegers outside
  plan := plannerPlan parts.toParts

/-! ### The lift projects back -/

/-- **The lift of today's selected placement projects back to it.** The chunk counts, sheets and
rectangles are today's by construction. The M layout is rebuilt from the reservation and the
pointer chunk count, which today's search keeps (`projectedLayout_eq`).

Read `basePlacement_liftPlacement selected`. -/
theorem basePlacement_liftPlacement {logT logKRam logKBytecode prefixCount : ℕ}
    {pre : Spec.Epoch1.Prefix} {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {base : _root_.BinaryJoltQed.Full.Placement} {placement : Spec.Placement}
    (selected : Spec.Epoch1.selectPlacement logT pre (fun i => entries.capacityOf (.m i))
      logKBytecode logKRam = some placement) :
    basePlacement (liftPlacement logT entries prefixCount base placement) = placement := by
  have total : Full.Epoch1.integerReserved entries =
      ∑ i : Fin mClassCount, entries.capacityOf (.m i) := by
    rw [Fin.sum_univ_def]
    rfl
  have chosen := (selectPlacement_searched selected).2
  have rects : ((placement.rects.take prefixCount).map fullRect ++
      (placement.rects.drop prefixCount).map fullRect).map baseRect = placement.rects := by
    have back : ∀ rect, baseRect (fullRect rect) = rect := fun _ => rfl
    simp only [← List.map_append, List.take_append_drop, List.map_map, Function.comp_def, back,
      List.map_id']
  obtain ⟨b, r, s, integer, rs⟩ := placement
  simp only [basePlacement, liftPlacement] at rects chosen ⊢
  rw [rects]
  cases integer with
  | none => rfl
  | some layout =>
    obtain ⟨nonzero, searched⟩ := chosen
    have nz : ((List.finRange 13).map fun opcode => entries.capacityOf (.m opcode)).sum ≠ 0 := by
      rw [← total.trans rfl] at nonzero
      exact nonzero
    simp only [Option.bind_some, Full.Epoch1.integerReservation, nz, ↓reduceIte, Option.map_some]
    exact congrArg (fun x => Spec.Placement.mk b r s (some x) rs)
      (projectedLayout_eq total searched)

/-! ### The capacity header -/

/-- Raising the counts to the capacities keeps each family's capacity sum. -/
theorem familyCapacity_reserved (entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries)
    (kind : _root_.BinaryJoltQed.Full.FamilyKind) :
    Full.Epoch1.familyCapacity entries.reserved kind = Full.Epoch1.familyCapacity entries kind := by
  unfold Full.Epoch1.familyCapacity Full.Epoch1.RecordEntries.reserved
  rw [List.filter_map, List.map_map]
  congr 2
  · funext entry
    simp only [Function.comp_apply]
    split <;> rfl
  · exact List.filter_congr fun entry _ => by
      simp only [Function.comp_apply]
      split <;> rfl

/-- Raising the counts to the capacities keeps each type's capacity. -/
theorem capacityOf_reserved (entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries)
    (type : _root_.BinaryJoltQed.Full.Epoch1.RecordType) :
    entries.reserved.capacityOf type = entries.capacityOf type := by
  unfold Full.Epoch1.RecordEntries.capacityOf Full.Epoch1.RecordEntries.get
    Full.Epoch1.RecordEntries.reserved
  rw [List.find?_map]
  have same : ((fun entry : _root_.BinaryJoltQed.Full.Epoch1.RecordEntry => entry.type == type) ∘
      fun entry : _root_.BinaryJoltQed.Full.Epoch1.RecordEntry => if entry.type.isInteger then
        { entry with count := entry.count.map fun _ => entry.capacity } else entry) =
      fun entry => entry.type == type := by
    funext entry
    simp only [Function.comp_apply]
    split <;> rfl
  rw [same]
  cases (entries.find? fun entry => entry.type == type) with
  | none => rfl
  | some entry =>
    simp only [Option.map_some, Option.getD_some]
    split <;> rfl

/-- **The header that the mirror builds selects the same placement as the proof header.** Today's
search reads the RAM exponent, the family capacities and the M capacities, which the capacity
header keeps.

Read `selectedPlacement_capacityHeader header logKBytecode`. -/
theorem selectedPlacement_capacityHeader {cfg : Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (logKBytecode : ℕ) :
    Spec.Epoch1.selectedPlacement
        (capacityHeader cfg logT header.logKRam.toNat header.records.reserved) logKBytecode =
      Spec.Epoch1.selectedPlacement header logKBytecode := by
  have ram : UInt8.ofNat header.logKRam.toNat = header.logKRam := by simp
  have segments :
      (capacityHeader cfg logT header.logKRam.toNat header.records.reserved).straddlePrefix =
        header.straddlePrefix := by
    funext family
    simp only [Spec.Epoch1.Header.straddlePrefix, Spec.Epoch1.Header.familyReserved,
      familyCapacity_reserved, capacityHeader, ram]
  have packed :
      (capacityHeader cfg logT header.logKRam.toNat header.records.reserved).straddlePackedReads =
        header.straddlePackedReads := by
    funext family
    simp only [Spec.Epoch1.Header.straddlePackedReads, Spec.Epoch1.Header.familyReserved,
      familyCapacity_reserved, capacityHeader, ram]
  have capacity :
      (capacityHeader cfg logT header.logKRam.toNat header.records.reserved).integerCapacity =
        header.integerCapacity := by
    funext i
    exact capacityOf_reserved header.records (.m i)
  unfold Spec.Epoch1.selectedPlacement Spec.Epoch1.Header.prefix
  rw [segments, packed, capacity]
  simp only [capacityHeader, ram]

end BinaryJoltQed.Spec.Full.Epoch1
