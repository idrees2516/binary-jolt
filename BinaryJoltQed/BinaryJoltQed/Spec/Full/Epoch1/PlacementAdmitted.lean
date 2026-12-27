import BinaryJoltQed.Spec.Full.Epoch1.PlacementValid
import BinaryJoltQed.Spec.Full.Epoch1.SearchedPlacement
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# Today's placement passes the full placement check

Today's instance checks its placement with `Spec.Epoch1.PlacementAdmitted`. This module proves the
remaining clauses of `Full.Epoch1.PlacementAdmitted` for `fullPlacement core`, and assembles them
with the clauses of `Spec.Full.Epoch1.PlacementValid`.

The proofs read what today's search returns (`selectPlacement_searched`): an address choice, and
an M layout at a frontier pointer whose ranks may be padded.

## Main results

* `trace_of_instance`: the trace exponent of today's instance is between 1 and `logTMax`.
* `integer_of_instance`, `integerPointerWidths_of_instance`, `pointer_of_instance`,
  `rects_of_instance`, `classRects_of_instance`: the clauses of the full placement check.
* `placementValid_of_instance`: the full placement check, given the M rectangle clause.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

open private family_ne_of_disabled from BinaryJoltQed.Spec.Full.Epoch1.BaseGeometry

/-! ### Today's search on the instance -/

/-- The declared M reservation is the sum of the header's M capacities. -/
theorem integerReserved_eq_sum (core : Spec.Epoch1.Shape) (pc : UInt64) :
    Full.Epoch1.integerReserved core.records = ∑ i, (core.header pc).integerCapacity i := by
  rw [Fin.sum_univ_def]
  rfl

/-- **What today's search returned for the instance.** The chunk counts are those of an address
choice. Without M parts the M reservation is zero. With M parts it is not, and the M layout is
today's advice layout at a frontier pointer.

Read `selected_of_instance i`.

`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem selected_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    ChunksFrom (chunkCandidates core.logKBytecode core.logKRam.toNat) core.placement ∧
      match core.placement.integer with
      | none => Full.Epoch1.integerReserved core.records = 0
      | some layout => Full.Epoch1.integerReserved core.records ≠ 0 ∧
          SearchedIntegerLayout core.logT (core.header i.finalPc).integerCapacity layout := by
  have sel := i.placement.1
  unfold Spec.Epoch1.selectedPlacement at sel
  have h := selectPlacement_searched sel
  rw [← integerReserved_eq_sum core i.finalPc] at h
  exact h

/-- A size mask within `allowed` contains only exponents that `allowed` contains. -/
private theorem maskContains_of_within {mask allowed bits : ℕ}
    (contains : _root_.BinaryJoltQed.Full.maskContains mask bits = true)
    (within : mask &&& allowed = mask) :
    _root_.BinaryJoltQed.Full.maskContains allowed bits = true := by
  rw [← within] at contains
  simp only [_root_.BinaryJoltQed.Full.maskContains, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_land] at contains ⊢
  exact ⟨contains.1, contains.2.2⟩

/-- **The trace exponent of today's instance is between 1 and `logTMax`.** The registration
admits the trace exponent. Its trace mask lies within the exponents from 1 to `logTMax`.

Read `trace_of_instance i`.

`descriptor/mod.rs::RegistrationDescriptor::check_parameters` -/
theorem trace_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    1 ≤ core.logT ∧ core.logT ≤ Full.logTMax := by
  have capacities := i.domain.capacities
  simp only [Full.Epoch1.Registration.capacitiesAdmitted, Full.Epoch1.Registration.traceAdmitted,
    Bool.and_eq_true, decide_eq_true_eq] at capacities
  obtain ⟨⟨⟨⟨high, contains⟩, _⟩, _⟩, _⟩ := capacities
  have valid := i.domain.valid
  simp only [Full.Epoch1.Registration.Valid, Full.Epoch1.Registration.valid,
    Bool.and_eq_true] at valid
  have sizes := valid.1.1.1.1.2
  simp only [Full.SizeMasks.valid, Full.maskWithin, Bool.and_eq_true, beq_iff_eq] at sizes
  have allowed := maskContains_of_within contains sizes.1.1.1.1.1.2
  rw [Full.maskContains_exponentMask (by simp [Full.logTMax])] at allowed
  exact ⟨allowed.1, high⟩

/-! ### The native layout and the binary pointer -/

/-- The native layout of the full placement fits one sheet and has admitted chunk counts. -/
theorem native_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    (fullPlacement core).native.logSheets core.logKBytecode core.logKRam.toNat = 0 ∧
      Full.chunkCountAdmitted core.logKBytecode
        (fullPlacement core).native.bytecodeChunks = true ∧
      Full.chunkCountAdmitted core.logKRam.toNat (fullPlacement core).native.ramChunks = true := by
  obtain ⟨⟨choice, mem, bytecode, ram⟩, _⟩ := selected_of_instance i
  have native : (fullPlacement core).native =
      { bytecodeChunks := choice.2.1
        ramChunks := choice.2.2 } := by
    simp only [fullPlacement, bytecode, ram]
  obtain ⟨sheets, _, _, admittedB, admittedR⟩ := searched_of_mem_chunkCandidates mem
  rw [native]
  exact ⟨sheets, admittedB, admittedR⟩

/-- The digit count `⌈logT / 5⌉` is a searched binary pointer digit count. -/
theorem mem_pointerDigitCounts {logT : ℕ} (trace : 1 ≤ logT ∧ logT ≤ Full.logTMax) :
    (logT + 4) / 5 ∈ Full.pointerDigitCounts logT := by
  obtain ⟨low, high⟩ := trace
  simp only [Full.logTMax] at high
  interval_cases logT <;> decide

/-- **Today's instance passes the binary pointer clause.** A retained shape has a pointer of the
first searched digit count, which exists because the trace exponent is between 1 and `logTMax`.

Read `pointer_of_instance i`.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem pointer_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    (Full.Epoch1.retained core.records = true → ∃ d ∈ Full.pointerDigitCounts core.logT,
        (fullPlacement core).pointerDigits = some d) ∧
      (Full.Epoch1.retained core.records = false → (fullPlacement core).pointerDigits = none) := by
  refine ⟨fun retained => ?_, fun retained => by simp [fullPlacement, retained]⟩
  have mem := mem_pointerDigitCounts (trace_of_instance i)
  cases h : Full.pointerDigitCounts core.logT with
  | nil => rw [h] at mem; simp at mem
  | cons d rest => exact ⟨d, by simp, by simp [fullPlacement, retained, h]⟩

/-! ### The M reservation and pointer -/

/-- **Today's instance passes the M reservation clause.** The full reservation takes today's
advice choice and pads exactly when today's ranks exceed the reservation. Without M parts the
reservation is zero.

Read `integer_of_instance i`.

`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::with_native_entries` -/
theorem integer_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    ∃ inWord padded, (fullPlacement core).integer =
      Full.Epoch1.integerReservation core.records inWord padded := by
  have selected := (selected_of_instance i).2
  cases hI : core.placement.integer with
  | none =>
    rw [hI] at selected
    have zero : ((List.finRange 13).map fun opcode =>
        core.records.capacityOf (.m opcode)).sum = 0 := selected
    exact ⟨false, false, by
      simp [fullPlacement, fullInteger, hI, Full.Epoch1.integerReservation, zero]⟩
  | some integer =>
    refine ⟨integer.inWord, decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records), ?_⟩
    simp only [fullPlacement, fullInteger, hI, Option.bind_some]
    cases Full.Epoch1.integerReservation core.records integer.inWord
      (decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records)) <;> rfl

/-- **Today's instance passes the M pointer clause.** The M pointer has today's chunk count. That
count is on the frontier, so Rust's `Pointer::balanced` accepts it.

Read `integerPointerWidths_of_instance i`.

`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place`,
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::balanced` -/
theorem integerPointerWidths_of_instance {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core) :
    ∀ widths ∈ (fullPlacement core).integerPointer,
      ∃ count, Full.balancedPointer core.logT count = some widths := by
  intro widths mem
  have selected := (selected_of_instance i).2
  cases hI : core.placement.integer with
  | none => simp [fullPlacement, fullInteger, hI] at mem
  | some integer =>
    rw [hI] at selected
    obtain ⟨_, interleave, chunks, frontier, layout⟩ := selected
    have count : integer.pointerChunks = chunks := by rcases layout with rfl | rfl <;> rfl
    refine ⟨chunks, ?_⟩
    rw [balancedPointer_of_mem_pointerFrontier (trace_of_instance i).2 frontier, ← count]
    simp only [fullPlacement, fullInteger, hI, Option.bind_some] at mem
    cases Full.Epoch1.integerReservation core.records integer.inWord
      (decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records)) <;>
      simp_all

/-- The M segments of the full placement follow its reservation and pointer. -/
theorem integerSegments_fullPlacement (core : Spec.Epoch1.Shape) :
    (fullPlacement core).integerSegments =
      match (fullPlacement core).integer, (fullPlacement core).integerPointer with
      | some reservation, some widths =>
        reservation.adviceSegments ++
          Full.pieceExponents (Full.pointerCommittedBits widths) reservation.ranks
      | _, _ => [] := by
  simp only [fullPlacement]
  rcases fullInteger core with _ | ⟨reservation, widths⟩ <;> rfl

/-! ### The rectangles -/

/-- **Today's instance passes the retained rectangle clause.** In scope the retained segments
are the crossing segments, which are today's prefix.

Read `rects_of_instance i`.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new` -/
theorem rects_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    Full.Epoch1.retainedSegmentsOf (fullPlacement core) core.logT core.logKRam.toNat
        core.logKBytecode core.records =
      some ((fullPlacement core).rects.map Full.Rect.logCells) := by
  have keccak := keccakPartitions_eq_nil i.scope (enabled_of_instance i)
  have binary := binaryFamilies_eq_nil i.scope (enabled_of_instance i)
  have retained : Full.Epoch1.retainedSegmentsOf (fullPlacement core) core.logT
      core.logKRam.toNat core.logKBytecode core.records =
        some (Full.Epoch1.straddleSegments core.logT core.logKRam.toNat core.records) := by
    simp [Full.Epoch1.retainedSegmentsOf, Full.Epoch1.retainedSegmentsOn,
      Full.Epoch1.keccakSegmentsOn, Full.Epoch1.binarySegments, keccak, binary]
  have pre : (core.header 0).prefix = (core.header i.finalPc).prefix := rfl
  have cells : (fullPlacement core).rects.map Full.Rect.logCells =
      (core.placement.rects.map Spec.Rect.logCells).take
        (core.header i.finalPc).prefix.segments.length := by
    simp only [fullPlacement, pre, List.map_map, List.map_take]
    rfl
  rw [retained, ← prefix_segments_eq_straddleSegments core i.finalPc, cells, i.placement.2.2.2.1]
  simp [Spec.Placement.prefixedSegments]

/-- A configuration in scope has no Xbigint capacity. -/
theorem bigintCapacity_eq_zero {cfg : Configuration}
    {entries : Full.Epoch1.RecordEntries} (scope : cfg.InScope = true)
    (enabled : entries.enabled cfg = true) (flavour : Fin 10) :
    entries.capacityOf (.bigint flavour) = 0 := by
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  have none : entries.get (.bigint flavour) = none := by
    rw [Full.Epoch1.RecordEntries.get, List.find?_eq_none]
    intro entry mem same
    have family : entry.type.family = .bigint := by
      rw [eq_of_beq same]; rfl
    exact family_ne_of_disabled enabled (kind := .bigint)
      (by simp [Full.FamilyKind.enabled, scope]) entry mem family
  simp [Full.Epoch1.RecordEntries.capacityOf, none]

/-- **Today's instance passes the Xbigint rectangle clause.** In scope no Xbigint class has a
capacity, so there are no class segments and no class rectangles.

Read `classRects_of_instance mirrors i`.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
theorem classRects_of_instance (mirrors : Full.Epoch1.Mirrors) {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core) :
    (fullPlacement core).classRects.map Full.Rect.logCells =
      Full.Epoch1.classSegmentsOf (fullPlacement core) mirrors core.logT core.logKRam.toNat
        core.logKBytecode core.records := by
  have none : (fullPlacement core).classRects = [] := rfl
  rw [none, List.map_nil, eq_comm, Full.Epoch1.classSegmentsOf, List.flatMap_eq_nil_iff]
  intro flavour _
  simp [bigintCapacity_eq_zero i.scope (enabled_of_instance i) flavour]

/-! ### The full placement check -/

/-- **Today's instance passes the full placement check, given the M rectangle clause.**

Read `placementValid_of_instance mirrors i integerRects`. `integerRects` says each M rectangle of
today's placement has the size of its full M segment.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem placementValid_of_instance (mirrors : Full.Epoch1.Mirrors) {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core)
    (integerRects : (fullPlacement core).integerRects.map Full.Rect.logCells =
      (fullPlacement core).integerSegments) :
    Full.Epoch1.PlacementAdmitted mirrors core.logT core.logKRam.toNat core.logKBytecode
      core.records (fullPlacement core) where
  integer := integer_of_instance i
  integerPointer := by simp [fullPlacement]
  integerPointerWidths := integerPointerWidths_of_instance i
  integerSegments := integerSegments_fullPlacement core
  nativeCounts := (native_of_instance i).2
  nativeSheets := by rw [(native_of_instance i).1]; exact Nat.zero_le _
  searched := searched_of_instance i
  pointer := pointer_of_instance i
  sheets := by rw [(native_of_instance i).1]; exact Nat.zero_le _
  rects := rects_of_instance i
  integerRects := integerRects
  classRects := classRects_of_instance mirrors i
  validSet := validSet_of_instance i
  avoidsNative := avoidsNative_of_instance i

end BinaryJoltQed.Spec.Full.Epoch1
