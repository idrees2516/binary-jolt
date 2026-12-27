import BinaryJoltQed.Spec.Full.Epoch1.ProjectedPlacement
import BinaryJoltQed.Spec.Full.Epoch1.PlanLevels

/-!
# The M rectangles of today's placement have the full M segment sizes

Today's placement lists the M rectangles after the crossing prefix. Their sizes are today's M
segments: the advice words, any separate upper segment, then the pointer cells. The full
placement computes its M segments from the reservation instead. This module proves that the two
lists agree, including when today's ranks are padded. It then gives the placement check and
header admission of today's instance without the M rectangle premise.

## Main results

* `integerSegments_adviceLayout`: today's M segments of an advice layout are the reservation's.
* `integerRects_of_instance`: the M rectangle clause holds for today's instance.
* `placementAdmitted_of_instance`: the full placement check, with no premise.
* `headerAdmitted_of_instance`, `planHeaderAdmitted_of_instance`: header admission without the
  M rectangle premise.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### The wide and narrow capacities of a reservation -/

/-- The capacity of the eight doubleword M classes, whose advice is 64 bits wide. -/
private def wideSum (r : Full.IntegerReservation) : ℕ :=
  ∑ i : Fin 13, if i.val < 8 then r.capacities i else 0

/-- The capacity of the five word M classes, whose advice is 32 bits wide. -/
private def narrowSum (r : Full.IntegerReservation) : ℕ :=
  ∑ i : Fin 13, if i.val < 8 then 0 else r.capacities i

/-- The reserved records split into wide and narrow ones. -/
private theorem total_eq (r : Full.IntegerReservation) : r.total = wideSum r + narrowSum r := by
  rw [Full.IntegerReservation.total, ← Fin.sum_univ_def, wideSum, narrowSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

/-- Today's sum of the capacities, over the M classes of the wire format. -/
private theorem reserved_eq (r : Full.IntegerReservation) :
    ∑ i : Fin mClassCount, r.capacities i = wideSum r + narrowSum r := by
  rw [← total_eq, Full.IntegerReservation.total, ← Fin.sum_univ_def]
  rfl

/-- Today's wide capacity, summed over the opcode catalogue, is the doubleword capacity. -/
private theorem wide_eq (r : Full.IntegerReservation) :
    (Piop.Integer.Records.MOpcode.all.map fun opcode =>
      if Piop.Integer.Records.MOpcode.width opcode = 64 then r.capacities opcode.index
      else 0).sum = wideSum r := by
  have order : Piop.Integer.Records.MOpcode.all.map Piop.Integer.Records.MOpcode.index =
      List.finRange 13 := by decide
  rw [wideSum, Fin.sum_univ_def, ← order, List.map_map]
  congr 1

private theorem wideSum_ne_zero (r : Full.IntegerReservation) :
    wideSum r ≠ 0 ↔ ∃ i : Fin 13, i.val < 8 ∧ r.capacities i ≠ 0 := by
  constructor
  · intro ne
    by_contra none
    push Not at none
    refine ne (Finset.sum_eq_zero fun i _ => ?_)
    split
    · exact none i (by assumption)
    · rfl
  · rintro ⟨i, lt, ne⟩ zero
    have term := (Finset.sum_eq_zero_iff.mp zero) i (Finset.mem_univ i)
    simp only [lt, ↓reduceIte] at term
    exact ne term

private theorem narrowSum_ne_zero (r : Full.IntegerReservation) :
    narrowSum r ≠ 0 ↔ ∃ i : Fin 13, ¬ i.val < 8 ∧ r.capacities i ≠ 0 := by
  constructor
  · intro ne
    by_contra none
    push Not at none
    refine ne (Finset.sum_eq_zero fun i _ => ?_)
    split
    · rfl
    · exact none i (by omega)
  · rintro ⟨i, ge, ne⟩ zero
    have term := (Finset.sum_eq_zero_iff.mp zero) i (Finset.mem_univ i)
    simp only [ge, ↓reduceIte] at term
    exact ne term

/-! ### The advice widths of a reservation -/

private theorem mem_widths (r : Full.IntegerReservation) (x : ℕ) :
    x ∈ r.widths ↔ ∃ i : Fin 13, 0 < r.capacities i ∧ Full.mAdviceWidth i = x := by
  simp only [Full.IntegerReservation.widths, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

private theorem widths_values (r : Full.IntegerReservation) :
    ∀ x ∈ r.widths, x = 32 ∨ x = 64 := by
  intro x mem
  obtain ⟨i, _, rfl⟩ := (mem_widths r x).mp mem
  unfold Full.mAdviceWidth
  split <;> simp

private theorem mem_widths_64 (r : Full.IntegerReservation) : 64 ∈ r.widths ↔ wideSum r ≠ 0 := by
  rw [wideSum_ne_zero, mem_widths]
  constructor
  · rintro ⟨i, pos, width⟩
    refine ⟨i, ?_, Nat.pos_iff_ne_zero.mp pos⟩
    by_contra h
    simp [Full.mAdviceWidth, h] at width
  · rintro ⟨i, lt, ne⟩
    exact ⟨i, Nat.pos_of_ne_zero ne, by simp [Full.mAdviceWidth, lt]⟩

private theorem mem_widths_32 (r : Full.IntegerReservation) :
    32 ∈ r.widths ↔ narrowSum r ≠ 0 := by
  rw [narrowSum_ne_zero, mem_widths]
  constructor
  · rintro ⟨i, pos, width⟩
    refine ⟨i, ?_, Nat.pos_iff_ne_zero.mp pos⟩
    intro h
    simp [Full.mAdviceWidth, h] at width
  · rintro ⟨i, ge, ne⟩
    exact ⟨i, Nat.pos_of_ne_zero ne, by simp [Full.mAdviceWidth, ge]⟩

/-- The least of a list of 32s and 64s, from 32 or 64. -/
private theorem foldl_min_eq {l : List ℕ} (values : ∀ x ∈ l, x = 32 ∨ x = 64) :
    ∀ acc, (acc = 32 ∨ acc = 64) →
      l.foldl min acc = if acc = 32 ∨ 32 ∈ l then 32 else 64 := by
  induction l with
  | nil =>
    intro acc start
    rcases start with rfl | rfl <;> simp
  | cons x l ih =>
    intro acc start
    have hx := values x (by simp)
    have tail : ∀ y ∈ l, y = 32 ∨ y = 64 := fun y mem => values y (by simp [mem])
    have next : min acc x = 32 ∨ min acc x = 64 := by
      rcases start with rfl | rfl <;> rcases hx with rfl | rfl <;> decide
    rw [List.foldl_cons, ih tail (min acc x) next]
    rcases start with rfl | rfl <;> rcases hx with rfl | rfl <;> simp

/-- The greatest of a list of 32s and 64s, from 0, 32 or 64. -/
private theorem foldl_max_eq {l : List ℕ} (values : ∀ x ∈ l, x = 32 ∨ x = 64) :
    ∀ acc, (acc = 0 ∨ acc = 32 ∨ acc = 64) →
      l.foldl max acc =
        if acc = 64 ∨ 64 ∈ l then 64 else if acc = 32 ∨ 32 ∈ l then 32 else 0 := by
  induction l with
  | nil =>
    intro acc start
    rcases start with rfl | rfl | rfl <;> simp
  | cons x l ih =>
    intro acc start
    have hx := values x (by simp)
    have tail : ∀ y ∈ l, y = 32 ∨ y = 64 := fun y mem => values y (by simp [mem])
    have next : max acc x = 0 ∨ max acc x = 32 ∨ max acc x = 64 := by
      rcases start with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
    rw [List.foldl_cons, ih tail (max acc x) next]
    rcases start with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> simp

private theorem sharedWidth_eq (r : Full.IntegerReservation) :
    r.sharedWidth = if narrowSum r = 0 then 64 else 32 := by
  rw [Full.IntegerReservation.sharedWidth, foldl_min_eq (widths_values r) 64 (Or.inr rfl)]
  by_cases h : narrowSum r = 0
  · have absent : 32 ∉ r.widths := fun mem => (mem_widths_32 r).mp mem h
    simp [h, absent]
  · simp [h, (mem_widths_32 r).mpr h]

private theorem fullWidth_eq (r : Full.IntegerReservation) (nonzero : r.total ≠ 0) :
    r.fullWidth = if wideSum r = 0 then 32 else 64 := by
  rw [Full.IntegerReservation.fullWidth, foldl_max_eq (widths_values r) 0 (Or.inl rfl)]
  rw [total_eq] at nonzero
  by_cases h : wideSum r = 0
  · have absent : 64 ∉ r.widths := fun mem => (mem_widths_64 r).mp mem h
    have present : 32 ∈ r.widths := (mem_widths_32 r).mpr (by omega)
    simp [h, absent, present]
  · simp [h, (mem_widths_64 r).mpr h]

private theorem slots_eq (r : Full.IntegerReservation) (narrow : narrowSum r ≠ 0) :
    r.slots = wideSum r := by
  rw [Full.IntegerReservation.slots, sharedWidth_eq, ← Fin.sum_univ_def, wideSum]
  simp only [narrow, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases lt : i.val < 8 <;> simp [Full.mAdviceWidth, lt]

private theorem log2_64 : Nat.log2 64 = 6 := by
  rfl

private theorem log2_32 : Nat.log2 32 = 5 := by
  rfl

private theorem clog_32 : Nat.clog 2 32 = 5 := by
  exact Nat.clog_pow 2 5 one_lt_two

/-! ### Today's advice layout in terms of the two capacities -/

private theorem layout_adviceWidth (r : Full.IntegerReservation) (interleave : Bool)
    (chunks : ℕ) :
    (Spec.adviceLayout r.capacities interleave chunks).adviceWidth =
      if narrowSum r = 0 then 6 else 5 := by
  simp only [Spec.adviceLayout, wide_eq, reserved_eq]
  by_cases h : narrowSum r = 0 <;> simp [h]

private theorem layout_inWord (r : Full.IntegerReservation) (interleave : Bool) (chunks : ℕ) :
    (Spec.adviceLayout r.capacities interleave chunks).inWord =
      (decide (0 < wideSum r ∧ wideSum r < wideSum r + narrowSum r) && interleave &&
        (Nat.clog 2 (wideSum r) == Nat.clog 2 (wideSum r + narrowSum r))) := by
  simp only [Spec.adviceLayout, wide_eq, reserved_eq]

private theorem layout_upper (r : Full.IntegerReservation) (interleave : Bool) (chunks : ℕ) :
    (Spec.adviceLayout r.capacities interleave chunks).upper =
      if (decide (0 < wideSum r ∧ wideSum r < wideSum r + narrowSum r) &&
          !(Spec.adviceLayout r.capacities interleave chunks).inWord) then some (wideSum r, 5)
      else none := by
  simp only [Spec.adviceLayout, wide_eq, reserved_eq]

/-! ### The advice segments agree -/

/-- Today's word stride is the reservation's word stride. -/
private theorem stride_eq (r : Full.IntegerReservation) (chunks : ℕ) (nonzero : r.total ≠ 0) :
    (Spec.adviceLayout r.capacities r.inWord chunks).adviceWidth +
        (if (Spec.adviceLayout r.capacities r.inWord chunks).inWord then 1 else 0) =
      r.wordLogStride := by
  rw [layout_adviceWidth, layout_inWord, Full.IntegerReservation.wordLogStride,
    Full.IntegerReservation.upperInWord, Full.IntegerReservation.upperLogStride, sharedWidth_eq,
    fullWidth_eq r nonzero, total_eq]
  rw [total_eq] at nonzero
  by_cases hN : narrowSum r = 0
  · have hW : wideSum r ≠ 0 := by omega
    simp [hN, hW, log2_64]
  · by_cases hW : wideSum r = 0
    · simp [hN, hW, log2_32]
    · have pos : 0 < wideSum r := Nat.pos_of_ne_zero hW
      have lt : wideSum r < wideSum r + narrowSum r := by omega
      rw [slots_eq r hN]
      cases r.inWord <;>
        by_cases hc : Nat.clog 2 (wideSum r) = Nat.clog 2 (wideSum r + narrowSum r) <;>
        simp [hN, hW, pos, lt, log2_32, clog_32, Full.clog2_eq_clog, hc]

/-- Today's separate upper segments are the reservation's. -/
private theorem upper_eq (r : Full.IntegerReservation) (chunks ranks : ℕ)
    (nonzero : r.total ≠ 0) :
    ({ Spec.adviceLayout r.capacities r.inWord chunks with ranks := ranks } :
        Spec.IntegerPlacement).upperSegments =
      if r.upperSegments then (Full.capacitySpans r.slots).map (· + r.upperLogStride)
      else [] := by
  simp only [Spec.IntegerPlacement.upperSegments]
  rw [layout_upper, layout_inWord, Full.IntegerReservation.upperSegments,
    Full.IntegerReservation.upperInWord, Full.IntegerReservation.upperLogStride, sharedWidth_eq,
    fullWidth_eq r nonzero, total_eq]
  rw [total_eq] at nonzero
  by_cases hN : narrowSum r = 0
  · have hW : wideSum r ≠ 0 := by omega
    simp [hN, hW]
  · by_cases hW : wideSum r = 0
    · simp [hN, hW]
    · have pos : 0 < wideSum r := Nat.pos_of_ne_zero hW
      have lt : wideSum r < wideSum r + narrowSum r := by omega
      rw [slots_eq r hN]
      cases r.inWord <;>
        by_cases hc : Nat.clog 2 (wideSum r) = Nat.clog 2 (wideSum r + narrowSum r) <;>
        simp [hN, hW, pos, lt, log2_32, clog_32, Full.clog2_eq_clog, hc,
          dyadicSpans_eq_capacitySpans]

/-- **Today's M segments of an advice layout are the reservation's M segments.** The layout is
today's advice layout of the reservation's capacities and advice choice, with the reservation's
physical ranks. Its segments are the advice words, any upper segment, then the pointer cells.
The reservation gives the same list.

Read `integerSegments_adviceLayout logT chunks r nonzero`. `chunks` is the pointer's digit count
over `logT` trace bits. `nonzero` says some M class has a capacity. Without it the advice widths
are undefined.

`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::segments`,
`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::word_log_stride`,
`crates/binary-jolt-arith/src/family/capacity/table.rs::piece_exponents` -/
theorem integerSegments_adviceLayout (logT chunks : ℕ) (r : Full.IntegerReservation)
    (nonzero : r.total ≠ 0) :
    Spec.integerSegments logT
        { Spec.adviceLayout r.capacities r.inWord chunks with ranks := r.ranks } =
      r.adviceSegments ++
        Full.pieceExponents
          (Full.pointerCommittedBits (Protocol.Layout.balancedWidths logT chunks)) r.ranks := by
  have stride := stride_eq r chunks nonzero
  have upper := upper_eq r chunks r.ranks nonzero
  simp only [Spec.integerSegments, Spec.IntegerPlacement.adviceSegments,
    Full.IntegerReservation.adviceSegments, Full.pieceExponents, dyadicSpans_eq_capacitySpans]
  rw [upper, stride]
  rfl

/-! ### Today's instance -/

/-- Dropping the first list of an append leaves the second. -/
private theorem drop_length_append (l₁ l₂ : List ℕ) : (l₁ ++ l₂).drop l₁.length = l₂ := by
  simp

/-- **Today's instance passes the M rectangle clause.** Each M rectangle of today's placement
has the size of its full M segment.

Read `integerRects_of_instance i`. Today's check gives the rectangle sizes as today's M segments
after the crossing prefix. Today's search gives the M layout from the reservation's capacities,
padded or not. `integerSegments_adviceLayout` equates the two segment lists.

`statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded` -/
theorem integerRects_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    (fullPlacement core).integerRects.map Full.Rect.logCells =
      (fullPlacement core).integerSegments := by
  have pre : (core.header 0).prefix = (core.header i.finalPc).prefix := rfl
  have cells : (fullPlacement core).integerRects.map Full.Rect.logCells =
      (core.placement.rects.map Spec.Rect.logCells).drop
        (core.header i.finalPc).prefix.segments.length := by
    simp only [fullPlacement, pre, List.map_map, List.map_drop]
    rfl
  have single : ∀ (f : Spec.IntegerPlacement → List ℕ) (x : Spec.IntegerPlacement),
      (some x).toList.flatMap f = f x := fun f x => by simp
  have segments : (fullPlacement core).integerSegments = fullIntegerSegments (fullInteger core) :=
    rfl
  rw [cells, i.placement.2.2.2.1, Spec.Placement.prefixedSegments, drop_length_append,
    segments]
  have selected := (selected_of_instance i).2
  cases hI : core.placement.integer with
  | none => simp [fullInteger, fullIntegerSegments, hI]
  | some integer =>
    rw [hI] at selected
    obtain ⟨nonzero, searched⟩ := selected
    have nz : ((List.finRange 13).map fun opcode =>
        core.records.capacityOf (.m opcode)).sum ≠ 0 := nonzero
    let r : Full.IntegerReservation :=
      { capacities := fun opcode => core.records.capacityOf (.m opcode)
        inWord := integer.inWord
        padded := decide (integer.ranks ≠ Full.Epoch1.integerReserved core.records) }
    have reservation : fullInteger core =
        some (r, Protocol.Layout.balancedWidths core.logT integer.pointerChunks) := by
      simp only [fullInteger, hI, Option.bind_some, Full.Epoch1.integerReservation, nz,
        ↓reduceIte, Option.map_some]
      rfl
    have length : (Protocol.Layout.balancedWidths core.logT integer.pointerChunks).length =
        integer.pointerChunks := by
      simp [Protocol.Layout.balancedWidths]
    have projected := projectedLayout_eq (integerReserved_eq_sum core i.finalPc) searched
    rw [length] at projected
    rw [single, reservation]
    exact (congrArg (Spec.integerSegments core.logT) projected).symm.trans
      (integerSegments_adviceLayout core.logT integer.pointerChunks r nz)

/-! ### The checks without the M rectangle premise -/

/-- **Today's instance passes the full placement check.** It is `placementValid_of_instance`
with the M rectangle clause proved.

Read `placementAdmitted_of_instance mirrors i`.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem placementAdmitted_of_instance (mirrors : Full.Epoch1.Mirrors) {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core) :
    Full.Epoch1.PlacementAdmitted mirrors core.logT core.logKRam.toNat core.logKBytecode
      core.records (fullPlacement core) :=
  placementValid_of_instance mirrors i (integerRects_of_instance i)

/-- **Today's instance gives a full shape that passes header admission.** It is
`shapeOf_headerAdmitted_of_instance` with the M rectangle clause proved.

Read `headerAdmitted_of_instance i placementChosen present`. `placementChosen` says the
placement mirror selects the full placement. `present` says the planner accepts the header.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem headerAdmitted_of_instance {mirrors : Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some (fullPlacement core))
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).HeaderAdmitted mirrors :=
  shapeOf_headerAdmitted_of_instance i (integerRects_of_instance i) placementChosen present

/-- **Today's instance passes header admission with a shaped plan.** It is
`shapeOf_planHeaderAdmitted_of_instance` with the M rectangle clause proved.

Read `planHeaderAdmitted_of_instance law i placementChosen present`. `law` says the planner
selects only plans whose levels form an admitted chain. The other premises are those of
`headerAdmitted_of_instance`.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem planHeaderAdmitted_of_instance {mirrors : Full.Epoch1.Mirrors}
    {core : Spec.Epoch1.Shape} (law : PlannerLevelsLaw mirrors) (i : Spec.Epoch1.Instance core)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some (fullPlacement core))
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanHeaderAdmitted mirrors :=
  shapeOf_planHeaderAdmitted_of_instance law i (integerRects_of_instance i) placementChosen
    present

end BinaryJoltQed.Spec.Full.Epoch1
