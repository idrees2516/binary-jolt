import BinaryJoltQed.Piop.Composition.Full.Embedding.AdmittedPlacement
import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Law
import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Layouts
import BinaryJoltQed.Spec.Proofs.Segments.Epoch1

/-!
# The retained agreement at the placement mirror

Without M, the placement mirror keeps the retained placement, and today's model keeps the best
candidate of its search over `chunkCandidates`. This module proves `RetainedSelection` at
`placementMirrors`: the two agree on every in-scope configuration without M.

Both searches pick a least element of the same set, the one-sheet layouts on which the allocator
places the crossing segments, under the same key: the committed sheets, then the native key. The
key determines the layout, so the two least elements coincide.

* With a retained family the mirror runs the retained search. In scope there is no binary family,
  so it tries one pointer digit count, which enters every key the same way, and no Keccak
  partition, so the retained segments are the crossing segments, today's prefix.
* Without one the mirror keeps the default layout, the least one-sheet layout by native key, and
  places nothing. Today's prefix is then empty, so today's search places nothing on every layout
  and also picks the least native key.

The searches differ only where the mirror fails: its default layout needs admitted exponents and
its retained search needs a pointer digit count. Where both succeed the keys are unique per
layout, so no tie-breaking rule matters.

## Main results

* `selectRetained_least`, `placeEmpty_least`: the mirror's two placements are least elements.
* `retainedSelection_placementMirrors`: the retained agreement holds at the mirror.
* `selectionLaw_placementMirrors`: the mirror selects today's placement, with no premise.
* `placementLaw_placementMirrors`: today's placement check admits the projection of every
  placement that passes header admission at the mirror, within the size law.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

local notation "NativeLayout" => _root_.BinaryJoltQed.Full.NativeLayout

/-! ### Folds that append -/

/-- **A monadic fold whose step appends the items of a predicate keeps exactly those items.** -/
theorem mem_of_foldlM {α β : Type} {f : List β → α → Option (List β)} {P : α → β → Prop}
    (step : ∀ found x out, f found x = some out → ∀ y, y ∈ out ↔ y ∈ found ∨ P x y) :
    ∀ (xs : List α) (init out : List β), xs.foldlM f init = some out →
      ∀ y, y ∈ out ↔ y ∈ init ∨ ∃ x ∈ xs, P x y
  | [], init, out, h => by
    simp only [List.foldlM_nil] at h
    obtain rfl : init = out := Option.some.inj h
    simp
  | x :: xs, init, out, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hmid, rest⟩ := h
    intro y
    rw [mem_of_foldlM step xs mid out rest y, step init x mid hmid y]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- Equal leading entries leave the order to the rest of the keys. -/
theorem keyLess_cons_self (a : ℕ) (k l : List ℕ) :
    _root_.BinaryJoltQed.Full.keyLess (a :: k) (a :: l) =
      _root_.BinaryJoltQed.Full.keyLess k l := by
  simp [_root_.BinaryJoltQed.Full.keyLess]

/-! ### The header in scope without M -/

/-- Raising counts to capacities keeps the families, so it keeps the enabled check. -/
theorem enabled_reserved {cfg : Configuration} {entries : Full.Epoch1.RecordEntries}
    (enabled : entries.enabled cfg = true) : entries.reserved.enabled cfg = true := by
  simp only [Full.Epoch1.RecordEntries.enabled, List.all_eq_true] at enabled ⊢
  intro entry mem
  obtain ⟨original, kept, rfl⟩ := List.mem_map.mp mem
  have family := enabled original kept
  split <;> exact family

/-- **A configuration without M reserves no M record.** Every entry has an enabled family, and
the M family is disabled. -/
theorem integerCapacity_sum_eq_zero {cfg : Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (enabled : header.records.enabled cfg = true)
    (noM : cfg.m = false) : ∑ i, header.integerCapacity i = 0 := by
  simp only [Full.Epoch1.RecordEntries.enabled, List.all_eq_true] at enabled
  refine Finset.sum_eq_zero fun i _ => ?_
  have absent : header.records.get (.m i) = none := by
    rw [Full.Epoch1.RecordEntries.get, List.find?_eq_none]
    intro entry mem same
    have family := enabled entry mem
    rw [eq_of_beq same] at family
    simp [_root_.BinaryJoltQed.Full.FamilyKind.enabled, Full.Epoch1.RecordType.family, noM]
      at family
  simp [Spec.Epoch1.Header.integerCapacity, Full.Epoch1.RecordEntries.capacityOf, absent]

/-- Raising counts to capacities keeps the crossing segments. -/
theorem straddleSegments_reserved (logT logKRam : ℕ) (entries : Full.Epoch1.RecordEntries) :
    Full.Epoch1.straddleSegments logT logKRam entries.reserved =
      Full.Epoch1.straddleSegments logT logKRam entries := by
  simp only [Full.Epoch1.straddleSegments, familyCapacity_reserved]

/-- Without a retained family there is no crossing segment. -/
theorem straddleSegments_of_not_retained {logT logKRam : ℕ} {entries : Full.Epoch1.RecordEntries}
    (absent : Full.Epoch1.retained entries = false) :
    Full.Epoch1.straddleSegments logT logKRam entries = [] := by
  have zero : ∀ store, Full.Epoch1.familyCapacity entries (Full.Epoch1.straddleKind store) = 0 := by
    intro store
    have empty : entries.filter (·.type.family == Full.Epoch1.straddleKind store) = [] := by
      rw [List.filter_eq_nil_iff]
      intro entry mem
      have := List.any_eq_false.mp absent entry mem
      cases store <;> simp_all [Full.Epoch1.straddleKind]
    simp [Full.Epoch1.familyCapacity, empty]
  simp [Full.Epoch1.straddleSegments, zero, Full.capacitySpans, Full.bitWidth]

/-- In scope the retained segments on any layout are the crossing segments. -/
theorem retainedSegmentsOn_inScope {cfg : Configuration} {logT logKRam logKBytecode : ℕ}
    {entries : Full.Epoch1.RecordEntries} (scope : cfg.InScope = true)
    (enabled : entries.enabled cfg = true) (native : NativeLayout) (aux : ℕ) :
    Full.Epoch1.retainedSegmentsOn logT logKRam logKBytecode entries native aux =
      some (Full.Epoch1.straddleSegments logT logKRam entries) := by
  simp [Full.Epoch1.retainedSegmentsOn, Full.Epoch1.keccakSegmentsOn,
    keccakPartitions_eq_nil scope enabled, Full.Epoch1.binarySegments,
    binaryFamilies_eq_nil scope enabled]

/-! ### The allocator -/

/-- The mirror's allocator places on a one-sheet layout what today's allocator places. -/
theorem allocate_of_todayAllocate {cfg : Configuration} {native : NativeLayout}
    {logKBytecode logKRam logT : ℕ} {segments : List ℕ} {sheets : ℕ}
    {rects : List _root_.BinaryJoltQed.Full.Rect}
    (placed : todayAllocate cfg native logKBytecode logKRam logT segments = some (sheets, rects)) :
    native.logSheets logKBytecode logKRam = 0 ∧ ∃ rs, Spec.allocate logT
      (Protocol.Layout.fixedColumns + native.indicators logKBytecode logKRam) segments
        (fun _ => false) = some (sheets, rs) ∧ rects = rs.map fullRect := by
  unfold todayAllocate at placed
  split at placed
  · rename_i one
    obtain ⟨⟨s, rs⟩, alloc, same⟩ := Option.map_eq_some_iff.mp placed
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨one, rs, alloc, rfl⟩
  · cases placed

/-- Today's allocator, on a one-sheet layout, gives the mirror's allocation. -/
theorem todayAllocate_of_allocate {cfg : Configuration} {native : NativeLayout}
    {logKBytecode logKRam logT : ℕ} {segments : List ℕ} {sheets : ℕ} {rs : List Spec.Rect}
    (one : native.logSheets logKBytecode logKRam = 0)
    (placed : Spec.allocate logT
      (Protocol.Layout.fixedColumns + native.indicators logKBytecode logKRam) segments
        (fun _ => false) = some (sheets, rs)) :
    todayAllocate cfg native logKBytecode logKRam logT segments =
      some (sheets, rs.map fullRect) := by
  simp only [todayAllocate, one, ↓reduceIte, placed, Option.map_some]

/-- The allocator succeeds only within the row limit and the sheet width. -/
theorem fits_of_allocate {logT used : ℕ} {segments : List ℕ} {leading : ℕ → Bool}
    {result : ℕ × List Spec.Rect}
    (placed : Spec.allocate logT used segments leading = some result) :
    logT ≤ Spec.maxLogRows ∧ used ≤ Protocol.Layout.width := by
  by_cases fits : logT ≤ Spec.maxLogRows ∧ used ≤ Protocol.Layout.width
  · exact fits
  · simp [Spec.allocate, guard, fits] at placed

/-- The allocator places no segment in no extra sheet. -/
theorem allocate_nil {logT used : ℕ} {leading : ℕ → Bool} (rows : logT ≤ Spec.maxLogRows)
    (room : used ≤ Protocol.Layout.width) : Spec.allocate logT used [] leading = some (0, []) := by
  simp [Spec.allocate, guard, rows, room]

/-! ### The default layout -/

/-- The candidates of `NativeLayout.default`, with their keys. -/
def defaultCandidates (logKBytecode logKRam : ℕ) : List (List ℕ × NativeLayout) :=
  (List.range (min _root_.BinaryJoltQed.Full.maxChunks logKBytecode)).flatMap fun i =>
    (List.range (min _root_.BinaryJoltQed.Full.maxChunks logKRam)).filterMap fun j =>
      match _root_.BinaryJoltQed.Full.defaultColumns logKBytecode (i + 1),
          _root_.BinaryJoltQed.Full.defaultColumns logKRam (j + 1) with
      | some bytecode, some ram =>
        if Protocol.Layout.fixedColumns + bytecode + ram ≤ Protocol.Layout.width then
          some ([i + j + 2, max (i + 1) (j + 1), bytecode + ram, j + 1],
            { bytecodeChunks := i + 1
              ramChunks := j + 1 : NativeLayout })
        else none
      | _, _ => none

/-- The default layout is the least candidate. -/
theorem nativeDefault_eq (logKBytecode logKRam : ℕ) :
    _root_.BinaryJoltQed.Full.NativeLayout.default logKBytecode logKRam =
      if !_root_.BinaryJoltQed.Full.layoutExponentsAdmitted logKBytecode logKRam then none
      else (_root_.BinaryJoltQed.Full.leastBy Prod.fst
        (defaultCandidates logKBytecode logKRam)).map Prod.snd := rfl

/-- The candidates of the default layout are the one-sheet layouts, keyed by their native key. -/
theorem mem_defaultCandidates {logKBytecode logKRam : ℕ} {entry : List ℕ × NativeLayout} :
    entry ∈ defaultCandidates logKBytecode logKRam ↔
      OneSheet logKBytecode logKRam entry.2 ∧ entry.1 = keyOf logKBytecode logKRam entry.2 := by
  obtain ⟨key, ⟨b, r⟩⟩ := entry
  simp only [defaultCandidates, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    _root_.BinaryJoltQed.Full.maxChunks]
  constructor
  · rintro ⟨i, -, j, -, h⟩
    split at h
    · rename_i bc rc hb hr
      split at h
      · rename_i fit
        simp only [Option.some.injEq, Prod.mk.injEq,
          _root_.BinaryJoltQed.Full.NativeLayout.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨b1, b2, b3, rfl⟩ := defaultColumns_eq_some.mp hb
        obtain ⟨r1, r2, r3, rfl⟩ := defaultColumns_eq_some.mp hr
        refine ⟨⟨b1, b2, b3, r1, r2, r3, ?_⟩, ?_⟩
        · rw [indicators_eq_widthColumns, ← Nat.add_assoc]
          exact fit
        · rw [keyOf, indicators_eq_widthColumns, show i + j + 2 = i + 1 + (j + 1) by omega]
      · cases h
    · cases h
  · rintro ⟨⟨b1, b2, b3, r1, r2, r3, fit⟩, rfl⟩
    dsimp only at b1 b2 b3 r1 r2 r3
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine ⟨b, by omega, r, by omega, ?_⟩
    rw [defaultColumns_eq_some.mpr ⟨b1, b2, b3, rfl⟩, defaultColumns_eq_some.mpr ⟨r1, r2, r3, rfl⟩]
    rw [indicators_eq_widthColumns, ← Nat.add_assoc] at fit
    simp only [fit, ↓reduceIte]
    rw [keyOf, indicators_eq_widthColumns, show b + r + 2 = b + 1 + (r + 1) by omega]

/-- **The default layout is the least one-sheet layout by native key.**

`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem nativeDefault_least {logKBytecode logKRam : ℕ} {best : NativeLayout}
    (chosen : _root_.BinaryJoltQed.Full.NativeLayout.default logKBytecode logKRam = some best) :
    OneSheet logKBytecode logKRam best ∧
      ∀ other, OneSheet logKBytecode logKRam other →
        _root_.BinaryJoltQed.Full.keyLess (keyOf logKBytecode logKRam other)
          (keyOf logKBytecode logKRam best) = false := by
  rw [nativeDefault_eq] at chosen
  split at chosen
  · cases chosen
  · obtain ⟨m, least, rfl⟩ := Option.map_eq_some_iff.mp chosen
    obtain ⟨mem, minimal⟩ := _root_.BinaryJoltQed.Full.leastBy_least Prod.fst least
    obtain ⟨one, key⟩ := mem_defaultCandidates.mp mem
    refine ⟨one, fun other oneOther => ?_⟩
    have below := minimal (keyOf logKBytecode logKRam other, other)
      (mem_defaultCandidates.mpr ⟨oneOther, rfl⟩)
    rw [key] at below
    exact below

/-! ### The mirror's two placements are least elements -/

/-- The entry that the mirror's retained search records for a layout, a pointer digit count and
the allocator's result. -/
def retainedEntry (logKBytecode logKRam : ℕ) (native : NativeLayout) (digits sheets : ℕ)
    (rects : List _root_.BinaryJoltQed.Full.Rect) :
    List ℕ × _root_.BinaryJoltQed.Full.Placement :=
  ([sheets, native.bytecodeChunks + native.ramChunks,
      max native.bytecodeChunks native.ramChunks, native.indicators logKBytecode logKRam,
      native.ramChunks, digits],
    { native := native
      searched := native
      pointerDigits := some digits
      logSheets := sheets
      integer := none
      integerPointer := none
      integerSegments := []
      rects := rects
      integerRects := []
      classRects := [] })

/-- The layouts that the mirror's retained search tries are the one-sheet layouts. -/
theorem mem_retainedLayouts {logKBytecode logKRam : ℕ} {native : NativeLayout} :
    native ∈ ((_root_.BinaryJoltQed.Full.searchedCounts logKBytecode).flatMap fun bytecode =>
      (_root_.BinaryJoltQed.Full.searchedCounts logKRam).filterMap fun ram =>
        if _root_.BinaryJoltQed.Full.chunkCountAdmitted logKBytecode bytecode &&
            _root_.BinaryJoltQed.Full.chunkCountAdmitted logKRam ram &&
            ({ bytecodeChunks := bytecode, ramChunks := ram } : NativeLayout).logSheets
              logKBytecode logKRam == 0 then
          some ({ bytecodeChunks := bytecode, ramChunks := ram } : NativeLayout)
        else none) ↔
      OneSheet logKBytecode logKRam native := by
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨b, bmem, r, rmem, cond, rfl⟩
    exact (oneSheet_iff_searched logKBytecode logKRam _).mp ⟨bmem, rmem, cond⟩
  · intro one
    obtain ⟨bmem, rmem, cond⟩ := (oneSheet_iff_searched logKBytecode logKRam native).mpr one
    exact ⟨native.bytecodeChunks, bmem, native.ramChunks, rmem, cond, rfl⟩

/-- **The mirror's placement `base` is a least placed one-sheet layout.** It has one sheet, the
allocator places `segments` on it, `base` projects to that layout and allocation, and no placed
one-sheet layout has a smaller key of committed sheets and native key. -/
def LeastPlaced (logT logKBytecode logKRam : ℕ) (segments : List ℕ)
    (base : _root_.BinaryJoltQed.Full.Placement) : Prop :=
  ∃ (best : NativeLayout) (sheets : ℕ) (rects : List Spec.Rect),
    OneSheet logKBytecode logKRam best ∧
    Spec.allocate logT (Protocol.Layout.fixedColumns + best.indicators logKBytecode logKRam)
      segments (fun _ => false) = some (sheets, rects) ∧
    basePlacement base = ⟨best.bytecodeChunks, best.ramChunks, sheets, none, rects⟩ ∧
    ∀ (other : NativeLayout) (s : ℕ) (rs : List Spec.Rect),
      OneSheet logKBytecode logKRam other →
      Spec.allocate logT (Protocol.Layout.fixedColumns + other.indicators logKBytecode logKRam)
        segments (fun _ => false) = some (s, rs) →
      _root_.BinaryJoltQed.Full.keyLess (s :: keyOf logKBytecode logKRam other)
        (sheets :: keyOf logKBytecode logKRam best) = false

variable {outside : OutsidePlacement} {parts : TabledParts}

/-- **The mirror's retained search keeps a least placed one-sheet layout.** In scope there is no
binary family and no Keccak partition, so the search tries the one-sheet layouts with one pointer
digit count, places the crossing segments, and keeps the least key of committed sheets and
native key. The digit count is the last entry of every key, so it does not change the order.

Read `selectRetained_least scope enabled chosen`.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem selectRetained_least {cfg : Configuration} {logT logKRam logKBytecode : ℕ}
    {entries : Full.Epoch1.RecordEntries} {base : _root_.BinaryJoltQed.Full.Placement}
    (scope : cfg.InScope = true) (enabled : entries.enabled cfg = true)
    (chosen : (placementMirrors outside parts).selectRetained cfg logT logKRam logKBytecode
      entries = some base) :
    LeastPlaced logT logKBytecode logKRam (Full.Epoch1.straddleSegments logT logKRam entries)
      base := by
  simp only [Full.Epoch1.Mirrors.selectRetained, placementMirrors,
    binaryFamilies_eq_nil scope enabled, List.isEmpty_nil, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at chosen
  obtain ⟨cands, fold, m, least, rfl⟩ := chosen
  have found := mem_of_foldlM
    (P := fun native y => ∃ d ∈ (_root_.BinaryJoltQed.Full.pointerDigitCounts logT).take 1,
      logT ≤ _root_.BinaryJoltQed.Full.maxLogRows ∧ ∃ ls rects,
        todayAllocate cfg native logKBytecode logKRam logT
          (Full.Epoch1.straddleSegments logT logKRam entries) = some (ls, rects) ∧
        y = retainedEntry logKBytecode logKRam native d ls rects)
    (fun found native out step y => by
      refine mem_of_foldlM (P := fun d y =>
        logT ≤ _root_.BinaryJoltQed.Full.maxLogRows ∧ ∃ ls rects,
          todayAllocate cfg native logKBytecode logKRam logT
            (Full.Epoch1.straddleSegments logT logKRam entries) = some (ls, rects) ∧
          y = retainedEntry logKBytecode logKRam native d ls rects)
        (fun found d out step y => ?_) _ found out step y
      simp only [retainedSegmentsOn_inScope scope enabled] at step
      by_cases rows : _root_.BinaryJoltQed.Full.maxLogRows < logT
      · simp only [rows, ↓reduceIte, Option.some.injEq] at step
        subst step
        simp [show ¬logT ≤ _root_.BinaryJoltQed.Full.maxLogRows by omega]
      · simp only [rows, ↓reduceIte] at step
        rcases alloc : todayAllocate cfg native logKBytecode logKRam logT
          (Full.Epoch1.straddleSegments logT logKRam entries) with _ | ⟨ls, rects⟩
        · simp only [alloc, Option.some.injEq] at step
          subst step
          simp
        · simp only [alloc, Option.some.injEq] at step
          subst step
          simp only [List.mem_append, List.mem_singleton, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro (h | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨by omega, ls, rects, ⟨rfl, rfl⟩, rfl⟩
          · rintro (h | ⟨-, a, b, ⟨rfl, rfl⟩, rfl⟩)
            · exact Or.inl h
            · exact Or.inr rfl)
    _ [] cands fold
  obtain ⟨mem, minimal⟩ := _root_.BinaryJoltQed.Full.leastBy_least Prod.fst least
  obtain ⟨n, nmem, d, dmem, rows, ls, rects, alloc, rfl⟩ :=
    ((found m).mp mem).resolve_left (List.not_mem_nil)
  obtain ⟨-, rs, placed, rfl⟩ := allocate_of_todayAllocate alloc
  have one := mem_retainedLayouts.mp nmem
  refine ⟨n, ls, rs, one, placed, ?_, fun other s rs' oneOther placedOther => ?_⟩
  · have back : baseRect ∘ fullRect = id := funext fun _ => rfl
    simp [basePlacement, retainedEntry, List.map_map, back]
  · have entered := (found (retainedEntry logKBytecode logKRam other d s (rs'.map fullRect))).mpr
      (Or.inr ⟨other, mem_retainedLayouts.mpr oneOther, d, dmem, rows, s, rs'.map fullRect,
        todayAllocate_of_allocate ((logSheets_eq_zero_iff _ _ _).mpr oneOther.2.2.2.2.2.2)
          placedOther, rfl⟩)
    rw [← _root_.BinaryJoltQed.Full.keyLess_append_singleton
      (s :: keyOf logKBytecode logKRam other) (ls :: keyOf logKBytecode logKRam n) d rfl]
    exact minimal _ entered

/-- **Without a retained family the mirror keeps the default layout and places nothing.** The
default layout is the least one-sheet layout by native key, and the allocator places the empty
segment list on every one-sheet layout in no extra sheet.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem placeEmpty_least {cfg : Configuration} {logT logKRam logKBytecode : ℕ}
    {base : _root_.BinaryJoltQed.Full.Placement}
    (chosen : (placementMirrors outside parts).placeEmpty cfg logT logKRam logKBytecode =
      some base) :
    LeastPlaced logT logKBytecode logKRam [] base := by
  simp only [Full.Epoch1.Mirrors.placeEmpty, Option.bind_eq_bind, Option.bind_eq_some_iff]
    at chosen
  obtain ⟨native, dflt, -, -, ⟨ls, rects⟩, alloc, chosen⟩ := chosen
  simp only [Option.some.injEq] at chosen
  subst chosen
  obtain ⟨one, least⟩ := nativeDefault_least dflt
  obtain ⟨-, rs, placed, rfl⟩ := allocate_of_todayAllocate (cfg := cfg) alloc
  obtain ⟨rows, room⟩ := fits_of_allocate placed
  rw [allocate_nil rows room, Option.some.injEq, Prod.mk.injEq] at placed
  obtain ⟨rfl, rfl⟩ := placed
  refine ⟨native, 0, [], one, allocate_nil rows room, rfl, ?_⟩
  intro other s rs oneOther placedOther
  rw [allocate_nil rows (fits_of_allocate placedOther).2, Option.some.injEq, Prod.mk.injEq]
    at placedOther
  obtain ⟨rfl, rfl⟩ := placedOther
  rw [keyLess_cons_self]
  exact least other oneOther

/-- **Without M, the mirror's retained placement projects to today's selected placement.** The
mirror's placement and today's selection are both least placed one-sheet layouts under the key of
committed sheets and native key. The key determines the layout, so they are the same layout with
the same allocation.

Read `retainedSelection_placementMirrors`. It needs no premise.

`stages/link/binary/descriptor.rs::RetainedChoices::choose`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem retainedSelection_placementMirrors :
    RetainedSelection (placementMirrors outside parts) := by
  intro cfg logT logKBytecode header base scope enabled noM placed
  have least : LeastPlaced logT logKBytecode header.logKRam.toNat header.prefix.segments base := by
    rw [Spec.Epoch1.prefix_segments_eq, ← straddleSegments_reserved]
    unfold Full.Epoch1.Mirrors.placeRetained at placed
    split at placed
    · exact selectRetained_least scope (enabled_reserved enabled) placed
    · rename_i absent
      rw [straddleSegments_of_not_retained (Bool.eq_false_iff.mpr absent)]
      exact placeEmpty_least placed
  obtain ⟨best, sheets, rects, one, alloc, projected, least⟩ := least
  obtain ⟨best', sheets', rects', one', alloc', selected, least'⟩ :=
    selectedPlacement_least (integerCapacity_sum_eq_zero header enabled noM) one alloc
  have same := _root_.BinaryJoltQed.Full.keyLess_total (least' best sheets rects one alloc)
    (least best' sheets' rects' one' alloc')
  simp only [keyOf, List.cons.injEq, and_true] at same
  obtain ⟨rfl, sum, -, -, ram⟩ := same
  obtain rfl : best = best' := by
    obtain ⟨b, r⟩ := best
    obtain ⟨b', r'⟩ := best'
    simp only at sum ram
    rw [_root_.BinaryJoltQed.Full.NativeLayout.mk.injEq]
    omega
  rw [alloc, Option.some.injEq, Prod.mk.injEq] at alloc'
  obtain ⟨-, rfl⟩ := alloc'
  rw [projected, selected]

/-- **The placement mirror selects today's placement on every in-scope configuration.** With M
the mirror's M step lifts today's selection, and without M the retained agreement holds.

Read `selectionLaw_placementMirrors`. It needs no premise.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem selectionLaw_placementMirrors : TodaySelectionLaw (placementMirrors outside parts) :=
  todaySelectionLaw_placementMirrors retainedSelection_placementMirrors

/-- **Today's placement check admits the projection of every placement that passes header
admission at the placement mirror.** The shape must be in scope and its registration must follow
the size law of the release rows (`ReleaseSizes`), the premise of `TodayPlacementLaw`.

Read `placementLaw_placementMirrors`. It needs no premise beyond those of the law.

`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::general_sizes` -/
theorem placementLaw_placementMirrors : TodayPlacementLaw (placementMirrors outside parts) :=
  todayPlacementLaw_of_selectionLaw selectionLaw_placementMirrors

end BinaryJoltQed.Spec.Full.Epoch1
