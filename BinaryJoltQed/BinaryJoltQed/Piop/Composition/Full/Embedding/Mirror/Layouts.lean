import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Order

/-!
# The one-sheet layouts of the placement searches

Three searches pick a native layout: today's `selectPlacement` over `chunkCandidates`, the mirror's
retained search over `searchedCounts`, and the default layout `NativeLayout.default` over
`defaultColumns`. This module shows that the three range over the same layouts, those of
`OneSheet`, with the same native key `nativeKeyOf`, and that without M today's search keeps a
layout of least key and committed sheets among those that the allocator places.

## Main definitions

* `OneSheet`: admitted chunk counts whose indicators fit one sheet after the fixed columns.
* `nativeKeyOf`, `keyOf`: the native key of a layout, as a tuple and as a list.

## Main results

* `mem_chunkCandidates`: today's address choices are the one-sheet layouts with their keys.
* `oneSheet_iff_searched`: the mirror's searched layouts of one sheet are the one-sheet layouts.
* `defaultColumns_eq_some`: the default layout's columns are the indicators of balanced digits.
* `selectedPlacement_least`: without M, today's selection is the least placed layout.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

local notation "NativeLayout" => _root_.BinaryJoltQed.Full.NativeLayout

/-- **A native layout of one sheet.** Each address has from `⌈bits/5⌉` to `min(12, bits)`
balanced chunks, and the indicator columns of all chunks fit one sheet of 256 columns after the
81 fixed columns. Rust's `chunk_count_candidates` lists these layouts, and the retained search
tries them. Read `OneSheet logKBytecode logKRam native`.

`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
def OneSheet (logKBytecode logKRam : ℕ) (native : NativeLayout) : Prop :=
  1 ≤ native.bytecodeChunks ∧ native.bytecodeChunks ≤ min 12 logKBytecode ∧
    logKBytecode ≤ 5 * native.bytecodeChunks ∧
    1 ≤ native.ramChunks ∧ native.ramChunks ≤ min 12 logKRam ∧ logKRam ≤ 5 * native.ramChunks ∧
    Protocol.Layout.fixedColumns + native.indicators logKBytecode logKRam ≤ Protocol.Layout.width

/-- The native key of a layout in today's search: the chunk count, the larger count, the
indicator columns and the RAM count. -/
def nativeKeyOf (logKBytecode logKRam : ℕ) (native : NativeLayout) : ℕ × ℕ × ℕ × ℕ :=
  (native.bytecodeChunks + native.ramChunks, max native.bytecodeChunks native.ramChunks,
    native.indicators logKBytecode logKRam, native.ramChunks)

/-- The native key as a list, the tail of the mirror's selection key. -/
def keyOf (logKBytecode logKRam : ℕ) (native : NativeLayout) : List ℕ :=
  [native.bytecodeChunks + native.ramChunks, max native.bytecodeChunks native.ramChunks,
    native.indicators logKBytecode logKRam, native.ramChunks]

/-- The indicator columns of a layout are those of its two balanced digit lists. -/
theorem indicators_eq_widthColumns (logKBytecode logKRam : ℕ) (native : NativeLayout) :
    native.indicators logKBytecode logKRam =
      widthColumns (Protocol.Layout.balancedWidths logKBytecode native.bytecodeChunks) +
        widthColumns (Protocol.Layout.balancedWidths logKRam native.ramChunks) := by
  simp only [_root_.BinaryJoltQed.Full.NativeLayout.indicators,
    _root_.BinaryJoltQed.Full.NativeLayout.widths, widthColumns, List.map_append, List.sum_append]

/-- Rust's chunk test `⌈bits / count⌉ ≤ 5` says `bits ≤ 5 · count`. -/
theorem chunksFit_eq_true {bits count : ℕ} (positive : 0 < count) :
    chunksFit bits count = true ↔ bits ≤ 5 * count := by
  simp only [chunksFit, decide_eq_true_eq]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul positive]
  omega

/-- **Today's address choices are the one-sheet layouts, each with its native key.**

Read `mem_chunkCandidates`.

`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem mem_chunkCandidates {logKBytecode logKRam : ℕ} {choice : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ} :
    choice ∈ chunkCandidates logKBytecode logKRam ↔
      ∃ native : NativeLayout, OneSheet logKBytecode logKRam native ∧
        choice = (nativeKeyOf logKBytecode logKRam native, native.bytecodeChunks,
          native.ramChunks) := by
  simp only [chunkCandidates, List.mem_flatMap, List.mem_filter, List.mem_range'_1,
    List.mem_filterMap]
  constructor
  · rintro ⟨b, ⟨hb, fb⟩, r, ⟨hr, fr⟩, eq⟩
    split at eq
    · cases eq
    · next room =>
      cases eq
      have fitB := (chunksFit_eq_true (by omega)).mp fb
      have fitR := (chunksFit_eq_true (by omega)).mp fr
      refine ⟨⟨b, r⟩, ?_, ?_⟩
      · simp only [OneSheet, indicators_eq_widthColumns]
        exact ⟨by omega, by omega, fitB, by omega, by omega, fitR, by omega⟩
      · simp only [nativeKeyOf, indicators_eq_widthColumns]
  · rintro ⟨⟨b, r⟩, one, rfl⟩
    simp only [OneSheet, indicators_eq_widthColumns] at one
    obtain ⟨b1, b2, b3, r1, r2, r3, room⟩ := one
    refine ⟨b, ⟨by omega, (chunksFit_eq_true (by omega)).mpr b3⟩, r,
      ⟨by omega, (chunksFit_eq_true (by omega)).mpr r3⟩, ?_⟩
    simp only [nativeKeyOf, indicators_eq_widthColumns,
      show ¬Protocol.Layout.width < Protocol.Layout.fixedColumns +
        (widthColumns (Protocol.Layout.balancedWidths logKBytecode b) +
          widthColumns (Protocol.Layout.balancedWidths logKRam r)) by omega, ↓reduceIte]

/-- Chunks placed from column `s` start at `s` plus their indicators or later. -/
theorem le_startAt_length (s : ℕ) (ks : List ℕ) :
    s + (ks.map Protocol.Layout.indicators).sum ≤ Protocol.Layout.startAt s ks ks.length := by
  induction ks generalizing s with
  | nil => simp [Protocol.Layout.startAt]
  | cons k ks ih =>
    have pad : s ≤ Protocol.Layout.padStart s k := by
      unfold Protocol.Layout.padStart
      split <;> omega
    have := ih (Protocol.Layout.padStart s k + Protocol.Layout.indicators k)
    simp only [List.length_cons, Protocol.Layout.startAt, List.map_cons, List.sum_cons]
    omega

/-- Chunks placed from column `s` without crossing a sheet end at `s` plus their indicators. -/
theorem startAt_length_of_room {s : ℕ} {ks : List ℕ}
    (room : s + (ks.map Protocol.Layout.indicators).sum ≤ Protocol.Layout.width) :
    Protocol.Layout.startAt s ks ks.length = s + (ks.map Protocol.Layout.indicators).sum := by
  induction ks generalizing s with
  | nil => simp [Protocol.Layout.startAt]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons] at room
    have pad : Protocol.Layout.padStart s k = s := by
      have : s % Protocol.Layout.width ≤ s := Nat.mod_le _ _
      unfold Protocol.Layout.padStart
      split <;> omega
    simp only [List.length_cons, Protocol.Layout.startAt, pad]
    rw [ih (by omega)]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The indicators in placement order, RAM first, are those of the layout. -/
private theorem placement_indicators (logKBytecode logKRam : ℕ) (native : NativeLayout) :
    ((Protocol.Layout.placementWidths (native.widths logKBytecode logKRam)).map
      Protocol.Layout.indicators).sum = native.indicators logKBytecode logKRam := by
  simp only [Protocol.Layout.placementWidths, _root_.BinaryJoltQed.Full.NativeLayout.indicators,
    List.map_append, List.sum_append]
  omega

/-- **A layout has one sheet exactly when its indicators fit after the fixed columns.** The used
columns include the sheet padding, which a layout that fits one sheet does not need. -/
theorem logSheets_eq_zero_iff (logKBytecode logKRam : ℕ) (native : NativeLayout) :
    native.logSheets logKBytecode logKRam = 0 ↔
      Protocol.Layout.fixedColumns + native.indicators logKBytecode logKRam ≤
        Protocol.Layout.width := by
  have low := le_startAt_length Protocol.Layout.fixedColumns
    (Protocol.Layout.placementWidths (native.widths logKBytecode logKRam))
  rw [placement_indicators] at low
  simp only [_root_.BinaryJoltQed.Full.NativeLayout.logSheets,
    _root_.BinaryJoltQed.Full.NativeLayout.usedColumns, _root_.BinaryJoltQed.Full.clog2_eq_clog,
    Protocol.Layout.usedColumns]
  constructor
  · intro zero
    by_contra wide
    have two : 1 < (Protocol.Layout.startAt Protocol.Layout.fixedColumns
        (Protocol.Layout.placementWidths (native.widths logKBytecode logKRam))
        (Protocol.Layout.placementWidths (native.widths logKBytecode logKRam)).length +
          Protocol.Layout.width - 1) / Protocol.Layout.width := by
      simp only [Protocol.Layout.width] at wide ⊢
      omega
    have := Nat.clog_pos (b := 2) (by omega) two
    omega
  · intro room
    have used := startAt_length_of_room (s := Protocol.Layout.fixedColumns)
      (ks := Protocol.Layout.placementWidths (native.widths logKBytecode logKRam))
      (by rw [placement_indicators]; exact room)
    rw [used, placement_indicators]
    exact Nat.clog_of_right_le_one (by simp only [Protocol.Layout.width] at room ⊢; omega) 2

/-- A searched and admitted chunk count is one of today's chunk counts. -/
theorem searched_iff (bits count : ℕ) :
    (count ∈ _root_.BinaryJoltQed.Full.searchedCounts bits ∧
      _root_.BinaryJoltQed.Full.chunkCountAdmitted bits count = true) ↔
      1 ≤ count ∧ count ≤ min 12 bits ∧ bits ≤ 5 * count := by
  simp only [_root_.BinaryJoltQed.Full.searchedCounts, List.mem_filter, List.mem_range,
    _root_.BinaryJoltQed.Full.searchedCount, _root_.BinaryJoltQed.Full.chunkCountAdmitted,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [_root_.BinaryJoltQed.Full.maxChunks, _root_.BinaryJoltQed.Full.maxExecutionChunkBits]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- **The mirror's searched layouts of one sheet are the one-sheet layouts.** The retained search
takes each count from `searchedCounts`, checks `chunkCountAdmitted` and keeps one sheet.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem oneSheet_iff_searched (logKBytecode logKRam : ℕ) (native : NativeLayout) :
    (native.bytecodeChunks ∈ _root_.BinaryJoltQed.Full.searchedCounts logKBytecode ∧
      native.ramChunks ∈ _root_.BinaryJoltQed.Full.searchedCounts logKRam ∧
      (_root_.BinaryJoltQed.Full.chunkCountAdmitted logKBytecode native.bytecodeChunks &&
        _root_.BinaryJoltQed.Full.chunkCountAdmitted logKRam native.ramChunks &&
        native.logSheets logKBytecode logKRam == 0) = true) ↔
      OneSheet logKBytecode logKRam native := by
  simp only [Bool.and_eq_true, beq_iff_eq, logSheets_eq_zero_iff, OneSheet]
  have hb := searched_iff logKBytecode native.bytecodeChunks
  have hr := searched_iff logKRam native.ramChunks
  constructor
  · rintro ⟨mb, mr, ⟨ab, ar⟩, room⟩
    obtain ⟨b1, b2, b3⟩ := hb.mp ⟨mb, ab⟩
    obtain ⟨r1, r2, r3⟩ := hr.mp ⟨mr, ar⟩
    exact ⟨b1, b2, b3, r1, r2, r3, room⟩
  · rintro ⟨b1, b2, b3, r1, r2, r3, room⟩
    obtain ⟨mb, ab⟩ := hb.mpr ⟨b1, b2, b3⟩
    obtain ⟨mr, ar⟩ := hr.mpr ⟨r1, r2, r3⟩
    exact ⟨mb, mr, ⟨ab, ar⟩, room⟩

/-- The indicator columns of `n` digits, the first `r` of which are one bit wider, plus `n`. -/
private theorem indicatorSum (q r : ℕ) : ∀ n : ℕ,
    ((List.range n).map fun c => Protocol.Layout.indicators (q + if c < r then 1 else 0)).sum +
        n = n * 2 ^ q + min n r * 2 ^ q
  | 0 => by simp
  | n + 1 => by
    have ih := indicatorSum q r n
    have pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    simp only [Protocol.Layout.indicators] at ih ⊢
    generalize ((List.range n).map fun c => 2 ^ (q + if c < r then 1 else 0) - 1).sum = S at ih ⊢
    by_cases lt : n < r
    · simp only [lt, ↓reduceIte, show min (n + 1) r = min n r + 1 by omega, Nat.pow_succ,
        Nat.add_mul, Nat.one_mul] at ih ⊢
      generalize 2 ^ q = P at ih pos ⊢
      omega
    · simp only [lt, ↓reduceIte, show min (n + 1) r = min n r by omega, Nat.add_zero,
        Nat.add_mul, Nat.one_mul] at ih ⊢
      generalize 2 ^ q = P at ih pos ⊢
      omega

/-- The indicator columns of balanced digits, plus the digit count. -/
private theorem widthColumns_balancedWidths (bits count : ℕ) (positive : 0 < count) :
    widthColumns (Protocol.Layout.balancedWidths bits count) + count =
      count * 2 ^ (bits / count) + bits % count * 2 ^ (bits / count) := by
  have key := indicatorSum (bits / count) (bits % count) count
  rw [Nat.min_eq_right (Nat.mod_lt _ positive).le] at key
  simpa only [widthColumns, Protocol.Layout.balancedWidths, List.map_map, Function.comp_def]
    using key

/-- **The default layout's columns are the indicators of balanced digits.** `defaultColumns`
counts them in closed form; it is defined on the counts that today's search admits. -/
theorem defaultColumns_eq_some {bits count columns : ℕ} :
    _root_.BinaryJoltQed.Full.defaultColumns bits count = some columns ↔
      1 ≤ count ∧ count ≤ min 12 bits ∧ bits ≤ 5 * count ∧
        columns = widthColumns (Protocol.Layout.balancedWidths bits count) := by
  unfold _root_.BinaryJoltQed.Full.defaultColumns
  simp only [_root_.BinaryJoltQed.Full.maxChunks, _root_.BinaryJoltQed.Full.maxChunkBits]
  by_cases bad : count = 0 ∨ bits < count ∨ 12 < count ∨ count * 5 < bits
  · simp only [bad, ↓reduceIte]
    constructor
    · intro h
      cases h
    · rintro ⟨h1, h2, h3, -⟩
      omega
  · simp only [bad, ↓reduceIte]
    have w := widthColumns_balancedWidths bits count (by omega)
    have low : count ≤ count * 2 ^ (bits / count) :=
      Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    simp only [Option.some.injEq, Nat.mul_sub_one]
    constructor
    · intro h
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨-, -, -, rfl⟩
      omega

/-! ### Today's search without M -/

/-- Without M digits a placement attempt runs the allocator once, with no word to align. -/
theorem placeCandidate_none (logT : ℕ) (pre : Spec.Epoch1.Prefix) (key : ℕ × ℕ × ℕ × ℕ)
    (b r : ℕ) :
    Spec.Epoch1.placeCandidate logT pre (key, b, r) none =
      (Spec.allocate logT (Protocol.Layout.fixedColumns + key.2.2.1) pre.segments
        fun _ => false).map fun result =>
          ⟨⟨b, r, result.1, none, result.2⟩, key, false, false⟩ := by
  have segments : (⟨b, r, 0, none, []⟩ : Spec.Placement).prefixedSegments logT pre.segments =
      pre.segments := by
    simp [Spec.Placement.prefixedSegments]
  simp only [Spec.Epoch1.placeCandidate, segments]
  cases Spec.allocate logT (Protocol.Layout.fixedColumns + key.2.2.1) pre.segments
    (fun _ => false) with
  | none => rfl
  | some result => simp

/-- Today's candidates without M: each address choice that the allocator places. -/
def todayCandidates (logT : ℕ) (pre : Spec.Epoch1.Prefix) (logKBytecode logKRam : ℕ) :
    List Spec.Candidate :=
  (chunkCandidates logKBytecode logKRam).filterMap fun choice =>
    Spec.Epoch1.placeCandidate logT pre choice none

/-- Without M capacities, today's selection is the best of its candidates. -/
theorem selectPlacement_of_zero {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {logKBytecode logKRam : ℕ}
    (zero : ∑ i, capacities i = 0) :
    Spec.Epoch1.selectPlacement logT pre capacities logKBytecode logKRam =
      (((todayCandidates logT pre logKBytecode logKRam).mergeSort
        Spec.Candidate.before).head?).map (·.placement) := by
  unfold Spec.Epoch1.selectPlacement todayCandidates
  dsimp only
  cases ((List.filterMap (fun choice => Spec.Epoch1.placeCandidate logT pre choice none)
      (chunkCandidates logKBytecode logKRam)).mergeSort Spec.Candidate.before).head? with
  | none => rfl
  | some c => simp [zero]

/-- **Without M, today's selection is the least placed layout.** If the allocator places the
prefix on some one-sheet layout, today's model selects the placement of a one-sheet layout `n'`,
and no placed one-sheet layout has a smaller key of committed sheets and native key.

Read `selectedPlacement_least zero one placed`. `zero` says that the header reserves no M record.

`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem selectedPlacement_least {cfg : Configuration} {logT logKBytecode : ℕ}
    {header : Spec.Epoch1.Header cfg logT} (zero : ∑ i, header.integerCapacity i = 0)
    {native : NativeLayout} {sheets : ℕ} {rects : List Spec.Rect}
    (one : OneSheet logKBytecode header.logKRam.toNat native)
    (placed : Spec.allocate logT
      (Protocol.Layout.fixedColumns + native.indicators logKBytecode header.logKRam.toNat)
      header.prefix.segments (fun _ => false) = some (sheets, rects)) :
    ∃ (best : NativeLayout) (sheets' : ℕ) (rects' : List Spec.Rect),
      OneSheet logKBytecode header.logKRam.toNat best ∧
      Spec.allocate logT
        (Protocol.Layout.fixedColumns + best.indicators logKBytecode header.logKRam.toNat)
        header.prefix.segments (fun _ => false) = some (sheets', rects') ∧
      Spec.Epoch1.selectedPlacement header logKBytecode =
        some ⟨best.bytecodeChunks, best.ramChunks, sheets', none, rects'⟩ ∧
      ∀ (other : NativeLayout) (s : ℕ) (rs : List Spec.Rect),
        OneSheet logKBytecode header.logKRam.toNat other →
        Spec.allocate logT
          (Protocol.Layout.fixedColumns + other.indicators logKBytecode header.logKRam.toNat)
          header.prefix.segments (fun _ => false) = some (s, rs) →
        _root_.BinaryJoltQed.Full.keyLess (s :: keyOf logKBytecode header.logKRam.toNat other)
          (sheets' :: keyOf logKBytecode header.logKRam.toNat best) = false := by
  have mem : ∀ (other : NativeLayout) (s : ℕ) (rs : List Spec.Rect),
      OneSheet logKBytecode header.logKRam.toNat other →
      Spec.allocate logT
        (Protocol.Layout.fixedColumns + other.indicators logKBytecode header.logKRam.toNat)
        header.prefix.segments (fun _ => false) = some (s, rs) →
      (⟨⟨other.bytecodeChunks, other.ramChunks, s, none, rs⟩,
        nativeKeyOf logKBytecode header.logKRam.toNat other, false, false⟩ : Spec.Candidate) ∈
        todayCandidates logT header.prefix logKBytecode header.logKRam.toNat := by
    intro other s rs one placed
    refine List.mem_filterMap.mpr ⟨_, mem_chunkCandidates.mpr ⟨other, one, rfl⟩, ?_⟩
    rw [placeCandidate_none]
    simp only [nativeKeyOf]
    rw [placed]
    rfl
  obtain ⟨c, head⟩ : ∃ c, ((todayCandidates logT header.prefix logKBytecode
      header.logKRam.toNat).mergeSort Spec.Candidate.before).head? = some c := by
    cases h : ((todayCandidates logT header.prefix logKBytecode
        header.logKRam.toNat).mergeSort Spec.Candidate.before).head? with
    | none =>
      have member := List.mem_mergeSort (le := Spec.Candidate.before).mpr
        (mem native sheets rects one placed)
      rw [List.head?_eq_none_iff.mp h] at member
      cases member
    | some c => exact ⟨c, rfl⟩
  have selected : Spec.Epoch1.selectedPlacement header logKBytecode = some c.placement := by
    unfold Spec.Epoch1.selectedPlacement
    rw [selectPlacement_of_zero zero, head]
    rfl
  rw [before_eq_keyLess] at head
  obtain ⟨cmem, cleast⟩ := _root_.BinaryJoltQed.Full.mergeSort_head_least candidateRank head
  obtain ⟨choice, choiceMem, choicePlaced⟩ := List.mem_filterMap.mp cmem
  obtain ⟨best, oneBest, rfl⟩ := mem_chunkCandidates.mp choiceMem
  rw [placeCandidate_none] at choicePlaced
  obtain ⟨⟨s', rs'⟩, alloc', rfl⟩ := Option.map_eq_some_iff.mp choicePlaced
  refine ⟨best, s', rs', oneBest, alloc', selected, fun other s rs one placed => ?_⟩
  have zeros : ∀ (a b : ℕ) (k l : List ℕ),
      _root_.BinaryJoltQed.Full.keyLess (a :: 0 :: 0 :: k) (b :: 0 :: 0 :: l) =
        _root_.BinaryJoltQed.Full.keyLess (a :: k) (b :: l) := by
    intro a b k l
    simp [_root_.BinaryJoltQed.Full.keyLess]
  rw [← zeros]
  exact cleast _ (mem other s rs one placed)

end BinaryJoltQed.Spec.Full.Epoch1
