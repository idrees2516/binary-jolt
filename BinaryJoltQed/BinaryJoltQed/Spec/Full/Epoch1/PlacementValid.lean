import BinaryJoltQed.Spec.Full.Epoch1.BaseGeometry

/-!
# Today's placement checks as full placement checks

Today's instance checks its placement with `Spec.Epoch1.PlacementAdmitted`. The full shape checks
its placement with `Full.Epoch1.PlacementAdmitted`. This module proves that the first check gives
clauses of the second for `fullPlacement core`.

Two agreements carry the proof. Today's Inside and Disjoint checks give Rust's `valid_set`. Today's
address choices are layouts of the full retained search.

## Main results

* `validSet_map_fullRect`: rectangles inside the table and pairwise disjoint form a valid set.
* `searched_of_mem_chunkCandidates`: an address choice is a searched layout of one sheet.
* `searchedLayout_mem`: the searched layout of today's instance is an address choice.
* `searched_of_instance`, `validSet_of_instance`, `avoidsNative_of_instance`: the matching clauses
  of the full placement check.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### Rectangles -/

/-- A rectangle inside the table fits the table in Rust's sense, when the rows fit 64 bits. -/
private theorem fitsIn_fullRect {logRows : ℕ} {rect : Spec.Rect} (rows : logRows < 64)
    (inside : rect.Inside logRows) : Full.Rect.fitsIn logRows (fullRect rect) = true := by
  obtain ⟨_, column, row, right, top⟩ := inside
  simp only [Full.Rect.fitsIn, fullRect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨rows, column⟩, row⟩, decide_eq_true right⟩, decide_eq_true top⟩

/-- Pairwise disjoint rectangles stay pairwise disjoint as full rectangles. -/
private theorem pairwiseDisjoint_map_fullRect {rects : List Spec.Rect}
    (disjoint : rects.Pairwise Spec.Rect.Disjoint) :
    Full.Rect.pairwiseDisjoint (rects.map fullRect) = true := by
  induction disjoint with
  | nil => rfl
  | cons apart _ ih =>
    simp only [List.map_cons, Full.Rect.pairwiseDisjoint, Bool.and_eq_true, ih, and_true,
      List.all_eq_true, List.mem_map]
    rintro _ ⟨other, mem, rfl⟩
    simp only [Full.Rect.disjoint, fullRect, Bool.or_eq_true, or_assoc]
    rcases apart other mem with h | h | h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (Or.inl (decide_eq_true h))
    · exact Or.inr (Or.inr (Or.inl (decide_eq_true h)))
    · exact Or.inr (Or.inr (Or.inr (decide_eq_true h)))

/-- **Rectangles inside the table and pairwise disjoint form a valid set.** Today's placement
check states Inside for each rectangle and Disjoint for each pair. Rust's `valid_set` checks the
row exponent, each rectangle against the table and each pair.

Read `validSet_map_fullRect rows inside disjoint`. `rows` bounds the row exponent by
`maxLogRows`, as today's check does. `inside` and `disjoint` are today's two rectangle checks.

`crates/binary-jolt-arith/src/family/segments.rs::Rect::valid_set` -/
theorem validSet_map_fullRect {logRows : ℕ} {rects : List Spec.Rect}
    (rows : logRows ≤ Full.maxLogRows) (inside : ∀ rect ∈ rects, rect.Inside logRows)
    (disjoint : rects.Pairwise Spec.Rect.Disjoint) :
    Full.Rect.validSet logRows (rects.map fullRect) = true := by
  have small : logRows < 64 := by simp only [Full.maxLogRows] at rows; omega
  simp only [Full.Rect.validSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map]
  refine ⟨⟨rows, ?_⟩, pairwiseDisjoint_map_fullRect disjoint⟩
  rintro _ ⟨rect, mem, rfl⟩
  exact fitsIn_fullRect small (inside rect mem)

/-! ### The searched layouts -/

/-- Chunks placed from column `s` without crossing a sheet end at `s` plus their indicators. -/
private theorem startAt_length {s : ℕ} {ks : List ℕ}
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

/-- Rust's chunk test `⌈bits / count⌉ ≤ 5` says `bits ≤ 5 · count`. -/
private theorem chunksFit_iff {bits count : ℕ} (positive : 0 < count) :
    chunksFit bits count = true ↔ bits ≤ 5 * count := by
  simp only [chunksFit, decide_eq_true_eq]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul positive]
  omega

/-- A chunk count of Rust's address choices is searched and admitted. -/
private theorem searched_and_admitted {bits count : ℕ} (low : 1 ≤ count)
    (high : count < 1 + min 12 bits) (fit : bits ≤ 5 * count) :
    Full.searchedCount bits count = true ∧ Full.chunkCountAdmitted bits count = true := by
  simp only [Full.searchedCount, Full.chunkCountAdmitted, Full.maxChunks,
    Full.maxExecutionChunkBits, Bool.and_eq_true]
  exact ⟨⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩,
    ⟨⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩,
      decide_eq_true (by omega)⟩⟩

/-- **An address choice is a searched layout of one sheet.** Today's search tries the address
choices of `chunkCandidates`. Each has admitted chunk counts in the searched range, and its
digits fit one sheet after the fixed columns.

Read `searched_of_mem_chunkCandidates mem`. The layout has the chunk counts of the choice
`choice.2.1` (program table) and `choice.2.2` (RAM). The conclusion lists the five conditions of
the `searched` clause of the full placement check.

`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem searched_of_mem_chunkCandidates {logKBytecode logKRam : ℕ}
    {choice : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ} (mem : choice ∈ chunkCandidates logKBytecode logKRam) :
    ({ bytecodeChunks := choice.2.1
       ramChunks := choice.2.2 } : _root_.BinaryJoltQed.Full.NativeLayout).logSheets
        logKBytecode logKRam = 0 ∧
      Full.searchedCount logKBytecode choice.2.1 = true ∧
      Full.searchedCount logKRam choice.2.2 = true ∧
      Full.chunkCountAdmitted logKBytecode choice.2.1 = true ∧
      Full.chunkCountAdmitted logKRam choice.2.2 = true := by
  obtain ⟨dB, hB, hr⟩ := List.mem_flatMap.mp mem
  obtain ⟨dR, hR, eq⟩ := List.mem_filterMap.mp hr
  dsimp only at eq
  split at eq
  · contradiction
  rename_i room
  cases eq
  simp only [List.mem_filter, List.mem_range'_1] at hB hR
  have fitB := (chunksFit_iff (by omega)).mp hB.2
  have fitR := (chunksFit_iff (by omega)).mp hR.2
  have used : Protocol.Layout.usedColumns
      ⟨Protocol.Layout.balancedWidths logKRam dR, Protocol.Layout.balancedWidths logKBytecode dB⟩ ≤
        Protocol.Layout.width := by
    unfold Protocol.Layout.usedColumns
    rw [startAt_length] <;>
      simp only [Protocol.Layout.placementWidths, List.map_append, List.sum_append] <;>
      simp only [widthColumns] at room <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Full.NativeLayout.logSheets, Full.NativeLayout.usedColumns,
      Full.NativeLayout.widths, Full.clog2_eq_clog]
    exact Nat.clog_of_right_le_one (by simp only [Protocol.Layout.width] at used ⊢; omega) 2
  · exact (searched_and_admitted (by omega) (by omega) fitB).1
  · exact (searched_and_admitted (by omega) (by omega) fitR).1
  · exact (searched_and_admitted (by omega) (by omega) fitB).2
  · exact (searched_and_admitted (by omega) (by omega) fitR).2

/-- A placement attempt keeps the chunk counts of its address choice. -/
private theorem placeCandidate_chunks {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {choice : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ} {integer : Option Spec.IntegerPlacement}
    {candidate : Spec.Candidate}
    (placed : Spec.Epoch1.placeCandidate logT pre choice integer = some candidate) :
    candidate.placement.bytecodeChunks = choice.2.1 ∧
      candidate.placement.ramChunks = choice.2.2 := by
  rcases choice with ⟨key, b, r⟩
  simp only [Spec.Epoch1.placeCandidate, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure] at placed
  obtain ⟨_, _, placed⟩ := placed
  cases placed
  exact ⟨rfl, rfl⟩

/-- **The searched layout of today's instance is an address choice.** Today's search succeeds,
so it retains a best candidate. That candidate keeps the chunk counts of its address choice.

Read `searchedLayout_mem i`. The prefix of the search does not depend on the final PC.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose` -/
theorem searchedLayout_mem {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    ∃ choice ∈ chunkCandidates core.logKBytecode core.logKRam.toNat,
      searchedLayout core =
        { bytecodeChunks := choice.2.1
          ramChunks := choice.2.2 } := by
  have pre : (core.header 0).prefix = (core.header i.finalPc).prefix := rfl
  have ram : (core.header i.finalPc).logKRam = core.logKRam := rfl
  have sel := i.placement.1
  unfold Spec.Epoch1.selectedPlacement Spec.Epoch1.selectPlacement at sel
  rw [ram] at sel
  unfold searchedLayout
  rw [pre]
  dsimp only
  split
  · rename_i best h
    obtain ⟨choice, mem, placed⟩ :=
      List.mem_filterMap.mp (List.mem_mergeSort.mp (List.mem_of_mem_head? h))
    obtain ⟨bytecode, ramChunks⟩ := placeCandidate_chunks placed
    exact ⟨choice, mem, by rw [bytecode, ramChunks]⟩
  · rename_i h
    simp [h] at sel

/-! ### The clauses of the full placement check -/

/-- **Today's instance passes the searched-layout clause.** Read `searched_of_instance i`. -/
theorem searched_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    Full.Epoch1.retained core.records = true →
      (fullPlacement core).searched.logSheets core.logKBytecode core.logKRam.toNat = 0 ∧
      Full.searchedCount core.logKBytecode (fullPlacement core).searched.bytecodeChunks = true ∧
      Full.searchedCount core.logKRam.toNat (fullPlacement core).searched.ramChunks = true ∧
      Full.chunkCountAdmitted core.logKBytecode
        (fullPlacement core).searched.bytecodeChunks = true ∧
      Full.chunkCountAdmitted core.logKRam.toNat (fullPlacement core).searched.ramChunks = true := by
  intro _
  obtain ⟨choice, mem, h⟩ := searchedLayout_mem i
  have searched : (fullPlacement core).searched = searchedLayout core := rfl
  rw [searched, h]
  exact searched_of_mem_chunkCandidates mem

/-- The rectangles of the full placement are today's, in today's order. -/
theorem allRects_fullPlacement (core : Spec.Epoch1.Shape) :
    (fullPlacement core).allRects = core.placement.rects.map fullRect := by
  simp only [Full.Placement.allRects, fullPlacement, List.append_nil, ← List.map_append,
    List.take_append_drop]

/-- **Today's instance passes the valid-set clause.** Read `validSet_of_instance i`. Today's
check bounds the rows and states Inside and Disjoint, which `validSet_map_fullRect` turns into
Rust's `valid_set`. -/
theorem validSet_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    Full.Rect.validSet ((fullPlacement core).logRows core.logT)
      (fullPlacement core).allRects = true := by
  obtain ⟨_, _, rows, _, inside, disjoint⟩ := i.placement
  rw [allRects_fullPlacement]
  exact validSet_map_fullRect (by simpa [Full.Placement.logRows, fullPlacement,
    Full.maxLogRows, Spec.maxLogRows] using rows) (fun rect mem => (inside rect mem).1) disjoint

/-- **Today's instance passes the native-columns clause.** Read `avoidsNative_of_instance i`.
Today's check puts each rectangle right of the native columns or below the trace rows. -/
theorem avoidsNative_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    (fullPlacement core).native.logSheets core.logKBytecode core.logKRam.toNat = 0 →
      (fullPlacement core).allRects.all (Full.Rect.avoidsNative core.logT
        ((fullPlacement core).native.usedColumns core.logKBytecode core.logKRam.toNat)) = true := by
  intro _
  obtain ⟨_, _, _, _, inside, _⟩ := i.placement
  rw [allRects_fullPlacement, List.all_eq_true]
  intro rect mem
  obtain ⟨base, baseMem, rfl⟩ := List.mem_map.mp mem
  simp only [Full.Rect.avoidsNative, fullRect, Bool.or_eq_true]
  rcases (inside base baseMem).2 with column | row
  · exact Or.inr (decide_eq_true column)
  · exact Or.inl (decide_eq_true row)

end BinaryJoltQed.Spec.Full.Epoch1
