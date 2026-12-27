import BinaryJoltQed.Spec.Full.Epoch1.PlacementAdmitted

/-!
# The projection of the full placement gives back today's placement

`basePlacement` projects a full placement to today's placement. It rebuilds the M layout from the
reservation and keeps the physical ranks, padded or not, as Rust's `AdviceLayout::padded` does.
This module proves that the projection of `fullPlacement core` is today's placement, including
when the M ranks are padded. The proof reads one fact: today's placement search, at the header of
some final PC, returns the shape's placement (`PlacementSelected`). An admitted instance gives
that fact. A statement about a shape without an instance can use today's placement, given the
search. The M capacities of a header do not depend on its final PC (`integerReserved_eq_sum`),
so any PC works.

## Main definitions

* `PlacementSelected`: today's search returns the shape's placement at some final PC.

## Main results

* `adviceLayout_inWord`: today's advice layout rebuilt from its own advice choice is unchanged.
* `reservation_ranks`: the full reservation has today's physical ranks.
* `projectedLayout_eq`: the projected M layout is the searched one.
* `placementSelected_of_instance`: an admitted instance gives the search fact.
* `basePlacement_fullPlacement_of_selected`: the search fact gives the projection.
* `basePlacement_fullPlacement`: the projection, for an admitted instance.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-- The advice choice of today's layout is stable: `m && (m && i && c) && c = m && i && c`. -/
private theorem and_idem (m i c : Bool) : (m && (m && i && c) && c) = (m && i && c) := by
  cases m <;> cases i <;> cases c <;> rfl

/-- **Today's advice layout rebuilt from its own advice choice is unchanged.** The layout
interleaves the two halves only if the advice choice allows it. Passing the result back as the
advice choice decides the same way.

Read `adviceLayout_inWord capacities interleave chunks chunks'`. The pointer chunk count may
change. -/
theorem adviceLayout_inWord (capacities : Fin mClassCount → ℕ) (interleave : Bool)
    (chunks chunks' : ℕ) :
    Spec.adviceLayout capacities (Spec.adviceLayout capacities interleave chunks).inWord chunks' =
      Spec.adviceLayout capacities interleave chunks' := by
  simp only [Spec.adviceLayout, and_idem]

/-- **The full reservation has today's physical ranks.** Today's ranks are the reserved records
or their power-of-two padding. The reservation pads exactly when today's ranks differ from the
reserved records.

Read `reservation_ranks total shape`. `reserved` is the reserved record count, and `total` says
it is the sum of the capacities.

`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded` -/
theorem reservation_ranks {capacities : Fin mClassCount → ℕ} {inWord : Bool} {ranks reserved : ℕ}
    (total : reserved = ∑ i, capacities i)
    (shape : ranks = reserved ∨ ranks = 2 ^ Nat.clog 2 reserved) :
    ({ capacities := capacities
       inWord := inWord
       padded := decide (ranks ≠ reserved) } : _root_.BinaryJoltQed.Full.IntegerReservation).ranks =
      ranks := by
  have sum : ({ capacities := capacities
                inWord := inWord
                padded := decide (ranks ≠ reserved) } :
      _root_.BinaryJoltQed.Full.IntegerReservation).total = reserved :=
    total ▸ (Fin.sum_univ_def capacities).symm
  unfold _root_.BinaryJoltQed.Full.IntegerReservation.ranks
  rw [sum, Full.clog2_eq_clog]
  by_cases same : ranks = reserved
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using same))]
    exact same.symm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using same))]
    rcases shape with h | h
    · exact absurd h same
    · exact h.symm

/-- A layout with its own ranks is unchanged. -/
private theorem with_ranks {layout : Spec.IntegerPlacement} {ranks : ℕ}
    (h : ranks = layout.ranks) : { layout with ranks := ranks } = layout := by
  subst h
  rfl

/-- **The projected M layout is the searched one.** The projection rebuilds today's advice
layout from the reservation's capacities and advice choice, with the pointer's chunk count and
the reservation's ranks.

Read `projectedLayout_eq total searched`. `searched` says the layout came from today's search.

`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
theorem projectedLayout_eq {logT reserved : ℕ} {capacities : Fin mClassCount → ℕ}
    {layout : Spec.IntegerPlacement} (total : reserved = ∑ i, capacities i)
    (searched : SearchedIntegerLayout logT capacities layout) :
    { Spec.adviceLayout capacities layout.inWord
        (Protocol.Layout.balancedWidths logT layout.pointerChunks).length with
      ranks := ({ capacities := capacities
                  inWord := layout.inWord
                  padded := decide (layout.ranks ≠ reserved) } :
        _root_.BinaryJoltQed.Full.IntegerReservation).ranks } = layout := by
  obtain ⟨interleave, chunks, _, shape⟩ := searched
  have ranks : layout.ranks = reserved ∨ layout.ranks = 2 ^ Nat.clog 2 reserved := by
    rcases shape with rfl | rfl
    · exact Or.inl total.symm
    · exact Or.inr (by rw [total]; rfl)
  have length : (Protocol.Layout.balancedWidths logT layout.pointerChunks).length =
      layout.pointerChunks := by
    simp [Protocol.Layout.balancedWidths]
  rw [reservation_ranks total ranks, length]
  rcases shape with rfl | rfl
  · rw [adviceLayout_inWord]
    exact with_ranks rfl
  · dsimp only
    rw [adviceLayout_inWord]
    rfl

/-- **Today's placement search returns the shape's placement.** At the header of some final PC,
the search over chunk choices and M layouts gives `core.placement`.

This is the first clause of the placement admission of an instance. A shape alone does not carry
it: a shape names a placement, and only admission checks that the search chose it.
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
def PlacementSelected (core : Spec.Epoch1.Shape) : Prop :=
  ∃ pc : UInt64,
    Spec.Epoch1.selectedPlacement (core.header pc) core.logKBytecode = some core.placement

/-- **An admitted instance gives the search fact**, at its own final PC. -/
theorem placementSelected_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    PlacementSelected core :=
  ⟨i.finalPc, i.placement.1⟩

/-- The M part of the search result. -/
private theorem integer_of_selected {core : Spec.Epoch1.Shape} {pc : UInt64}
    (selected : Spec.Epoch1.selectedPlacement (core.header pc) core.logKBytecode =
      some core.placement) :
    match core.placement.integer with
    | none => Full.Epoch1.integerReserved core.records = 0
    | some layout => Full.Epoch1.integerReserved core.records ≠ 0 ∧
        SearchedIntegerLayout core.logT (core.header pc).integerCapacity layout := by
  unfold Spec.Epoch1.selectedPlacement at selected
  have searched := (selectPlacement_searched selected).2
  rw [← integerReserved_eq_sum core pc] at searched
  exact searched

/-- The projected M layout of the full placement is the searched M layout. -/
private theorem integer_basePlacement_of_selected {core : Spec.Epoch1.Shape} {pc : UInt64}
    (selected : Spec.Epoch1.selectedPlacement (core.header pc) core.logKBytecode =
      some core.placement) :
    (basePlacement (fullPlacement core)).integer = core.placement.integer := by
  have chosen := integer_of_selected selected
  cases hI : core.placement.integer with
  | none => simp [basePlacement, fullPlacement, fullInteger, hI]
  | some integer =>
    rw [hI] at chosen
    obtain ⟨nonzero, searched⟩ := chosen
    have nz : ((List.finRange 13).map fun opcode =>
        core.records.capacityOf (.m opcode)).sum ≠ 0 := nonzero
    simp only [basePlacement, fullPlacement, fullInteger, hI, Option.bind_some,
      Full.Epoch1.integerReservation, nz, ↓reduceIte]
    exact congrArg some (projectedLayout_eq (integerReserved_eq_sum core pc) searched)

/-- **The projection of the full placement is today's placement, given the search.** The chunk
counts, sheets and rectangles are today's by construction. The M layout is today's, including
padded ranks.

Why `PlacementSelected`: the M layout of today's placement is the searched one. Without the
search, a shape may name an M layout that the projection does not rebuild.
`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
theorem basePlacement_fullPlacement_of_selected {core : Spec.Epoch1.Shape}
    (selected : PlacementSelected core) : basePlacement (fullPlacement core) = core.placement := by
  obtain ⟨pc, selected⟩ := selected
  have rects : ((fullPlacement core).rects ++ (fullPlacement core).integerRects).map baseRect =
      core.placement.rects := by
    have back : ∀ rect, baseRect (fullRect rect) = rect := fun _ => rfl
    simp only [fullPlacement, ← List.map_append, List.take_append_drop, List.map_map,
      Function.comp_def, back, List.map_id']
  have integer := integer_basePlacement_of_selected selected
  clear selected
  revert integer rects
  generalize hp : core.placement = p
  intro integer rects
  cases p
  simp only [basePlacement] at integer rects ⊢
  rw [integer, rects]
  simp [fullPlacement, hp]

/-- **The projection of the full placement is today's placement**, for every admitted instance.
The instance gives the search fact (`placementSelected_of_instance`).

Read `basePlacement_fullPlacement i`. A statement about `(shapeOf core (fullPlacement core)
plan).core` may therefore use today's placement.
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
theorem basePlacement_fullPlacement {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    basePlacement (fullPlacement core) = core.placement :=
  basePlacement_fullPlacement_of_selected (placementSelected_of_instance i)

end BinaryJoltQed.Spec.Full.Epoch1
