import BinaryJoltQed.Spec.Defs.Placement.Epoch1

/-!
# What today's placement search returns

Today's epoch-1 search tries address choices, places the crossing prefix and then the M records,
and may pad the M ranks to a power of two. This module records what any successful search returns.
The full placement check of today's placement reads its clauses off these facts.

## Main definitions

* `ChunksFrom`: the chunk counts of a placement are those of one address choice.
* `SearchedIntegerLayout`: the M layout is today's advice layout at a frontier pointer, with the
  reserved ranks or the ranks padded to a power of two.

## Main results

* `placeCandidate_placement`: one placement attempt keeps its address choice and M layout.
* `selectInteger_searched`: the joint search keeps an address choice and a frontier pointer.
* `selectPlacement_searched`: what the whole search returns.
* `balancedPointer_of_mem_pointerFrontier`: a frontier pointer is a balanced record pointer.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### What the search keeps -/

/-- The chunk counts of a placement are those of one address choice of `addresses`.

Read `ChunksFrom addresses placement`. `choice.2.1` counts program-table chunks and `choice.2.2`
RAM chunks. -/
def ChunksFrom (addresses : List Spec.AddressChoice) (placement : Spec.Placement) : Prop :=
  ∃ choice ∈ addresses,
    placement.bytecodeChunks = choice.2.1 ∧ placement.ramChunks = choice.2.2

/-- The M layout of today's search for the capacities `capacities`. It is today's advice layout
at some advice choice and some pointer of the frontier. Its ranks are the reserved records, or
that count rounded up to a power of two.

Read `SearchedIntegerLayout logT capacities layout`. The padded form changes only the ranks, as
Rust's `AdviceLayout::padded` does.

`crates/binary-jolt-arith/src/integer/advice.rs::AdviceLayout::padded`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
def SearchedIntegerLayout (logT : ℕ) (capacities : Fin mClassCount → ℕ)
    (layout : Spec.IntegerPlacement) : Prop :=
  ∃ interleave, ∃ chunks ∈ Spec.pointerFrontier logT,
    layout = Spec.adviceLayout capacities interleave chunks ∨
      layout = { Spec.adviceLayout capacities interleave chunks with
        ranks := 2 ^ Nat.clog 2 (Spec.adviceLayout capacities interleave chunks).ranks }

/-- The first candidate of a sorted list belongs to the list. -/
private theorem mem_of_head? {l : List Spec.Candidate} {c : Spec.Candidate}
    (h : (l.mergeSort Spec.Candidate.before).head? = some c) : c ∈ l :=
  List.mem_mergeSort.mp (List.mem_of_mem_head? h)

/-- **One placement attempt keeps its address choice and its M layout.**

Read `placeCandidate_placement placed`. The candidate has the chunk counts of `choice` and the M
layout `integer` it was given.

`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with` -/
theorem placeCandidate_placement {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {choice : Spec.AddressChoice} {integer : Option Spec.IntegerPlacement}
    {candidate : Spec.Candidate}
    (placed : Spec.Epoch1.placeCandidate logT pre choice integer = some candidate) :
    candidate.placement.bytecodeChunks = choice.2.1 ∧
      candidate.placement.ramChunks = choice.2.2 ∧ candidate.placement.integer = integer := by
  rcases choice with ⟨key, b, r⟩
  simp only [Spec.Epoch1.placeCandidate, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure] at placed
  obtain ⟨_, _, placed⟩ := placed
  cases placed
  exact ⟨rfl, rfl, rfl⟩

/-- Upgrades stay on the chosen suffix of the frontier. -/
private theorem upgradePointer_mem (logT logRecords : ℕ) (sheets : ℕ → ℕ) (start : ℕ)
    (xs : List ℕ) : Spec.upgradePointer logT logRecords sheets start xs ∈ start :: xs := by
  induction xs generalizing start with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [Spec.upgradePointer]
    split
    · exact List.mem_cons_of_mem _ (ih x)
    · exact List.mem_cons_self

/-- The baseline pointers are a suffix of the frontier. -/
private theorem baselinePointers_subset {logT used : ℕ} {area : ℕ → ℕ} {xs : List ℕ}
    (h : Spec.baselinePointers logT used area = some xs) :
    ∀ x ∈ xs, x ∈ Spec.pointerFrontier logT := by
  simp only [Spec.baselinePointers, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  intro x hx
  exact List.dropWhile_subset _ hx

/-- A candidate keeps an address choice of `addresses` and today's advice layout of the
capacities at some advice choice and some frontier pointer. -/
private def Searched (logT : ℕ) (capacities : Fin mClassCount → ℕ)
    (addresses : List Spec.AddressChoice) (candidate : Spec.Candidate) : Prop :=
  ChunksFrom addresses candidate.placement ∧ ∃ interleave, ∃ chunks ∈ Spec.pointerFrontier logT,
    candidate.placement.integer = some (Spec.adviceLayout capacities interleave chunks)

/-- **The joint search keeps an address choice and a frontier pointer.**

Read `selectInteger_searched selected`. The candidate has the chunk counts of an address choice
of `addresses`. Its M layout is today's advice layout at the advice choice `interleave` and a
pointer of the frontier.

`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with`,
`crates/binary-jolt-arith/src/family/unified_layout.rs::Baseline::upgrade` -/
theorem selectInteger_searched {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {addresses : List Spec.AddressChoice} {interleave : Bool}
    {candidate : Spec.Candidate}
    (selected : Spec.Epoch1.selectInteger logT pre capacities addresses interleave =
      some candidate) :
    ChunksFrom addresses candidate.placement ∧ ∃ chunks ∈ Spec.pointerFrontier logT,
      candidate.placement.integer = some (Spec.adviceLayout capacities interleave chunks) := by
  simp only [Spec.Epoch1.selectInteger, Option.bind_eq_bind, Option.bind_eq_some_iff] at selected
  obtain ⟨_, _, xs, base, selected⟩ := selected
  cases xs with
  | nil => contradiction
  | cons start upgrades =>
    dsimp only at selected
    obtain ⟨choice, mem, place⟩ := List.mem_filterMap.mp (mem_of_head? selected)
    simp only [Option.bind_eq_some_iff] at place
    obtain ⟨_, _, place⟩ := place
    obtain ⟨bytecode, ram, integer⟩ := placeCandidate_placement place
    exact ⟨⟨choice, mem, bytecode, ram⟩, _,
      baselinePointers_subset base _ (upgradePointer_mem ..), integer⟩

/-- `selectInteger_searched` as a `Searched` candidate. -/
private theorem searched_of_selectInteger {logT : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {addresses : List Spec.AddressChoice} {interleave : Bool}
    {candidate : Spec.Candidate}
    (selected : Spec.Epoch1.selectInteger logT pre capacities addresses interleave =
      some candidate) :
    Searched logT capacities addresses candidate :=
  have ⟨chunks, rest⟩ := selectInteger_searched selected
  ⟨chunks, interleave, rest⟩

/-- **What today's search returns.** The placement has the chunk counts of an address choice.
Without M parts the capacities sum to zero. With M parts they do not, and the M layout is
today's advice layout at a frontier pointer, with the reserved or the padded ranks.

Read `selectPlacement_searched h`.

`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::with_native_entries`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::place` -/
theorem selectPlacement_searched {logT logKRam logKBytecode : ℕ} {pre : Spec.Epoch1.Prefix}
    {capacities : Fin mClassCount → ℕ} {placement : Spec.Placement}
    (h : Spec.Epoch1.selectPlacement logT pre capacities logKBytecode logKRam = some placement) :
    ChunksFrom (chunkCandidates logKBytecode logKRam) placement ∧
      match placement.integer with
      | none => (∑ i, capacities i) = 0
      | some layout => (∑ i, capacities i) ≠ 0 ∧ SearchedIntegerLayout logT capacities layout := by
  simp only [Spec.Epoch1.selectPlacement, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure] at h
  obtain ⟨retained, head, h⟩ := h
  split at h
  · rename_i empty
    obtain ⟨choice, mem, place⟩ := List.mem_filterMap.mp (mem_of_head? head)
    obtain ⟨bytecode, ram, integer⟩ := placeCandidate_placement place
    rw [← Option.some.inj h, integer]
    exact ⟨⟨choice, mem, bytecode, ram⟩, empty⟩
  · rename_i nonzero
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨interleaved, hi, h⟩ := Option.bind_eq_some_iff.mp h
    have valid := searched_of_selectInteger hi
    split at h
    case' isTrue =>
      obtain ⟨separate, hs, h⟩ := Option.bind_eq_some_iff.mp h
      have selected : Searched logT capacities (chunkCandidates logKBytecode logKRam)
          (if separate.placement.logSheets ≤ interleaved.placement.logSheets
            then separate else interleaved) := by
        split
        · exact searched_of_selectInteger hs
        · exact valid
      clear valid
      rename' selected => valid
      generalize (if separate.placement.logSheets ≤ interleaved.placement.logSheets
          then separate else interleaved) = chosen at valid h
    all_goals
      obtain ⟨⟨choice, mem, bytecode, ram⟩, interleave, chunks, frontier, hl⟩ := valid
      rw [Option.bind_some, hl] at h
      dsimp only at h
      split at h
      · rename_i trial ht
        obtain ⟨tb, tr, ti⟩ := placeCandidate_placement ht
        split at h
        · rw [← Option.some.inj h, ti]
          exact ⟨⟨choice, mem, tb.trans bytecode, tr.trans ram⟩, nonzero,
            interleave, chunks, frontier, Or.inr rfl⟩
        · rw [← Option.some.inj h, hl]
          exact ⟨⟨choice, mem, bytecode, ram⟩, nonzero, interleave, chunks, frontier, Or.inl rfl⟩
      · rw [← Option.some.inj h, hl]
        exact ⟨⟨choice, mem, bytecode, ram⟩, nonzero, interleave, chunks, frontier, Or.inl rfl⟩

/-! ### The frontier pointers -/

/-- A frontier pointer has between one and `min 12 logT` digits, each of at most 12 bits. -/
private theorem frontier_bounds {logT chunks : ℕ} (allowed : chunks ∈ Spec.pointerFrontier logT) :
    1 ≤ chunks ∧ chunks ≤ min 12 logT ∧
      ∀ width ∈ Protocol.Layout.balancedWidths logT chunks, width ≤ 12 := by
  obtain ⟨member, bound⟩ := List.mem_filter.mp
    (List.mem_filter.mp (List.mem_reverse.mp allowed)).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bound
  have limits : 1 ≤ chunks ∧ chunks ≤ min 12 logT := by
    obtain ⟨i, limit, rfl⟩ := List.mem_range'.mp member
    omega
  refine ⟨limits.1, limits.2, ?_⟩
  intro width member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  have high : logT / chunks < 13 := (Nat.div_lt_iff_lt_mul limits.1).mpr (by omega)
  split
  · rename_i digit
    have smaller : logT / chunks < 12 := by
      apply (Nat.div_lt_iff_lt_mul limits.1).mpr
      have ne : logT ≠ 12 * chunks := by
        intro he
        rw [he, Nat.mul_mod_left] at digit
        omega
      omega
    omega
  · omega

/-- **A frontier pointer is a balanced record pointer.** Rust's `Pointer::balanced` accepts
its digit count over a trace exponent of at most `logTMax`.

Read `balancedPointer_of_mem_pointerFrontier trace mem`. `trace` is the registration's bound on
the trace exponent.

`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::balanced` -/
theorem balancedPointer_of_mem_pointerFrontier {logT chunks : ℕ}
    (trace : logT ≤ _root_.BinaryJoltQed.Full.logTMax)
    (mem : chunks ∈ Spec.pointerFrontier logT) :
    _root_.BinaryJoltQed.Full.balancedPointer logT chunks =
      some (Protocol.Layout.balancedWidths logT chunks) := by
  obtain ⟨low, high, widths⟩ := frontier_bounds mem
  have ok : (decide (logT ≤ _root_.BinaryJoltQed.Full.logTMax) && decide (0 < chunks) &&
      decide (chunks ≤ logT) && (Protocol.Layout.balancedWidths logT chunks).all
        (· ≤ _root_.BinaryJoltQed.Full.maxPointerChunkBits)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨trace, low⟩, le_trans high (min_le_right _ _)⟩,
      fun width mem => widths width mem⟩
  unfold _root_.BinaryJoltQed.Full.balancedPointer
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ok)]

end BinaryJoltQed.Spec.Full.Epoch1
