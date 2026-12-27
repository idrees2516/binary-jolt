import BinaryJoltQed.Spec.Full.Epoch1.MirrorChoice
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# Rust's widen-mask search

Rust lays the logical bits of the present M and Xbigint records into one bit cube. A class whose
width is not a power of two splits into one piece per set bit of its width. Widening the class
rounds its width up to a power of two, so it takes fewer pieces but more bits.
`SlotSpans::new` picks the classes to widen by a knapsack search. It may spend only the spare
bits below the next power of two of the logical bits.

This module computes that search over epoch-1 entries, as a terminating function. It then shows
that the chosen mask adds at most the spare bits.

## Main definitions

* `logicalBitsOf`: the logical bits of the integer records.
* `optimalWidenMask`: Rust's widen-mask search.
* `widenBits`: the bits that a widen mask adds.

## Main results

* `widenBits_optimalWidenMask_le`: the chosen mask adds at most the spare bits.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-! ### Rust's computation -/

/-- **The logical bits of one record of a class.** An M or Xbigint class has its catalogue
width. Other record types have none.

Rust's `class_bits` reads the width from the arithmetic class, the sum of its view widths. A word
view has the word width `w` and a flag view has one bit. The Lean catalogue `Full.mDescriptor`
gives each M class the same width, in `MOpcode::ALL` order.

* MUL, MULH, MULHSU and MULHU have four words: 256 bits, and MULW 128.
* DIVU and REMU add the zero-divisor flag: 257 bits, and DIVUW and REMUW 129.
* DIV adds the zero-divisor and overflow flags: 258 bits, and DIVW 130.
* REM has five words: 320 bits, and REMW 160.

The Xbigint widths are 1281 bits for a modular product and 1024 for an inverse.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::class_bits`,
`crates/binary-jolt-arith/src/integer/class.rs::IntegerClass::logical_bits`,
`crates/binary-jolt-arith/src/integer/view.rs::ViewKind::width`,
`crates/binary-jolt-arith/src/integer/rv64m.rs::Shape::class` (the four words),
`crates/binary-jolt-arith/src/integer/rv64m.rs::Shape::class` (the DIVU flag),
`crates/binary-jolt-arith/src/integer/rv64m.rs::Shape::class` (the DIV flags),
`crates/binary-jolt-arith/src/integer/rv64m.rs::Shape::class` (the REM views),
`crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::ALL`,
`crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::width`,
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
def classLogicalBits : Full.Epoch1.RecordType → Option ℕ
  | .m opcode => some (Full.mDescriptor opcode).logicalBits
  | .bigint flavour => some (Full.bigintDescriptor flavour).logicalBits
  | _ => none

/-- **The logical bits of the integer records of a header.** Each M or Xbigint entry adds its
class width times its capacity.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def logicalBitsOf (entries : Full.Epoch1.RecordEntries) : ℕ :=
  (entries.map fun entry => ((classLogicalBits entry.type).map (· * entry.capacity)).getD 0).sum

/-- **The bits that widening a class adds.** A width of `bits` grows to the next power of two,
for each of `capacity` records.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenCost (bits capacity : ℕ) : ℕ :=
  (2 ^ Full.clog2 bits - bits) * capacity

/-- **The number of set bits of `n`.** It is the number of dyadic spans of `n`.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask`, `:86`
(`u32::count_ones`) -/
def onesCount (n : ℕ) : ℕ :=
  (Full.capacitySpans n).length

/-- **The widening candidate of one entry.** It is `(bit, cost, saved)`: the mask bit of the
record type, the widening cost, and the pieces saved. An entry is no candidate when it has no
class width, when its width is a power of two, or when its cost exceeds the spare bits.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenCandidateOf (spare : ℕ) (entry : Full.Epoch1.RecordEntry) : Option (ℕ × ℕ × ℕ) :=
  match classLogicalBits entry.type with
  | none => none
  | some bits =>
    if Full.isPow2 bits then none
    else if spare < widenCost bits entry.capacity then none
    else some (2 ^ entry.type.id, widenCost bits entry.capacity,
      (onesCount bits - 1) * onesCount entry.capacity)

/-- **The widening candidates of a header, in entry order.**

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenCandidates (spare : ℕ) (entries : Full.Epoch1.RecordEntries) : List (ℕ × ℕ × ℕ) :=
  entries.filterMap (widenCandidateOf spare)

/-- **The search table.** Entry `s` is the least `(cost, mask)` that saves exactly `s` pieces, or
`none` when no candidate set does so far.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
abbrev WidenTable := ℕ → Option (ℕ × ℕ)

/-- **Rust's tuple order on `(cost, mask)`.** Compare costs first, then masks.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def lexLess (left right : ℕ × ℕ) : Bool :=
  decide (left.1 < right.1) || (decide (left.1 = right.1) && decide (left.2 < right.2))

/-- **Keep the lesser of a table entry and a new pair.** An empty entry takes the pair.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def keepLess (best : Option (ℕ × ℕ)) (candidate : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match best with
  | none => some candidate
  | some old => if lexLess candidate old then some candidate else some old

/-- **The update of one table entry by one candidate.** `previous` is the entry `saved` places
below. When it exists and its cost plus `cost` fits the spare bits, the new pair adds the
candidate. The entry keeps the lesser of itself and that pair.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenSlot (spare cost bit : ℕ) (current previous : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match previous with
  | none => current
  | some prev =>
    if prev.1 + cost ≤ spare then keepLess current (prev.1 + cost, prev.2 ||| bit) else current

/-- **One pass of the search over one candidate.** The state is the table and its reach, the
saved pieces of all candidates so far. Rust updates the entries from `saved` to the new reach in
decreasing order, in place. Each entry reads one below it that the pass has not yet written, so
this pure update is the same.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenStep (spare : ℕ) (state : WidenTable × ℕ) (candidate : ℕ × ℕ × ℕ) : WidenTable × ℕ :=
  (fun s =>
      if candidate.2.2 ≤ s ∧ s ≤ state.2 + candidate.2.2 then
        widenSlot spare candidate.2.1 candidate.1 (state.1 s) (state.1 (s - candidate.2.2))
      else state.1 s,
    state.2 + candidate.2.2)

/-- **The table before any candidate.** Only the empty set is reached, at cost and mask zero.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def initialWidenTable : WidenTable :=
  fun s => if s = 0 then some (0, 0) else none

/-- **The table after every candidate.**

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenTable (spare : ℕ) (candidates : List (ℕ × ℕ × ℕ)) : WidenTable :=
  (candidates.foldl (widenStep spare) (initialWidenTable, 0)).1

/-- **The mask of the most saved pieces.** Rust scans the table from `maxSaved` down and takes
the first mask, or zero.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def bestWidenMask (table : WidenTable) (maxSaved : ℕ) : ℕ :=
  (((List.range (maxSaved + 1)).reverse.findSome? table).map Prod.snd).getD 0

/-- **The spare bits below the next power of two of the logical bits.**

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def widenSpare (entries : Full.Epoch1.RecordEntries) : ℕ :=
  2 ^ Full.clog2 (logicalBitsOf entries) - logicalBitsOf entries

/-- **Rust's widen-mask search.** Among the sets of candidates whose total cost fits the spare
bits, it takes the most saved pieces, then the least cost, then the least mask.

Read `optimalWidenMask entries`. A mask bit `2 ^ id` widens the class of record type ID `id`.
The mask is zero without logical bits, without spare bits, or without candidates.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::optimal_widen_mask` -/
def optimalWidenMask (entries : Full.Epoch1.RecordEntries) : ℕ :=
  if logicalBitsOf entries = 0 ∨ widenSpare entries = 0 then 0
  else if widenCandidates (widenSpare entries) entries = [] then 0
  else bestWidenMask (widenTable (widenSpare entries) (widenCandidates (widenSpare entries) entries))
    ((widenCandidates (widenSpare entries) entries).map (·.2.2)).sum

/-! ### The widening cost of a mask -/

/-- **The bits that a mask adds to one entry.** It is the widening cost when the mask widens a
class whose width is not a power of two, and zero otherwise. -/
def entryWidenBits (mask : ℕ) (entry : Full.Epoch1.RecordEntry) : ℕ :=
  match classLogicalBits entry.type with
  | none => 0
  | some bits =>
    if (!Full.isPow2 bits && mask.testBit entry.type.id) = true then
      widenCost bits entry.capacity
    else 0

/-- **The bits that a mask adds to a header.** -/
def widenBits (entries : Full.Epoch1.RecordEntries) (mask : ℕ) : ℕ :=
  (entries.map (entryWidenBits mask)).sum

/-- **The bits that a mask adds to a header, one entry at a time.** -/
theorem widenBits_cons (entry : Full.Epoch1.RecordEntry)
    (rest : Full.Epoch1.RecordEntries) (mask : ℕ) :
    widenBits (entry :: rest) mask = entryWidenBits mask entry + widenBits rest mask := by
  simp only [widenBits, List.map_cons, List.sum_cons]

private theorem entryWidenBits_eq_zero {mask : ℕ} {entry : Full.Epoch1.RecordEntry}
    (h : mask.testBit entry.type.id = false) : entryWidenBits mask entry = 0 := by
  unfold entryWidenBits
  cases classLogicalBits entry.type <;> simp [h]

private theorem widenBits_eq_zero {mask : ℕ} :
    ∀ {entries : Full.Epoch1.RecordEntries},
      (∀ entry ∈ entries, mask.testBit entry.type.id = false) → widenBits entries mask = 0
  | [], _ => rfl
  | entry :: rest, h => by
    rw [widenBits_cons, entryWidenBits_eq_zero (h entry (by simp)),
      widenBits_eq_zero (fun other mem => h other (by simp [mem]))]

/-- **The zero mask adds no bits.** -/
theorem widenBits_zero (entries : Full.Epoch1.RecordEntries) : widenBits entries 0 = 0 :=
  widenBits_eq_zero fun _ _ => Nat.zero_testBit _

private theorem entryWidenBits_or_le (mask bit : ℕ) (entry : Full.Epoch1.RecordEntry) :
    entryWidenBits (mask ||| bit) entry ≤ entryWidenBits mask entry + entryWidenBits bit entry := by
  unfold entryWidenBits
  cases classLogicalBits entry.type with
  | none => simp
  | some bits =>
    simp only [Nat.testBit_or]
    cases Full.isPow2 bits <;> cases mask.testBit entry.type.id <;>
      cases bit.testBit entry.type.id <;> simp

/-- **Widening the union of two masks costs at most the sum of the two widening costs.** The
union can cost more than either mask alone, for example when the masks are disjoint. -/
theorem widenBits_or_le (entries : Full.Epoch1.RecordEntries) (mask bit : ℕ) :
    widenBits entries (mask ||| bit) ≤ widenBits entries mask + widenBits entries bit := by
  induction entries with
  | nil => simp [widenBits]
  | cons entry rest ih =>
    rw [widenBits_cons, widenBits_cons, widenBits_cons]
    have := entryWidenBits_or_le mask bit entry
    omega

private theorem entryWidenBits_le {mask bits : ℕ} {entry : Full.Epoch1.RecordEntry}
    (h : classLogicalBits entry.type = some bits) :
    entryWidenBits mask entry ≤ widenCost bits entry.capacity := by
  simp only [entryWidenBits, h]
  split <;> omega

/-- **The mask bit of one entry adds at most that entry's cost.** The record type IDs of the
header are distinct, so the bit widens no other entry.

Read `widenBits_two_pow_le nodup mem`. `nodup` says the IDs are distinct. `mem` says `entry` is
in the header. -/
theorem widenBits_two_pow_le :
    ∀ {entries : Full.Epoch1.RecordEntries} {entry : Full.Epoch1.RecordEntry},
      (entries.map (·.type.id)).Nodup → entry ∈ entries →
      widenBits entries (2 ^ entry.type.id) ≤ entryWidenBits (2 ^ entry.type.id) entry
  | [], _, _, mem => by simp at mem
  | head :: rest, entry, nodup, mem => by
    rw [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨fresh, nodupRest⟩ := nodup
    rw [widenBits_cons]
    rcases List.mem_cons.mp mem with same | inRest
    · rw [same]
      have zero : widenBits rest (2 ^ head.type.id) = 0 := by
        apply widenBits_eq_zero
        intro other inOther
        have ne : head.type.id ≠ other.type.id := fun eq =>
          fresh (List.mem_map.mpr ⟨other, inOther, eq.symm⟩)
        simp [ne]
      omega
    · have ne : entry.type.id ≠ head.type.id := fun eq =>
        fresh (List.mem_map.mpr ⟨entry, inRest, eq⟩)
      rw [entryWidenBits_eq_zero (by simp [ne])]
      have := widenBits_two_pow_le nodupRest inRest
      omega

/-- **Each candidate's bit adds at most the candidate's cost.**

Read `widenCandidates_cost nodup`. `nodup` says the record type IDs are distinct. -/
theorem widenCandidates_cost {entries : Full.Epoch1.RecordEntries} {spare : ℕ}
    (nodup : (entries.map (·.type.id)).Nodup) :
    ∀ candidate ∈ widenCandidates spare entries,
      widenBits entries candidate.1 ≤ candidate.2.1 := by
  intro candidate mem
  obtain ⟨entry, inList, chosen⟩ := List.mem_filterMap.mp mem
  cases hb : classLogicalBits entry.type with
  | none => simp [widenCandidateOf, hb] at chosen
  | some bits =>
    cases hp : Full.isPow2 bits
    · by_cases hc : spare < widenCost bits entry.capacity
      · simp [widenCandidateOf, hb, hp, hc] at chosen
      · have eq : widenCandidateOf spare entry = some (2 ^ entry.type.id,
            widenCost bits entry.capacity, (onesCount bits - 1) * onesCount entry.capacity) := by
          simp [widenCandidateOf, hb, hp, hc]
        rw [eq] at chosen
        cases chosen
        exact (widenBits_two_pow_le nodup inList).trans (entryWidenBits_le hb)
    · simp [widenCandidateOf, hb, hp] at chosen

/-! ### The search spends only spare bits -/

/-- **Every table entry fits the spare bits and pays for its mask.** An entry `(cost, mask)` has
`cost` at most `spare`, and `mask` adds at most `cost` bits. -/
def TableBounded (entries : Full.Epoch1.RecordEntries) (spare : ℕ) (table : WidenTable) : Prop :=
  ∀ s pair, table s = some pair → pair.1 ≤ spare ∧ widenBits entries pair.2 ≤ pair.1

private theorem keepLess_cases {current : Option (ℕ × ℕ)} {candidate pair : ℕ × ℕ}
    (h : keepLess current candidate = some pair) : pair = candidate ∨ current = some pair := by
  cases current with
  | none =>
    simp only [keepLess, Option.some.injEq] at h
    exact Or.inl h.symm
  | some old =>
    by_cases less : lexLess candidate old = true
    · have eq : keepLess (some old) candidate = some candidate := by simp [keepLess, less]
      rw [eq] at h
      exact Or.inl (Option.some.inj h).symm
    · have eq : keepLess (some old) candidate = some old := by simp [keepLess, less]
      rw [eq] at h
      exact Or.inr h

private theorem widenSlot_cases {spare cost bit : ℕ} {current previous : Option (ℕ × ℕ)}
    {pair : ℕ × ℕ} (h : widenSlot spare cost bit current previous = some pair) :
    current = some pair ∨ ∃ prev, previous = some prev ∧ prev.1 + cost ≤ spare ∧
      pair = (prev.1 + cost, prev.2 ||| bit) := by
  cases previous with
  | none =>
    simp only [widenSlot] at h
    exact Or.inl h
  | some prev =>
    by_cases fits : prev.1 + cost ≤ spare
    · have eq : widenSlot spare cost bit current (some prev) =
          keepLess current (prev.1 + cost, prev.2 ||| bit) := by simp [widenSlot, fits]
      rw [eq] at h
      rcases keepLess_cases h with same | same
      · exact Or.inr ⟨prev, rfl, fits, same⟩
      · exact Or.inl same
    · have eq : widenSlot spare cost bit current (some prev) = current := by
        simp [widenSlot, fits]
      rw [eq] at h
      exact Or.inl h

private theorem widenStep_bounded {entries : Full.Epoch1.RecordEntries} {spare : ℕ}
    {state : WidenTable × ℕ} {candidate : ℕ × ℕ × ℕ}
    (bounded : TableBounded entries spare state.1)
    (cost : widenBits entries candidate.1 ≤ candidate.2.1) :
    TableBounded entries spare (widenStep spare state candidate).1 := by
  intro s pair h
  simp only [widenStep] at h
  split at h
  · rcases widenSlot_cases h with same | ⟨prev, previous, fits, rfl⟩
    · exact bounded s pair same
    · have old := (bounded _ prev previous).2
      have sub := widenBits_or_le entries prev.2 candidate.1
      exact ⟨fits, by dsimp only; omega⟩
  · exact bounded s pair h

private theorem foldl_widenStep_bounded {entries : Full.Epoch1.RecordEntries} {spare : ℕ} :
    ∀ (candidates : List (ℕ × ℕ × ℕ)),
      (∀ candidate ∈ candidates, widenBits entries candidate.1 ≤ candidate.2.1) →
      ∀ state : WidenTable × ℕ, TableBounded entries spare state.1 →
        TableBounded entries spare (candidates.foldl (widenStep spare) state).1
  | [], _, _, bounded => bounded
  | candidate :: rest, costs, state, bounded =>
    foldl_widenStep_bounded rest (fun other mem => costs other (by simp [mem]))
      (widenStep spare state candidate) (widenStep_bounded bounded (costs candidate (by simp)))

private theorem initialWidenTable_bounded (entries : Full.Epoch1.RecordEntries) (spare : ℕ) :
    TableBounded entries spare initialWidenTable := by
  intro s pair h
  simp only [initialWidenTable] at h
  split at h
  · cases h
    show (0 : ℕ) ≤ spare ∧ widenBits entries 0 ≤ 0
    exact ⟨Nat.zero_le _, (widenBits_zero entries).le⟩
  · cases h

private theorem widenBits_bestWidenMask_le {entries : Full.Epoch1.RecordEntries} {spare : ℕ}
    {table : WidenTable} (bounded : TableBounded entries spare table) (maxSaved : ℕ) :
    widenBits entries (bestWidenMask table maxSaved) ≤ spare := by
  unfold bestWidenMask
  cases h : (List.range (maxSaved + 1)).reverse.findSome? table with
  | none =>
    show widenBits entries 0 ≤ spare
    rw [widenBits_zero]
    exact Nat.zero_le _
  | some pair =>
    obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some h
    have := bounded s pair hs
    show widenBits entries pair.2 ≤ spare
    omega

/-- **The searched mask adds at most the spare bits.** The search keeps only candidate sets whose
total cost fits the spare bits, and each mask bit adds at most its candidate's cost.

Read `widenBits_optimalWidenMask_le nodup`. `nodup` says the record type IDs are distinct. -/
theorem widenBits_optimalWidenMask_le {entries : Full.Epoch1.RecordEntries}
    (nodup : (entries.map (·.type.id)).Nodup) :
    widenBits entries (optimalWidenMask entries) ≤ widenSpare entries := by
  unfold optimalWidenMask
  split_ifs
  · rw [widenBits_zero]
    exact Nat.zero_le _
  · rw [widenBits_zero]
    exact Nat.zero_le _
  · have bounded : TableBounded entries (widenSpare entries)
        (widenTable (widenSpare entries) (widenCandidates (widenSpare entries) entries)) :=
      foldl_widenStep_bounded _ (widenCandidates_cost nodup) (initialWidenTable, 0)
        (initialWidenTable_bounded entries _)
    exact widenBits_bestWidenMask_le bounded _

end BinaryJoltQed.Spec.Full.Epoch1
