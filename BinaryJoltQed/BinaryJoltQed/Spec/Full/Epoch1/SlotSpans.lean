import BinaryJoltQed.Spec.Full.Epoch1.PlanLayout
import BinaryJoltQed.Spec.Full.Epoch1.WidenSearch
import BinaryJoltQed.Spec.Full.Proofs.Placement

/-!
# The bit exponent of Rust's slot spans

A per-class integer layout lays the logical bits of every present M and Xbigint record into one
bit cube. Rust sums the piece areas of the searched widen mask. `SlotSpans::log_bits` is the
ceiling logarithm of that sum.

The search only spends spare bits, so the sum stays at most the next power of two of the logical
bits. The bit exponent is therefore the ceiling logarithm of the logical bits, whatever mask the
search picks.

`slotSpanLogBits` is the concrete form of the `spanLogBits` argument of `PlannerLayoutLaw`.

## Main definitions

* `slotSpanBits`: the bits that the pieces of a widen mask cover.
* `slotSpanLogBits`: Rust's bit exponent of the slot spans of the present integer classes.

## Main results

* `slotSpanBits_eq`: the pieces cover the logical bits plus the widening cost.
* `slotSpanLogBits_eq_clog2`: the bit exponent is the ceiling logarithm of the logical bits.
* `slotSpanLogBits_of_valid`: the same on a header that passes Rust's entry check.
* `logN_of_plannerLayoutLaw`: under the layout law, a per-class plan has that bit exponent.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### Rust's computation -/

/-- **The piece areas of a whole class.** Each rank span of the capacity holds one piece of the
class width rounded up to a power of two.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::with_widen_mask` -/
def wholePieceAreas (bits capacity : ℕ) : List ℕ :=
  (Full.capacitySpans capacity).map fun logHeight => 2 ^ (Full.clog2 bits + logHeight)

/-- **The piece areas of a split class.** Each rank span holds one piece per dyadic span of the
class width.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::with_widen_mask` -/
def splitPieceAreas (bits capacity : ℕ) : List ℕ :=
  (Full.capacitySpans capacity).flatMap fun logHeight =>
    (Full.capacitySpans bits).map fun logWidth => 2 ^ (logWidth + logHeight)

/-- **The piece areas of one entry under a widen mask.** A class is whole when its width is a
power of two or the mask widens it. Otherwise it is split. Other record types have no pieces.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::with_widen_mask` -/
def entryPieceAreas (mask : ℕ) (entry : Full.Epoch1.RecordEntry) : List ℕ :=
  match classLogicalBits entry.type with
  | none => []
  | some bits =>
    if (!Full.isPow2 bits && mask.testBit entry.type.id) || Full.isPow2 bits then
      wholePieceAreas bits entry.capacity
    else splitPieceAreas bits entry.capacity

/-- **The bits that the pieces of a widen mask cover.** Rust sorts the pieces before it sums
their areas. The order does not change the sum.

`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::with_widen_mask`,
`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::assigned_bits` -/
def slotSpanBits (entries : Full.Epoch1.RecordEntries) (mask : ℕ) : ℕ :=
  (entries.flatMap (entryPieceAreas mask)).sum

/-- **The present integer entries.** These are the M and Xbigint entries of positive capacity,
in header order. Rust builds a list from the present classes before it places them. Its entries
have the same types and capacities, but each live count is set to the capacity. So the two
lists are equal on a reserved header, where each live count is its capacity. On any header the
piece areas agree, since they read only the types and the capacities.

`crates/binary-jolt-verifier/src/bitz/plan/layout.rs::Layout::record_entries` -/
def integerPresent (entries : Full.Epoch1.RecordEntries) : Full.Epoch1.RecordEntries :=
  entries.filter fun entry => (classLogicalBits entry.type).isSome && decide (0 < entry.capacity)

/-- **Rust's bit exponent of the slot spans.** It is the ceiling logarithm of the bits that the
pieces of the searched mask cover, over the present integer entries. It is zero without bits, as
in `Layout::new`.

Read `slotSpanLogBits entries`. `entries` is the capacity header.

`crates/binary-jolt-verifier/src/bitz/plan/layout.rs::Layout::new`,
`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::new`,
`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::log_bits` -/
def slotSpanLogBits (entries : Full.Epoch1.RecordEntries) : ℕ :=
  Full.clog2 (slotSpanBits (integerPresent entries) (optimalWidenMask (integerPresent entries)))

/-! ### The closed form of the bit exponent -/

private theorem sum_flatMap_eq {α : Type} (f : α → List ℕ) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => rfl
  | a :: rest => by
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap_eq f rest]

private theorem sum_ite (c : Prop) [Decidable c] (a b : List ℕ) :
    (if c then a else b).sum = if c then a.sum else b.sum := by
  split <;> rfl

private theorem wholePieceAreas_sum (bits capacity : ℕ) :
    (wholePieceAreas bits capacity).sum = 2 ^ Full.clog2 bits * capacity := by
  simp only [wholePieceAreas, pow_add, List.sum_map_mul_left, Full.capacitySpans_sum]

private theorem splitPieceAreas_sum (bits capacity : ℕ) :
    (splitPieceAreas bits capacity).sum = bits * capacity := by
  rw [splitPieceAreas, sum_flatMap_eq]
  simp only [pow_add, List.sum_map_mul_right, List.sum_map_mul_left, Full.capacitySpans_sum]

private theorem two_pow_clog2_of_isPow2 {n : ℕ} (h : Full.isPow2 n = true) :
    2 ^ Full.clog2 n = n := by
  have parts : n ≠ 0 ∧ (n &&& (n - 1)) = 0 := by
    simpa [Full.isPow2] using h
  obtain ⟨k, rfl⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp parts
  rw [Full.clog2_eq_clog, Nat.clog_pow 2 k (by decide)]

private theorem widen_identity (bits capacity : ℕ) :
    2 ^ Full.clog2 bits * capacity = bits * capacity + widenCost bits capacity := by
  have le := Nat.mul_le_mul_right capacity (Full.le_two_pow_clog2 bits)
  rw [widenCost, Nat.sub_mul]
  omega

private theorem entryPieceAreas_sum (mask : ℕ) (entry : Full.Epoch1.RecordEntry) :
    (entryPieceAreas mask entry).sum =
      ((classLogicalBits entry.type).map (· * entry.capacity)).getD 0 +
        entryWidenBits mask entry := by
  unfold entryPieceAreas entryWidenBits
  cases classLogicalBits entry.type with
  | none => rfl
  | some bits =>
    dsimp only
    rw [sum_ite, wholePieceAreas_sum, splitPieceAreas_sum]
    cases hp : Full.isPow2 bits
    · cases mask.testBit entry.type.id
      · simp
      · have key := widen_identity bits entry.capacity
        simp [key]
    · have key := two_pow_clog2_of_isPow2 hp
      simp [key]

/-- **The pieces cover the logical bits plus the widening cost of the mask.** -/
theorem slotSpanBits_eq (entries : Full.Epoch1.RecordEntries) (mask : ℕ) :
    slotSpanBits entries mask = logicalBitsOf entries + widenBits entries mask := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [slotSpanBits, logicalBitsOf, List.flatMap_cons, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [widenBits_cons, ih, entryPieceAreas_sum]
    omega

private theorem logicalBitsOf_integerPresent :
    ∀ entries : Full.Epoch1.RecordEntries,
      logicalBitsOf (integerPresent entries) = logicalBitsOf entries
  | [] => rfl
  | entry :: rest => by
    have ih := logicalBitsOf_integerPresent rest
    simp only [integerPresent, List.filter_cons] at ih ⊢
    split
    · simp only [logicalBitsOf, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · rename_i drop
      have zero : ((classLogicalBits entry.type).map (· * entry.capacity)).getD 0 = 0 := by
        cases hb : classLogicalBits entry.type with
        | none => rfl
        | some bits =>
          have empty : entry.capacity = 0 := by
            simp [hb] at drop
            omega
          simp [empty]
      simp only [logicalBitsOf, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- **The bit exponent of the slot spans is the ceiling logarithm of the logical bits.** The
widen-mask search therefore does not change it.

Read `slotSpanLogBits_eq_clog2 nodup`. `nodup` says the record type IDs of the header are
distinct, which `RecordEntries::new` checks. Without it a mask bit could widen two entries. -/
theorem slotSpanLogBits_eq_clog2 {entries : Full.Epoch1.RecordEntries}
    (nodup : (entries.map (·.type.id)).Nodup) :
    slotSpanLogBits entries = Full.clog2 (logicalBitsOf entries) := by
  have nodupPresent : ((integerPresent entries).map (·.type.id)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) nodup
  have bound := widenBits_optimalWidenMask_le nodupPresent
  have le := Full.le_two_pow_clog2 (logicalBitsOf (integerPresent entries))
  unfold widenSpare at bound
  have upper : logicalBitsOf (integerPresent entries) +
      widenBits (integerPresent entries) (optimalWidenMask (integerPresent entries)) ≤
        2 ^ Nat.clog 2 (logicalBitsOf (integerPresent entries)) := by
    rw [← Full.clog2_eq_clog]
    omega
  unfold slotSpanLogBits
  rw [slotSpanBits_eq, ← logicalBitsOf_integerPresent entries, Full.clog2_eq_clog,
    Full.clog2_eq_clog]
  exact le_antisymm (Nat.clog_le_of_le_pow upper)
    (Nat.clog_mono_right 2 (Nat.le_add_right _ _))

private theorem pairwise_of_strictlyIncreasing :
    ∀ ids : List ℕ, Full.strictlyIncreasing ids = true → ids.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [Full.strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := pairwise_of_strictlyIncreasing (b :: rest) h.2
    refine List.Pairwise.cons ?_ tail
    intro c mem
    rcases List.mem_cons.mp mem with same | inRest
    · rw [same]
      exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons tail inRest)

/-- **A valid header has distinct record type IDs.** `RecordEntries::new` requires strictly
increasing IDs.

`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::new` -/
theorem idsNodup_of_valid {entries : Full.Epoch1.RecordEntries} (valid : entries.valid = true) :
    (entries.map (·.type.id)).Nodup := by
  simp only [Full.Epoch1.RecordEntries.valid, Bool.and_eq_true] at valid
  exact (pairwise_of_strictlyIncreasing _ valid.2).imp Nat.ne_of_lt

/-- **On a valid header, the bit exponent is the ceiling logarithm of the logical bits.**

Read `slotSpanLogBits_of_valid valid`. `valid` is Rust's check of the record entries. -/
theorem slotSpanLogBits_of_valid {entries : Full.Epoch1.RecordEntries}
    (valid : entries.valid = true) :
    slotSpanLogBits entries = Full.clog2 (logicalBitsOf entries) :=
  slotSpanLogBits_eq_clog2 (idsNodup_of_valid valid)

/-- **A per-class plan has the ceiling logarithm of the logical bits as its bit exponent.** This
holds under the layout law with Rust's slot spans.

Read `logN_of_plannerLayoutLaw layout valid planned perClass`. `layout` is the layout law for
Rust's slot spans. It is the one premise here on the abstract planner. `valid` is Rust's entry
check. `planned` says the planner selects `plan`. `perClass` says the plan has no shared width.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem logN_of_plannerLayoutLaw {mirrors : Full.Epoch1.Mirrors} {cfg : Configuration}
    {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (layout : PlannerLayoutLaw mirrors slotSpanLogBits) (valid : entries.valid = true)
    (planned : mirrors.plan cfg logT entries = some (some plan))
    (perClass : plan.sharedWidth = none) :
    plan.logN = Full.clog2 (logicalBitsOf entries) := by
  have law := layout cfg logT entries plan planned
  rw [perClass] at law
  rw [law.1, slotSpanLogBits_of_valid valid]

end BinaryJoltQed.Spec.Full.Epoch1
