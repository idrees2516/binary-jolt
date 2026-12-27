import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Ranks
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Unique
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Width

/-!
# Rust's packed vector is the plan's honest bit vector

Rust's prover walks the blocks in slot order. A block of an Xbigint class takes the class's next
live records, then padding. It copies their bits below the class width. The plan's honest bit
vector instead reads each slot's record by its rank. This file proves that the two vectors are
equal.

Three facts make them agree. The prover's running count of a class's records is the smaller of
its live count and the span's first rank. Each slot lies in one span and each bit in one piece.
So the plan's search finds the block that the prover writes. Every record has zero
bits past its width, so the padded columns agree.

## Main statements

* `takeLive_consumed`: the prover's running count at each block.
* `packedVector_eq_logicalVector`: the two vectors agree when the records fit their width.
* `packingAgrees`: `PackingAgrees` holds.
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)

/-! ### The prover's running count -/

/-- Rust's walk visits every span once, in slot order. -/
theorem takeLive_map_fst (counts : CatalogueClass → ℕ) :
    ∀ (consumed : CatalogueClass → ℕ) (spans : List ClassSpan),
      (takeLive counts consumed spans).map Prod.fst = spans
  | _, [] => rfl
  | consumed, span :: rest => by
    simp only [takeLive, List.map_cons, takeLive_map_fst counts _ rest]

/-- **The running count at each block, from any start.** Suppose the count of each class starts
at the smaller of its live count and some base. At the block of index `index`, let $s$ be the
base plus the heights of the class's earlier blocks. The count is the smaller of the live count
and $s$. -/
theorem takeLive_getElem? (counts : CatalogueClass → ℕ) :
    ∀ (consumed base : CatalogueClass → ℕ) (spans : List ClassSpan),
      (∀ c, consumed c = min (counts c) (base c)) → ∀ (index : ℕ) (entry : ClassSpan × ℕ),
      (takeLive counts consumed spans)[index]? = some entry →
        spans[index]? = some entry.1 ∧ entry.2 = min (counts entry.1.cls)
          (base entry.1.cls + (((spans.take index).filter fun prior =>
            prior.cls = entry.1.cls).map fun prior => 2 ^ prior.logHeight).sum)
  | _, _, [], _, _, _, h => by simp [takeLive] at h
  | consumed, base, span :: rest, hc, 0, entry, h => by
    simp only [takeLive, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hc]
  | consumed, base, span :: rest, hc, index + 1, entry, h => by
    simp only [takeLive, List.getElem?_cons_succ] at h
    have hc' (c : CatalogueClass) :
        Function.update consumed span.cls (consumed span.cls +
            min (counts span.cls - consumed span.cls) (2 ^ span.logHeight)) c =
          min (counts c) (Function.update base span.cls (base span.cls + 2 ^ span.logHeight) c) := by
      by_cases e : c = span.cls
      · subst e
        simp only [Function.update_self, hc]
        generalize 2 ^ span.logHeight = H
        omega
      · simp only [Function.update_of_ne e, hc c]
    obtain ⟨h1, h2⟩ := takeLive_getElem? counts _ _ rest hc' index entry h
    refine ⟨by simpa using h1, ?_⟩
    rw [h2, List.take_succ_cons, List.filter_cons]
    by_cases e : span.cls = entry.1.cls
    · simp [e, Function.update_self]
      omega
    · simp [e, Function.update_of_ne (Ne.symm e)]

/-- **Rust's running count at a block is the smaller of the live count and the first rank.**
Rust starts an Xbigint block at the class's records used so far. Each span's first rank counts
the slots of the class's earlier spans. So the count is the first rank until the live records
run out.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:412` (`consumed`) -/
theorem takeLive_consumed {capacities counts : CatalogueClass → ℕ} {entry : ClassSpan × ℕ}
    (h : entry ∈ takeLive counts (fun _ => 0) (classSpans capacities)) :
    entry.1 ∈ classSpans capacities ∧ entry.2 = min (counts entry.1.cls) entry.1.firstRank := by
  obtain ⟨index, hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨h1, h2⟩ := takeLive_getElem? counts (fun _ => 0) (fun _ => 0) _ (fun c => by simp)
    index entry hi
  simp only [zero_add] at h2
  refine ⟨List.mem_of_getElem? h1, ?_⟩
  rw [h2, ← spanRanksFollowCapacity capacities index entry.1 h1]

/-- **A block's record at local slot $j$ is the record of rank `first + j`.** Rust takes the
live record `consumed + j` while $j$ is below the block's live count, and padding after it. With
the count at the smaller of the live count and the first rank, that is `recordAtRank`. -/
theorem block_record_eq (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) {cls : CatalogueClass}
    {first consumed j h : ℕ} (hc : consumed = min (counts cls) first) (hj : j < 2 ^ h) :
    (if j < min (counts cls - consumed) (2 ^ h) then live cls (consumed + j) else cls.padding) =
      cls.recordAtRank counts live (first + j) := by
  unfold CatalogueClass.recordAtRank
  by_cases h1 : j < min (counts cls - consumed) (2 ^ h)
  · have hf : first ≤ counts cls := by
      by_contra hf
      rw [min_eq_left (by omega)] at hc
      rw [hc, Nat.sub_self] at h1
      exact absurd h1 (by simp)
    rw [min_eq_right hf] at hc
    have h2 : first + j < counts cls := by
      have := (lt_min_iff.mp h1).1
      omega
    simp only [h1, h2, ↓reduceIte]
    rw [hc]
  · have h2 : ¬ first + j < counts cls := by
      intro h2
      refine h1 (lt_min_iff.mpr ⟨?_, hj⟩)
      rcases le_total (counts cls) first with hf | hf
      · omega
      · rw [min_eq_right hf] at hc
        omega
    simp only [h1, h2, ↓reduceIte]

/-! ### The two vectors agree -/

/-- **A plan slot inside a span reads that span's record.** The slot of local index $j$ holds
the record of rank `firstRank + j`, and its class is the span's class. -/
theorem planLayout_slot_of_span {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    {span : ClassSpan} (hspan : span ∈ classSpans capacities) {slot : ℕ}
    (hs : span.holds slot = true) (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) (bit : ℕ) :
    (planLayout capacities widenMask).slotBit (planRecords capacities counts live) slot bit =
      span.cls.recordBit
        (span.cls.recordAtRank counts live (span.firstRank + (slot - span.slotBase))) bit := by
  simp only [ClassLayout.slotBit, planLayout, classSpans_find_eq hspan hs, Option.map_some,
    planRecords]

/-- A slot of a span lies below the slot count rounded up to a power of two. -/
theorem slot_lt_of_span {capacities : CatalogueClass → ℕ} {widenMask : ℕ} {span : ClassSpan}
    (hspan : span ∈ classSpans capacities) {j : ℕ} (hj : j < 2 ^ span.logHeight) :
    span.slotBase + j < 2 ^ (planLayout capacities widenMask).logSlots := by
  have bound := (placeSpans_bounds hspan).2
  rw [zero_add] at bound
  calc span.slotBase + j < span.slotBase + 2 ^ span.logHeight := by omega
    _ ≤ classSlotCount capacities := bound
    _ ≤ 2 ^ Nat.clog 2 (classSlotCount capacities) := Nat.le_pow_clog (by decide) _

/-- **Each bit Rust writes is a set bit of the plan's honest vector.** -/
theorem logicalVector_of_packed {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
    {live : (cls : CatalogueClass) → ℕ → cls.Record} {position : ℕ}
    {entry : ClassSpan × ℕ} (hentry : entry ∈ takeLive counts (fun _ => 0) (classSpans capacities))
    {piece : ClassPiece} (hpiece : piece ∈ classPieces capacities widenMask)
    (hps : piece.span = entry.1) {j : ℕ} (hj : j < 2 ^ entry.1.logHeight) {c : ℕ}
    (hc : c < min (entry.1.cls.logicalBits - piece.firstBit) (2 ^ piece.logWidth))
    (hpos : position = piece.offset + c + 2 ^ piece.logWidth * j)
    (hbit : entry.1.cls.recordBit
      (if j < min (counts entry.1.cls - entry.2) (2 ^ entry.1.logHeight) then
        live entry.1.cls (entry.2 + j) else entry.1.cls.padding) (piece.firstBit + c) = true) :
    ∃ slot < 2 ^ (planLayout capacities widenMask).logSlots, ∃ bit,
      (planLayout capacities widenMask).bitPosition slot bit = some position ∧
        (planLayout capacities widenMask).slotBit (planRecords capacities counts live) slot bit =
          true := by
  obtain ⟨hspan, hsnd⟩ := takeLive_consumed hentry
  have hc2 : c < 2 ^ piece.logWidth := lt_of_lt_of_le hc (min_le_right _ _)
  have hhold : entry.1.holds (entry.1.slotBase + j) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  have hpold : piece.holds entry.1 (piece.firstBit + c) = true :=
    decide_eq_true ⟨hps, Nat.le_add_right _ _, Nat.add_lt_add_left hc2 _⟩
  refine ⟨entry.1.slotBase + j, slot_lt_of_span hspan hj, piece.firstBit + c, ?_, ?_⟩
  · simp only [planLayout, classSpans_find_eq hspan hhold, classPieces_find_eq hpiece hpold,
      Option.bind_some, Option.map_some, Nat.add_sub_cancel_left, hpos]
  · rw [planLayout_slot_of_span hspan hhold, Nat.add_sub_cancel_left,
      ← block_record_eq counts live hsnd hj]
    exact hbit

/-- **Each set bit of the plan's honest vector is a bit Rust writes**, when the records fit
their width. -/
theorem packed_of_logicalVector {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
    {live : (cls : CatalogueClass) → ℕ → cls.Record} (hfit : RecordsFitWidth counts live)
    {position slot bit : ℕ}
    (hpos : (planLayout capacities widenMask).bitPosition slot bit = some position)
    (hbit : (planLayout capacities widenMask).slotBit (planRecords capacities counts live) slot
      bit = true) :
    ∃ entry ∈ takeLive counts (fun _ => 0) (classSpans capacities),
      ∃ piece ∈ classPieces capacities widenMask, piece.span = entry.1 ∧
        ∃ j < 2 ^ entry.1.logHeight,
          ∃ c < min (entry.1.cls.logicalBits - piece.firstBit) (2 ^ piece.logWidth),
            position = piece.offset + c + 2 ^ piece.logWidth * j ∧
              entry.1.cls.recordBit
                (if j < min (counts entry.1.cls - entry.2) (2 ^ entry.1.logHeight) then
                  live entry.1.cls (entry.2 + j) else entry.1.cls.padding)
                (piece.firstBit + c) = true := by
  obtain ⟨span, hspan, hs, piece, hpiece, hold, hx⟩ := planLayout_bitPosition_eq hpos
  have hin : span ∈ (takeLive counts (fun _ => 0) (classSpans capacities)).map Prod.fst := by
    rw [takeLive_map_fst]; exact hspan
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hin
  obtain ⟨-, hsnd⟩ := takeLive_consumed hentry
  obtain ⟨s1, s2⟩ := of_decide_eq_true hs
  obtain ⟨hps, b1, b2⟩ := of_decide_eq_true hold
  rw [planLayout_slot_of_span hspan hs] at hbit
  have hw : bit < entry.1.cls.logicalBits := by
    by_contra hw
    rw [hfit _ _ _ (not_lt.mp hw)] at hbit
    exact Bool.false_ne_true hbit
  have hj : slot - entry.1.slotBase < 2 ^ entry.1.logHeight := by omega
  refine ⟨entry, hentry, piece, hpiece, hps, slot - entry.1.slotBase, hj, bit - piece.firstBit,
    lt_min (by omega) (by omega), hx, ?_⟩
  rw [block_record_eq counts live hsnd hj, Nat.add_sub_of_le b1]
  exact hbit

/-- **Rust's packed vector is the plan's honest bit vector**, when the records fit their width.

The premise `hfit` says no record has a set bit past its class width. Rust copies only the bits
below the width, and the honest vector reads the padded columns too.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
theorem packedVector_eq_logicalVector (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) (hfit : RecordsFitWidth counts live) :
    packedVector capacities counts widenMask live =
      (planLayout capacities widenMask).logicalVector (planRecords capacities counts live) := by
  funext position
  unfold packedVector ClassLayout.logicalVector
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨entry, hentry, piece, hpiece, hps, j, hj, c, hc, hpos, hbit⟩
    exact logicalVector_of_packed hentry hpiece hps hj hc hpos hbit
  · rintro ⟨slot, -, bit, hpos, hbit⟩
    exact packed_of_logicalVector hfit hpos hbit

/-- **`PackingAgrees` holds**: Rust's packed vector is the plan's honest bit vector of
`planRecords`, for every plan and every live record function.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
theorem packingAgrees (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) :
    PackingAgrees capacities counts widenMask live := fun hfit =>
  packedVector_eq_logicalVector capacities counts widenMask live hfit

/-- **Rust's packed vector is the plan's honest bit vector** for the live records of Rust's
encoder.

The premise `hlive` says each live Xbigint record is the encoding of some operands. It makes
every record fit its width.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`),
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem packedVector_eq_logicalVector_of_encode (capacities counts : CatalogueClass → ℕ)
    (widenMask : ℕ) (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hlive : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank)) :
    packedVector capacities counts widenMask live =
      (planLayout capacities widenMask).logicalVector (planRecords capacities counts live) :=
  packedVector_eq_logicalVector capacities counts widenMask live
    (recordsFitWidth_of_encode counts live hlive)

end BinaryJoltQed.Piop.Integer
