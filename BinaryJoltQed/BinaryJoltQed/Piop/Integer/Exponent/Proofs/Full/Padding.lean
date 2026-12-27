import BinaryJoltQed.Piop.Integer.Proofs.Bigint.JointMLeaves
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.LayoutCovers
import BinaryJoltQed.Piop.Integer.Proofs.Catalogue

/-!
# The public padding of a joint plan

The joint front asks that every logical bit outside the M region and the Xbigint region be a
public padding bit. In Rust's layout of a plan
(`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426`, `IntegerLayout::from_bigint_plan`)
such a bit is one of four kinds: a position that no slot places, a column past the width of its
class, a bit of a padding Xbigint record, or a bit of an M slot. The first three read the same
on the honest vector and on the vector of padding records, when the records fit their widths.
The fourth lies in the M region when the M leaves cover the plan's M slots. This file states the
two facts and proves the padding premise from them.

## Main definitions

* `planPadding`: the plan's vector of padding records, the public padding.
* `SplitBase.AtPlan`: the base's bits are the plan's vector of some fitting live records.
* `SplitBase.CoversPlanMSlots`: a region holds every M slot's logical bits.

## Main statements

* `classSpans_eq_of_rank`: one span of a class holds a rank.
* `planRankSlot_eq`: the slot of a rank is its slot in the span that holds it.
* `mem_planXbigintRegion`: a live Xbigint record's logical bit is in the Xbigint region.
* `SplitBase.padded_planPadding`: the bits outside both regions are the public padding.
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)
open Records (dyadicRanges dyadicExponents)

/-- A prefix of the filtered spans that ends before a selected span sums below a longer one by
at least that span. -/
private theorem sum_take_add_le {l : List ClassSpan} {i j : ℕ} (hij : i < j) {x : ClassSpan}
    (hx : l[i]? = some x) (P : ClassSpan → Bool) (hP : P x = true) (f : ClassSpan → ℕ) :
    (((l.take i).filter P).map f).sum + f x ≤ (((l.take j).filter P).map f).sum := by
  have pre : l.take (i + 1) <+: l.take j := by
    have h := List.take_prefix (i + 1) (l.take j)
    rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  obtain ⟨t, ht⟩ := (pre.filter P).map f
  rw [← ht, List.sum_append, List.take_add_one, hx]
  simp [hP]

/-- **One span of a class holds a rank**: two spans of the plan of one class whose rank ranges
both hold a rank are equal. The ranks of a class's spans follow its capacity in slot order
(`spanRanksFollowCapacity`), so a later span starts past an earlier one's ranks. -/
theorem classSpans_eq_of_rank {capacities : CatalogueClass → ℕ} {span span' : ClassSpan}
    (h : span ∈ classSpans capacities) (h' : span' ∈ classSpans capacities)
    (hcls : span.cls = span'.cls) {rank : ℕ} (lo : span.firstRank ≤ rank)
    (hi : rank < span.firstRank + 2 ^ span.logHeight) (lo' : span'.firstRank ≤ rank)
    (hi' : rank < span'.firstRank + 2 ^ span'.logHeight) : span = span' := by
  have key : ∀ {i j : ℕ} {s s' : ClassSpan}, i < j → (classSpans capacities)[i]? = some s →
      (classSpans capacities)[j]? = some s' → s.cls = s'.cls →
      s.firstRank + 2 ^ s.logHeight ≤ s'.firstRank := by
    intro i j s s' hij hs hs' hc
    rw [spanRanksFollowCapacity capacities j s' hs', spanRanksFollowCapacity capacities i s hs,
      hc]
    exact sum_take_add_le hij hs _ (decide_eq_true hc) _
  obtain ⟨i, hi_⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h'
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := key hij hi_ hj hcls
    omega
  · exact Option.some_injective _ (hi_.symm.trans hj)
  · have := key hij hj hi_ hcls.symm
    omega

/-- **The slot of a rank** is the slot at the rank's offset in the span that holds it. -/
theorem planRankSlot_eq {capacities : CatalogueClass → ℕ} {span : ClassSpan}
    (h : span ∈ classSpans capacities) {rank : ℕ} (lo : span.firstRank ≤ rank)
    (hi : rank < span.firstRank + 2 ^ span.logHeight) :
    planRankSlot capacities span.cls rank = some (span.slotBase + (rank - span.firstRank)) := by
  unfold planRankSlot
  obtain ⟨found, hf⟩ : ∃ found, (classSpans capacities).find? (fun s =>
      decide (s.cls = span.cls ∧ s.firstRank ≤ rank ∧ rank < s.firstRank + 2 ^ s.logHeight)) =
        some found :=
    Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨span, h, decide_eq_true ⟨rfl, lo, hi⟩⟩)
  have found := List.find?_some hf
  simp only [decide_eq_true_eq] at found
  obtain ⟨hc, hl, hh⟩ := found
  rw [hf, classSpans_eq_of_rank (List.mem_of_find?_eq_some hf) h hc hl hh lo hi]
  rfl

/-- A span of the plan has a class of positive capacity. -/
theorem capacity_pos_of_mem_classSpans {capacities : CatalogueClass → ℕ} {span : ClassSpan}
    (h : span ∈ classSpans capacities) : 0 < capacities span.cls := by
  have hr : span.rank ∈ classRanks capacities := by
    have hm := List.mem_map_of_mem (f := ClassSpan.rank) h
    rw [classSpans_eq, placeSpans_map_rank] at hm
    exact List.mem_mergeSort.1 hm
  obtain ⟨cls, -, hx⟩ := List.mem_flatMap.1 hr
  obtain ⟨⟨first, log⟩, hmem, he⟩ := List.mem_map.1 hx
  have hcls : cls = span.cls := congrArg Prod.fst he
  subst hcls
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0] at hmem
  simp [dyadicRanges, dyadicExponents, Nat.log2_zero] at hmem

/-- **A live Xbigint record's logical bit is in the Xbigint region**: a bit below the class
width of a slot of an Xbigint span, whose rank is below the class's live count, has its place in
`planXbigintRegion`. -/
theorem mem_planXbigintRegion {capacities counts : CatalogueClass → ℕ} {widenMask logBits : ℕ}
    {span : ClassSpan} (h : span ∈ classSpans capacities) {call : Call}
    (hcls : span.cls = .bigint call) {slot : ℕ} (holds : span.holds slot = true)
    (live : span.firstRank + (slot - span.slotBase) < counts (.bigint call)) {bit : ℕ}
    (hbit : bit < Bigint.logicalBits call) {index : Fin (2 ^ logBits)}
    (hp : (planLayout capacities widenMask).bitPosition slot bit = some index.val) :
    index ∈ planXbigintRegion capacities counts widenMask logBits := by
  obtain ⟨lo, hi⟩ := of_decide_eq_true holds
  have pos := capacity_pos_of_mem_classSpans h
  rw [hcls] at pos
  have rank := planRankSlot_eq h (rank := span.firstRank + (slot - span.slotBase))
    (Nat.le_add_right _ _) (by omega)
  rw [hcls, show span.slotBase + (span.firstRank + (slot - span.slotBase) - span.firstRank) =
    slot by omega] at rank
  have callOf : xbigintCallOf? (xbigintOrdinal call) = some call := by
    rw [← Ports.bigintCall_bigintFlavour call]
    simp [xbigintCallOf?, xbigintOrdinal]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, call,
    List.mem_filter.2 ⟨mem_bigintCatalogue call, decide_eq_true pos⟩, _, live, bit, hbit, ?_⟩
  simp only [planXbigintPosition, callOf, rank, hp, Option.bind_some, Fin.is_lt, dite_true,
    Fin.eta]

namespace ClassLayout

/-- Two record maps give the same bit at a position when every slot's bit placed there agrees. -/
theorem logicalVector_congr (layout : ClassLayout)
    {records records' : (slot : ℕ) → (cls : CatalogueClass) → cls.Record}
    {position : Fin (2 ^ layout.logBits)}
    (h : ∀ slot < 2 ^ layout.logSlots, ∀ bit,
      layout.bitPosition slot bit = some position.val →
        layout.slotBit records slot bit = layout.slotBit records' slot bit) :
    layout.logicalVector records position = layout.logicalVector records' position := by
  unfold logicalVector
  exact decide_eq_decide.2
    ⟨fun ⟨s, hs, b, hp, hb⟩ => ⟨s, hs, b, hp, (h s hs b hp).symm.trans hb⟩,
    fun ⟨s, hs, b, hp, hb⟩ => ⟨s, hs, b, hp, (h s hs b hp).trans hb⟩⟩

end ClassLayout

/-- **The public padding of a plan**: the plan's vector of the padding records, false past its
$2^n$ bits. Rust's prover writes a padding record into every slot past the live count
(`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461`, `PackedLogical::new_bigint`),
and the verifier knows those records. -/
noncomputable def planPadding (capacities : CatalogueClass → ℕ) (widenMask logBits : ℕ) :
    Fin (2 ^ logBits) → Bool := fun index =>
  if h : index.val < 2 ^ (planLayout capacities widenMask).logBits then
    (planLayout capacities widenMask).logicalVector (fun _ cls => cls.padding) ⟨index.val, h⟩
  else false

/-- **The base's bits are the plan's vector of the live records.** The base has the plan's
$2^n$ logical bits, and for every committed datum some live records, none with a set bit past
its class width, give the base's bits as the plan's honest vector of `planRecords`. Unproved:
this development does not yet read the joint configured table as records of the plan. Rust's
prover writes that vector (`packedVector_eq_logicalVector`), and its records are bit strings of
the class width (`recordsFitWidth`).
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
def SplitBase.AtPlan (base : SplitBase) (capacities counts : CatalogueClass → ℕ)
    (widenMask : ℕ) : Prop :=
  ∃ h : base.system.logBits = (planLayout capacities widenMask).logBits, ∀ data, ∃ live,
    RecordsFitWidth counts live ∧ ∀ index : base.Index, base.bitsOf data index =
      (planLayout capacities widenMask).logicalVector (planRecords capacities counts live)
        (Fin.cast (congrArg (2 ^ ·) h) index)

namespace SplitBase

variable (base : SplitBase) (region : Finset base.Index) (capacities counts : CatalogueClass → ℕ)
  (widenMask : ℕ)

/-- **A region holds the plan's M slots**: the place of every logical bit below the class width
of every slot that the plan gives an M class is in `region`. The M leaves of a plan
(`planMLeaves`) cover them (`planMLeaves_coversPlanMSlots`), and a plan with no M capacity has
no M slot, so the empty region covers them (`coversPlanMSlots_empty`). In Rust the M blocks are
blocks of the joint layout, and their rectangles hold the bits of every M slot.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426` (`IntegerLayout::from_bigint_plan`) -/
def CoversPlanMSlots : Prop :=
  ∀ slot < 2 ^ (planLayout capacities widenMask).logSlots, ∀ op,
    (planLayout capacities widenMask).slotClass slot = some (.m op) →
    ∀ bit < (CatalogueClass.m op).logicalBits, ∀ index : base.Index,
      (planLayout capacities widenMask).bitPosition slot bit = some index.val → index ∈ region

variable {base region capacities counts widenMask}

/-- **The bits outside both regions are the public padding.** If the base's bits are the plan's
vector of fitting live records (`SplitBase.AtPlan`) and `region` holds the plan's M slots
(`CoversPlanMSlots`), then outside `region` and the Xbigint region every logical bit is the
plan's padding bit (`planPadding`). Such a bit is unplaced, past its class width, of a padding
record, or of an M slot, which `region` holds. -/
theorem padded_planPadding (hbase : base.AtPlan capacities counts widenMask)
    (hm : base.CoversPlanMSlots region capacities widenMask) :
    base.Padded (region ∪ planXbigintRegion capacities counts widenMask base.system.logBits)
      (planPadding capacities widenMask base.system.logBits) base.bitEntry := by
  obtain ⟨hlog, hbits⟩ := hbase
  intro data index hout
  obtain ⟨live, fit, heq⟩ := hbits data
  have hlt : index.val < 2 ^ (planLayout capacities widenMask).logBits := hlog ▸ index.isLt
  simp only [SplitBase.bitEntry, planPadding, hlt, dite_true, heq]
  refine congrArg bitValue (ClassLayout.logicalVector_congr _ fun slot hs bit hp => ?_)
  unfold ClassLayout.slotBit
  cases hc : (planLayout capacities widenMask).slotClass slot with
  | none => rfl
  | some cls =>
    obtain ⟨span, hfind, rfl⟩ := Option.map_eq_some_iff.1 hc
    simp only [planRecords, hfind, CatalogueClass.recordAtRank]
    split_ifs with hlive
    · by_cases hwide : span.cls.logicalBits ≤ bit
      · have h1 := fit span.cls (span.firstRank + (slot - span.slotBase)) bit hwide
        have h2 := fit span.cls (counts span.cls) bit hwide
        simp only [CatalogueClass.recordAtRank, hlive, lt_irrefl, ↓reduceIte] at h1 h2
        rw [h1, h2]
      · refine absurd ?_ hout
        have hspan := List.mem_of_find?_eq_some hfind
        cases hcls : span.cls with
        | m op =>
          rw [hcls] at hc hwide
          exact Finset.mem_union_left _ (hm slot hs op hc bit (Nat.lt_of_not_le hwide) index hp)
        | bigint call =>
          rw [hcls] at hwide hlive
          exact Finset.mem_union_right _ (mem_planXbigintRegion hspan hcls (List.find?_some hfind)
            hlive (Nat.lt_of_not_le hwide) hp)
    · rfl

end SplitBase

/-! ### A small plan -/

/-- One `MULMOD` class over the secp256k1 base field with capacity two. -/
private def smallCapacities : CatalogueClass → ℕ
  | .bigint (.mulmod .secp256k1Base) => 2
  | _ => 0

/-- The small plan's one span. -/
private theorem smallSpans :
    classSpans smallCapacities = [⟨.bigint (.mulmod .secp256k1Base), 0, 1, 0⟩] := by
  rw [classSpans, List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

/-- Bit 5 of the second record of the small plan is in its Xbigint region. -/
example : (⟨1029, by decide⟩ : Fin (2 ^ 12)) ∈
    planXbigintRegion smallCapacities smallCapacities 0 12 := by
  refine mem_planXbigintRegion (span := ⟨.bigint (.mulmod .secp256k1Base), 0, 1, 0⟩)
    (slot := 1) (bit := 5) (by rw [smallSpans]; exact List.mem_singleton_self _) rfl
    (by decide) (by decide) (by decide) ?_
  simp only [planLayout, classBitCount, classPieces, smallSpans]
  rw [List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

/-- **A base at a plan**: the plan's vector of the padding records, with no equation. -/
private noncomputable def paddingBase (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    SplitBase where
  bundle := Interactive.OracleBundle.of (ConfiguredBits 0) (configuredBitsInterface 0)
  system :=
    { logRecords := 0
      logBits := (planLayout capacities widenMask).logBits
      equationCount := 1
      equationCount_pos := Nat.one_pos
      form := fun _ _ _ => ⟨0, fun _ => 0⟩
      logBound := 1
      residual_lt := fun _ _ _ => by simp [AffineForm.eval] }
  bitsOf _ := (planLayout capacities widenMask).logicalVector
    (planRecords capacities (fun _ => 0) fun cls _ => cls.padding)

/-- Every plan has a base at it, with no live record. -/
example (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (paddingBase capacities widenMask).AtPlan capacities (fun _ => 0) widenMask :=
  ⟨rfl, fun _ => ⟨_, recordsFitWidth _ _ fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ => rfl⟩⟩

/-- The small plan has no M slot, so every region covers its M slots. -/
example {base : SplitBase} (region : Finset base.Index) :
    base.CoversPlanMSlots region smallCapacities 0 := by
  intro slot _ op hc
  simp only [planLayout, smallSpans, List.find?_cons, List.find?_nil] at hc
  split at hc <;> simp at hc

end BinaryJoltQed.Piop.Integer
