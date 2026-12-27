import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.MSpans

/-!
# The M leaves of a joint plan

The joint front reads the M classes through M leaves (`JointMLeaves`): an M layout, the place
of its positions in the joint logical vector, and the projection of the joint configured table
onto the M records. This file builds them for a plan. The M layout is the plan's M-only layout
(`planMLayout`), built with the plan's widen mask. A position goes to the joint position of the
same logical bit of the same class rank (`planMPlace`). The M records are those that give the
base's bits as the plan's vector (`SplitBase.AtPlan`). The M leaves then sit at the plan's M
slots and cover them.

Rust compiles the M rectangles of the joint layout in place
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64`, `original_sizes`). The
M-only layout is a device of the proof: each M class value is a sum over the class's logical
bits, which the match carries one to one onto the joint positions.

## Main definitions

* `SplitBase.AtPlan.live`: live records that give the base's bits as the plan's vector.
* `planMLeaves`: the M leaves of a plan.

## Main statements

* `planMLayout_logicalVector_place`: the joint bit at the place of an M position is the M
  records' bit there.
* `planMLeaves_atPlanMSlots`: the M leaves sit at the plan's M slots.
* `planMLeaves_coversPlanMSlots`: the M leaves cover the plan's M slots.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode MLayout)

/-- The M-only layout as a class layout is the M-only plan's layout. -/
theorem planMLayout_toClassLayout (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ) :
    (planMLayout capacities counts widenMask).toClassLayout =
      planLayout (mCapacities (planMCapacities capacities)) widenMask := by
  unfold planMLayout
  exact (planLayout_mCapacities _ _ widenMask).symm

/-- **A class layout's honest vector at a placed position** is the bit of the slot's record. -/
theorem ClassLayout.logicalVector_eq_recordBit {layout : ClassLayout}
    (apart : layout.PlacesBitsApart) (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record)
    {slot : ℕ} (hs : slot < 2 ^ layout.logSlots) {cls : CatalogueClass}
    (hc : layout.slotClass slot = some cls) {bit : ℕ} {position : Fin (2 ^ layout.logBits)}
    (hp : layout.bitPosition slot bit = some position.val) :
    layout.logicalVector records position = cls.recordBit (records slot cls) bit := by
  classical
  simp only [ClassLayout.logicalVector]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨slot', hs', bit', pos', set⟩
    obtain ⟨rfl, rfl⟩ := apart.apart hs hs' hp pos'
    simpa [ClassLayout.slotBit, hc] using set
  · exact fun set => ⟨slot, hs, bit, hp, by simpa [ClassLayout.slotBit, hc] using set⟩

/-- **A placed M layout's vector at a placed position** is the bit of the slot's record there,
padding columns of a widened class included. -/
theorem Records.MLayout.Placed.logicalVector_eq_slotBit {l : MLayout} (ha : l.Placed)
    (live : MOpcode → ℕ → Records.MRecord) {slot bit : ℕ} (hs : slot < 2 ^ l.logSlots)
    {position : Fin (2 ^ l.logBits)} (hp : l.bitPosition slot bit = some position.val) :
    l.logicalVector live position = l.slotBit live slot bit := by
  classical
  simp only [MLayout.logicalVector]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨slot', -, bit', pos', set⟩
    obtain ⟨rfl, rfl⟩ := Records.LayoutProof.position_injective ha hp pos'
    exact set
  · exact fun set => ⟨slot, hs, bit, hp, set⟩

namespace SplitBase.AtPlan

variable {base : SplitBase} {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
  (h : base.AtPlan capacities counts widenMask)

/-- **Live records of a committed datum** that give the base's bits as the plan's vector. -/
noncomputable def live (data : base.bundle.Data) : (cls : CatalogueClass) → ℕ → cls.Record :=
  (h.snd data).choose

/-- The base's bits are the plan's vector of `live`. -/
theorem bitsOf_eq (data : base.bundle.Data) (index : base.Index) :
    base.bitsOf data index = (planLayout capacities widenMask).logicalVector
      (planRecords capacities counts (h.live data)) (Fin.cast (congrArg (2 ^ ·) h.fst) index) :=
  (h.snd data).choose_spec.2 index

end SplitBase.AtPlan

variable {base : SplitBase} {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
  (h : base.AtPlan capacities counts widenMask) (fits : ∀ op, capacities (.m op) < 2 ^ 32)
  (present : ∃ op, capacities (.m op) ≠ 0) {logRows : ℕ}
  (view : base.bundle.Data ≃ ConfiguredBits logRows)

/-- **The M sources of a joint plan**: the plan's M-only layout with the plan's widen mask,
placed when some M capacity is positive and every M capacity fits in 32 bits, with the M records
among the live records that give the base's bits, read through `view`. -/
noncomputable def planMSources : LeafSources where
  layout := planMLayout capacities counts widenMask
  placed := planMLayout_placed counts widenMask fits present
  bounded := (planMLayout_placed counts widenMask fits present).residualBounded
  logRows := logRows
  records := fun table op rank => h.live (view.symm table) (.m op) rank

/-- A placed position of the M-only layout matches its joint place. -/
theorem planMSources_placed_match {index : ℕ}
    (hp : (planMSources h fits present view).Placed index) :
    RankPositionsMatch capacities widenMask index (planMPlace capacities widenMask index) := by
  obtain ⟨slot, -, bit, hpos⟩ := hp
  have hK : (planLayout (mCapacities (planMCapacities capacities)) widenMask).bitPosition slot
      bit = some index := by
    rw [← planMLayout_toClassLayout capacities counts widenMask]
    exact hpos
  obtain ⟨x, hx⟩ := exists_rankPositionsMatch widenMask hK
  rwa [planMPlace_eq hx]

/-- **The joint place of an M position** of a plan, in the base's logical vector. -/
noncomputable def planMPlaceIndex (index : ℕ) : base.Index :=
  Fin.cast (congrArg (2 ^ ·) h.fst.symm)
    ⟨planMPlace capacities widenMask index, planMPlace_lt _ _ _⟩

include fits present in
/-- **The joint bit at the place of a matched M position is the M records' bit there.** -/
theorem planMLayout_logicalVector_place (joint : base.bundle.Data) {index : ℕ}
    (hmatch : RankPositionsMatch capacities widenMask index (planMPlace capacities widenMask index))
    (hlt : index < 2 ^ (planMLayout capacities counts widenMask).logBits) :
    base.bitsOf joint (planMPlaceIndex h index) =
      (planMLayout capacities counts widenMask).logicalVector
        (fun op rank => h.live joint (.m op) rank : MOpcode → ℕ → Records.MRecord)
        ⟨index, hlt⟩ := by
  obtain ⟨cls, rank, bit, hmpos, hjpos⟩ := hmatch
  obtain ⟨mslot, hmslot, hmb⟩ := Option.bind_eq_some_iff.1 hmpos
  obtain ⟨jslot, hjslot, hjb⟩ := Option.bind_eq_some_iff.1 hjpos
  obtain ⟨mspan, hmspan, rfl, hmholds, hmrank, hmlt, -⟩ := planRankSlot_spec widenMask hmslot
  obtain ⟨jspan, hjspan, hjcls, hjholds, hjrank, hjlt, hjc⟩ :=
    planRankSlot_spec widenMask hjslot
  obtain ⟨op, hop⟩ := exists_m_of_mem_classSpans hmspan
  have placed := planMLayout_placed counts widenMask fits present
  have hrec := planMLayout_slotRecord placed hmspan hop hmholds
  rw [← hmrank] at hrec
  rw [← planMLayout_toClassLayout capacities counts widenMask] at hmlt hmb
  have hm := placed.logicalVector_eq_slotBit (fun op rank => h.live joint (.m op) rank) hmlt
    (position := ⟨index, hlt⟩) hmb
  simp only [Records.MLayout.slotBit, hrec] at hm
  rw [hm, h.bitsOf_eq, ClassLayout.logicalVector_eq_recordBit (planLayout_placesBitsApart _ _) _
    hjlt hjc hjb, hop]
  obtain ⟨lo, hi⟩ := of_decide_eq_true hjholds
  have cap := rank_lt_of_mem_classSpans hjspan (rank := rank) (by omega)
  rw [hjcls, hop] at cap
  simp only [planRecords, classSpans_find_eq hjspan hjholds, ← hjrank,
    CatalogueClass.recordAtRank, CatalogueClass.padding, CatalogueClass.recordBit,
    Records.recordAt, planMLayout_counts, planMCounts, lt_min_iff, cap, and_true]
  rfl

/-- **The joint bit at the place of a placed M position is the M records' bit there.** -/
theorem planMSources_bits (joint : base.bundle.Data)
    (index : Fin (2 ^ (planMSources h fits present view).layout.logBits))
    (hp : (planMSources h fits present view).Placed index.val) :
    base.bitsOf joint (planMPlaceIndex h index.val) =
      (planMSources h fits present view).bitsOf (view joint) index := by
  have e := planMLayout_logicalVector_place h fits present joint
    (planMSources_placed_match h fits present view hp) index.isLt
  change _ = (planMLayout capacities counts widenMask).logicalVector
    (fun op rank => h.live (view.symm (view joint)) (.m op) rank) index
  rw [Equiv.symm_apply_apply]
  exact e

/-- **The M leaves of a joint plan.** The M layout is the plan's M-only layout with the plan's
widen mask, placed when some M capacity is positive and every M capacity fits in 32 bits. Its
records are the M records among the live records that give the base's bits, read through `view`,
which identifies the base's committed data with the configured table. A position goes to the
joint position of the same logical bit of the same class rank.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64` (`original_sizes`) -/
noncomputable def planMLeaves : JointMLeaves base where
  sources := planMSources h fits present view
  place index := planMPlaceIndex h index.val
  injOn index index' hp hp' he := by
    have e : planMPlace capacities widenMask index.val =
        planMPlace capacities widenMask index'.val := congrArg Fin.val he
    refine Fin.ext ((planMSources_placed_match h fits present view hp).injective ?_)
    rw [e]
    exact planMSources_placed_match h fits present view hp'
  data := view
  bits := planMSources_bits h fits present view

/-- **The M leaves of a plan sit at its M slots**: every position of their region is the place
of a logical bit of a slot that the plan gives an M class. -/
theorem planMLeaves_atPlanMSlots :
    ∀ index ∈ (planMLeaves h fits present view).region,
      ∃ slot < 2 ^ (planLayout capacities widenMask).logSlots, ∃ op bit,
        (planLayout capacities widenMask).slotClass slot = some (.m op) ∧
          (planLayout capacities widenMask).bitPosition slot bit = some index.val := by
  classical
  intro index hindex
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hindex
  obtain ⟨cls, rank, bit, hmpos, hjpos⟩ :=
    planMSources_placed_match (widenMask := widenMask) h fits present view
      (Finset.mem_filter.1 hi).2
  obtain ⟨mslot, hmslot, -⟩ := Option.bind_eq_some_iff.1 hmpos
  obtain ⟨jslot, hjslot, hjb⟩ := Option.bind_eq_some_iff.1 hjpos
  obtain ⟨mspan, hmspan, rfl, -⟩ := planRankSlot_spec 0 hmslot
  obtain ⟨op, hop⟩ := exists_m_of_mem_classSpans hmspan
  obtain ⟨-, -, -, -, -, hjlt, hjc⟩ := planRankSlot_spec widenMask hjslot
  exact ⟨jslot, hjlt, op, bit, hop ▸ hjc, hjb⟩

/-- **The M leaves of a plan cover its M slots**: the place of every logical bit below the class
width of every M slot of the plan is in their region. -/
theorem planMLeaves_coversPlanMSlots :
    base.CoversPlanMSlots (planMLeaves h fits present view).region capacities widenMask := by
  classical
  intro slot _ op hc bit _ index hp
  obtain ⟨mslot, hmlt, i, hilt, hmb, hmatch⟩ := exists_rankPositionsMatch_of_joint hc hp
  rw [← planMLayout_toClassLayout capacities counts widenMask] at hmlt hilt hmb
  refine Finset.mem_image.2 ⟨⟨i, hilt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    mslot, hmlt, bit, hmb⟩, Fin.ext (planMPlace_eq hmatch)⟩

end BinaryJoltQed.Piop.Integer
