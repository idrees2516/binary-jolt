import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Model
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.JointSources

/-!
# The M leaves of a joint layout

A layout with both M-extension and Xbigint records has one logical vector. The M blocks place
their records' logical bits at the positions of their rectangles
(`crates/binary-jolt-verifier/src/bitz/piop/weight/mod.rs::coefficient_at`), and the M classes
come first in split order (`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64`,
`original_sizes`). This file states the M classes of an M layout as a group of classes on the
positions their layout places (`SplitPart`), and proves the group's region identity from the M
model: the compiled identity on Boolean bits (`compiledSourceSum_eq`) and the physical identity of
an advice placement (`ExponentModel.leafMode_total`). No M bit and no advice entry sits off a
placed position, so the M identity on the whole M vector is its identity on the placed region.

## Main definitions

* `LeafSources.Placed`: the logical positions at which the M layout places some bit.
* `JointMLeaves`: the M layout inside a joint logical vector, and its data projection.
* `JointMLeaves.part`, `JointMLeaves.region`: the M classes as a group, and their region.
* `JointMLeaves.choice`: the M classes' reading for a leaf mode of the joint front.

## Main statements

* `JointMLeaves.regionEq_bits`, `JointMLeaves.regionEq_advice`: the M group's region identity.
* `JointMLeaves.joint_splitSumEq`, `JointMLeaves.jointMode_totalEq`: the identities of the joint
  M and Xbigint front with no premise about the M classes.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

namespace LeafSources

variable (sources : LeafSources)

/-- **A placed logical position** of the M layout: some logical bit of some slot sits there.
`crates/binary-jolt-verifier/src/bitz/piop/weight/mod.rs::coefficient_at` -/
def Placed (position : ℕ) : Prop :=
  ∃ slot < 2 ^ sources.layout.logSlots, ∃ bit,
    sources.layout.bitPosition slot bit = some position

variable {sources}

/-- The logical vector of the M records is zero off the placed positions. -/
theorem bitsOf_eq_false (data : sources.bundle.Data) {index : Fin (2 ^ sources.layout.logBits)}
    (h : ¬ sources.Placed index.val) : sources.bitsOf data index = false := by
  unfold LeafSources.bitsOf Records.MLayout.logicalVector
  exact decide_eq_false_iff_not.2 fun ⟨slot, hs, bit, hp, _⟩ => h ⟨slot, hs, bit, hp⟩

section Vanishing

variable {weight : Fin (2 ^ sources.layout.logBits) → ConcreteBF128Ghash}
  (hw : ∀ position : Fin (2 ^ sources.layout.logBits), sources.Placed position.val →
    weight position = 0)
include hw

private theorem slotWeight_eq_zero {slot : ℕ} (hs : slot < 2 ^ sources.layout.logSlots)
    (bit : ℕ) : sources.slotWeight weight slot bit = 0 := by
  cases hp : sources.layout.bitPosition slot bit with
  | none => simp only [slotWeight, hp]
  | some position =>
    simp only [slotWeight, hp, pointAt]
    split_ifs with h
    · exact hw ⟨position, h⟩ ⟨slot, hs, bit, hp⟩
    · rfl

private theorem sourceWeight_eq_zero (piece : PieceClass) (record bit : ℕ) :
    sources.sourceWeight weight piece record bit = 0 := by
  unfold sourceWeight
  split_ifs
  · refine Finset.sum_eq_zero fun slot hslot => ?_
    split_ifs
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨entry, _, rfl⟩ := List.mem_map.1 hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨coordinate, _, rfl⟩ := List.mem_map.1 hy
      split_ifs
      · exact slotWeight_eq_zero hw (Finset.mem_range.1 hslot) _
      · rfl
    · rfl
  · rfl

private theorem constant_eq_zero : sources.constant weight = 0 := by
  unfold constant
  refine Finset.sum_eq_zero fun slot hslot => ?_
  split
  · rfl
  · split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun bit _ => by
        rw [slotWeight_eq_zero hw (Finset.mem_range.1 hslot), zero_mul]

private theorem honestSplit_eq_zero (data : sources.bundle.Data)
    (index : Fin sources.classes.length) : sources.honestSplit data weight index = 0 := by
  unfold honestSplit sourceSum
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    rw [sourceWeight_eq_zero hw, zero_mul]

end Vanishing

/-- **The advice placement's entry is zero off the placed positions**: the unit weight of such a
position vanishes on every placed bit, so every compiled class weight and the dummy contribution
vanish. -/
theorem logicalEntry_eq_zero (placement : AdvicePlacement sources) (data : sources.bundle.Data)
    {index : ℕ} (h : ¬ sources.Placed index) : placement.logicalEntry data index = 0 := by
  have hw : ∀ position : Fin (2 ^ sources.layout.logBits), sources.Placed position.val →
      (if position.val = index then (1 : ConcreteBF128Ghash) else 0) = 0 :=
    fun position hp => by
      split_ifs with he
      · exact absurd (he ▸ hp) h
      · rfl
  unfold AdvicePlacement.logicalEntry
  dsimp only
  rw [constant_eq_zero hw, _root_.zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  · unfold AdvicePlacement.endpointValue Bridge.virtualClaim OriginalClaim.endpointWeight
      OriginalClaim.onTiles
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [List.sum_eq_zero, zero_mul]
    intro x hx
    obtain ⟨tile, _, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact sourceWeight_eq_zero hw _ _ _
    · rfl
  · exact honestSplit_eq_zero hw data k

end LeafSources

/-- **The M leaves of a joint layout**: an M layout whose logical vector sits inside the joint
logical vector along `place`, one to one on the positions it places, and the projection `data` of
the joint configured data onto the M layout's configured table. At every position the M layout
places, the joint logical bit is the M records' logical bit. In Rust the M blocks and the Xbigint
blocks are blocks of one layout and share its logical vector.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout`,
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64` (`original_sizes`) -/
structure JointMLeaves (base : SplitBase) where
  /-- The M layout and its record projection. -/
  sources : LeafSources
  /-- The place of each M logical position in the joint logical vector. -/
  place : Fin (2 ^ sources.layout.logBits) → base.Index
  /-- Distinct placed M positions have distinct joint places. -/
  injOn : ∀ index index', sources.Placed index.val → sources.Placed index'.val →
    place index = place index' → index = index'
  /-- The M layout's configured table in the joint configured data. -/
  data : base.bundle.Data → sources.bundle.Data
  /-- The joint logical bit at a placed M position is the M records' logical bit. -/
  bits : ∀ joint index, sources.Placed index.val →
    base.bitsOf joint (place index) = sources.bitsOf (data joint) index

namespace JointMLeaves

variable {base : SplitBase} (m : JointMLeaves base)

/-- A joint logical weight read on the M logical vector. -/
def weight (w : base.Weight) : Fin (2 ^ m.sources.layout.logBits) → ConcreteBF128Ghash :=
  fun index => w (m.place index)

open Classical in
/-- **The region of the M classes**: the joint places of the positions the M layout places. -/
noncomputable def region : Finset base.Index :=
  (Finset.univ.filter fun index : Fin (2 ^ m.sources.layout.logBits) =>
    m.sources.Placed index.val).image m.place

/-- **The M classes as a group of the joint layout**: the M classes in their first-use order,
the M dummy contribution, and the honest M values, all under the joint weight read on the M
logical vector. -/
noncomputable def part : SplitPart base where
  classCount := m.sources.classes.length
  constant w := m.sources.constant (m.weight w)
  honestSplit joint w := m.sources.honestSplit (m.data joint) (m.weight w)

/-- An identity of the M values on the whole M vector, with entries that vanish off the placed
positions and agree with the joint entries on them, is the M group's region identity. -/
theorem regionEq_of_total {entry : base.Entries} {values : m.part.Values}
    (reading : base.bundle.Data → Fin (2 ^ m.sources.layout.logBits) → ConcreteBF128Ghash)
    (total : ∀ joint w, ∑ k, values joint w k =
      (∑ index, m.weight w index * reading joint index) + m.part.constant w)
    (outside : ∀ joint index, ¬ m.sources.Placed index.val → reading joint index = 0)
    (inside : ∀ joint index, m.sources.Placed index.val →
      entry joint (m.place index) = reading joint index) :
    m.part.RegionEq entry values m.region := by
  classical
  intro joint w
  rw [total joint w, region, Finset.sum_image ?inj, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun index _ => ?_
  split_ifs with h
  · rw [inside joint index h]
    rfl
  · rw [outside joint index h, mul_zero]
  case inj =>
    intro x hx y hy
    exact m.injOn x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2

/-- **The M group's region identity on the Boolean bits**, from `compiledSourceSum_eq`. -/
theorem regionEq_bits : m.part.RegionEq base.bitEntry m.part.honestSplit m.region :=
  m.regionEq_of_total (fun joint index => bitValue (m.sources.bitsOf (m.data joint) index))
    (fun joint w => compiledSourceSum_eq m.sources (m.data joint) (m.weight w))
    (fun _ _ h => by rw [LeafSources.bitsOf_eq_false _ h]; rfl)
    (fun joint index h => congrArg bitValue (m.bits joint index h))

/-- The M classes' values under an advice placement: its physical read on the projected data. -/
def advice (placement : AdvicePlacement m.sources) : m.part.Values :=
  fun joint w k => placement.toPhysicalRead.value (m.data joint) (m.weight w) k

/-- **The joint cells read the advice placement's entries** on the positions the M layout
places: the committed cell at the joint place of a placed M bit is the placement's entry there.
`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims` -/
def Reads (placement : AdvicePlacement m.sources) (entry : base.Entries) : Prop :=
  ∀ joint index, m.sources.Placed index.val →
    entry joint (m.place index) = placement.logicalEntry (m.data joint) index.val

/-- **The M group's region identity under an advice placement**, through joint cells that read
the placement's entries, from the physical identity `ExponentModel.leafMode_total`. -/
theorem regionEq_advice {placement : AdvicePlacement m.sources} {entry : base.Entries}
    (reads : m.Reads placement entry) : m.part.RegionEq entry (m.advice placement) m.region :=
  m.regionEq_of_total (fun joint index => placement.logicalEntry (m.data joint) index.val)
    (fun joint w => ExponentModel.leafMode_total m.sources (some placement) (m.data joint)
      (m.weight w))
    (fun _ _ h => LeafSources.logicalEntry_eq_zero placement _ h) reads

/-- **The M classes' reading for a leaf mode of the joint front**: none for the Boolean bits, or
the joint cells with the M values of an advice placement. -/
def choice : Option (AdvicePlacement m.sources × base.Entries) →
    Option (base.Entries × m.part.Values)
  | none => none
  | some (placement, entry) => some (entry, m.advice placement)

variable {xRegion : Finset base.Index} {pad : base.Index → Bool}
  (layout : XbigintLayout base.system.logBits)

/-- **The split identity of the joint M and Xbigint front** (`SplitSources.SplitSumEq`), with no
premise about the M classes: the M region and the Xbigint region are disjoint, the Xbigint
classes read each bit of their region once, and the logical bits outside both are public. -/
theorem joint_splitSumEq (disjoint : Disjoint m.region xRegion) (covers : layout.Covers xRegion)
    (padded : base.Padded (m.region ∪ xRegion) pad base.bitEntry) :
    (layout.jointSources m.part (m.region ∪ xRegion) pad).SplitSumEq :=
  layout.joint_splitSumEq disjoint m.regionEq_bits covers padded

/-- **The identity of each leaf mode of the joint M and Xbigint front** (`LeafMode.TotalEq`),
with no premise about the M classes. For the Boolean mode it is `joint_splitSumEq`. Under an
advice placement, the joint cells read the placement's entries on the M region (`Reads`) and the
public padding outside both regions. -/
theorem jointMode_totalEq (disjoint : Disjoint m.region xRegion) (covers : layout.Covers xRegion)
    {advice : Option (AdvicePlacement m.sources × base.Entries)}
    (reads : ∀ placement entry, advice = some (placement, entry) → m.Reads placement entry)
    (padded : base.Padded (m.region ∪ xRegion) pad (m.part.choiceEntry (m.choice advice))) :
    (layout.jointMode m.part (m.region ∪ xRegion) pad (m.choice advice)).TotalEq := by
  cases advice with
  | none => exact layout.jointMode_totalEq disjoint covers m.regionEq_bits padded
  | some choice =>
    obtain ⟨placement, entry⟩ := choice
    exact layout.jointMode_totalEq disjoint covers
      (m.regionEq_advice (reads placement entry rfl)) padded

end JointMLeaves

end BinaryJoltQed.Piop.Integer
