import BinaryJoltQed.Piop.Integer.Proofs.Bigint.XbigintSources

/-!
# The split identity of the joint M and Xbigint front

At a shape with both M-extension and Xbigint records the front runs over the classes of both, the
M classes first (`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-86`,
`original_sizes`). The M classes read one region of the shared logical vector and the Xbigint
classes another. The joint split identity follows from the identity of the M classes on their
region, the cover of the Xbigint region, the two regions being disjoint, and public padding
outside both; the same holds for each physical read of the joint front.

## Main statements

* `XbigintLayout.joint_splitSumEq`: the split identity of the joint front.
* `XbigintLayout.jointMode_totalEq`: the identity of each leaf mode of the joint front.
-/

namespace BinaryJoltQed.Piop.Integer

namespace XbigintLayout

variable {base : SplitBase} (layout : XbigintLayout base.system.logBits)
  {mPart : SplitPart base} {mRegion xRegion : Finset base.Index} {pad : base.Index → Bool}

/-- **The split identity of the joint front** (`SplitSources.SplitSumEq`). The M classes satisfy
their identity on `mRegion`, the Xbigint classes read each bit of `xRegion` once and no other
bit, the two regions are disjoint, and the logical bits outside both are public padding. -/
theorem joint_splitSumEq (disjoint : Disjoint mRegion xRegion)
    (mEq : mPart.RegionEq base.bitEntry mPart.honestSplit mRegion) (covers : layout.Covers xRegion)
    (padded : base.Padded (mRegion ∪ xRegion) pad base.bitEntry) :
    (layout.jointSources mPart (mRegion ∪ xRegion) pad).SplitSumEq :=
  (mPart.append layout.part).close_splitSumEq
    (mPart.regionEq_append disjoint mEq (layout.part_regionEq covers base.bitEntry)) padded

/-- **The identity of each leaf mode of the joint front** (`LeafMode.TotalEq`). For the Boolean
mode it is `joint_splitSumEq`. For a physical read through committed cells, the M classes' chosen
values satisfy their identity through the cells on `mRegion`, the Xbigint classes read the same
cells, and the cells outside both regions are the public padding. -/
theorem jointMode_totalEq (disjoint : Disjoint mRegion xRegion) (covers : layout.Covers xRegion)
    {read : Option (base.Entries × mPart.Values)}
    (mEq : mPart.RegionEq (mPart.choiceEntry read) (mPart.choiceValues read) mRegion)
    (padded : base.Padded (mRegion ∪ xRegion) pad (mPart.choiceEntry read)) :
    (layout.jointMode mPart (mRegion ∪ xRegion) pad read).TotalEq := by
  cases read with
  | none => exact layout.joint_splitSumEq disjoint mEq covers padded
  | some choice =>
    exact (mPart.append layout.part).closeRead_totalEq
      (mPart.regionEq_append disjoint mEq (layout.part_regionEq covers choice.1)) padded

end XbigintLayout

end BinaryJoltQed.Piop.Integer
