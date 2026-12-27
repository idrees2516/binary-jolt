import BinaryJoltQed.Piop.Integer.Exponent.Defs.XbigintSources
import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Parts

/-!
# The split identity of the Xbigint front

A class's pairing with a functional on the logical vector is linear in the functional, so it is
the functional's sum against the class's reads of each logical bit. When the classes read each
bit of a region once and no other bit (`XbigintLayout.Covers`), the classes' values through any
table of entries sum to the weighted entries on the region. With public padding outside the
region this is the split identity of the Xbigint front and the total identity of each of its
leaf modes.

## Main statements

* `XbigintLayout.classSum_linear`: a class's pairing is linear in the functional.
* `XbigintLayout.part_regionEq`: the Xbigint group's region identity through any entries.
* `XbigintLayout.splitSumEq`: the split identity of the Xbigint front.
* `XbigintLayout.leafMode_totalEq`: the identity of each leaf mode of the Xbigint front.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

namespace XbigintLayout

section Linear

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- The functional that reads one logical bit. -/
private abbrev single (index : Fin (2 ^ logBits)) : Fin (2 ^ logBits) → ConcreteBF128Ghash :=
  fun position => if position = index then 1 else 0

private theorem pick_linear (f : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (place : Option (Fin (2 ^ logBits))) :
    pick f place = ∑ index, f index * pick (single index) place := by
  cases place with
  | none => simp only [pick, mul_zero, Finset.sum_const_zero]
  | some position =>
    simp only [pick, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem chunk_linear (f : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (ordinal first width : ℕ) :
    layout.chunk f ordinal first width =
      ∑ index, f index * layout.chunk (single index) ordinal first width := by
  unfold chunk
  simp only [pick_linear f, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **A class's pairing is linear in the functional**: it is the functional's sum against the
class's reads of each logical bit. -/
theorem classSum_linear (f : Fin (2 ^ logBits) → ConcreteBF128Ghash) (cls : XbigintLeafClass) :
    layout.classSum f cls = ∑ index, f index * layout.classSum (single index) cls := by
  cases cls with
  | advice ordinal firstBit bits => exact layout.chunk_linear f ordinal firstBit bits.width
  | native ordinal side =>
    simp only [classSum]
    induction layout.offsets ordinal side with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]
    | cons k rest ih =>
      rw [List.map_cons, List.sum_cons, ih, layout.chunk_linear f ordinal (64 * k) 64]
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]

end Linear

variable {base : SplitBase} (layout : XbigintLayout base.system.logBits)
  {region : Finset base.Index} {pad : base.Index → Bool}

/-- **The Xbigint group's region identity**: if the classes read each bit of the region once and
no other bit, their values through any table of entries sum to the weighted entries on the
region. -/
theorem part_regionEq (covers : layout.Covers region) (entry : base.Entries) :
    layout.part.RegionEq entry (layout.readValues entry) region := by
  intro data weight
  change ∑ i, layout.classSum (fun index => weight index * entry data index)
      (layout.classes.get i) = _ + 0
  simp only [layout.classSum_linear (fun index => weight index * entry data index)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, add_zero]
  calc _ = ∑ index, weight index * entry data index * (if index ∈ region then 1 else 0) :=
        Finset.sum_congr rfl fun index _ => congrArg _ (covers index)
    _ = _ := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The split identity of the Xbigint front** (`SplitSources.SplitSumEq`), from the cover of
the region and the public padding of the logical bits outside it. -/
theorem splitSumEq (covers : layout.Covers region)
    (padded : base.Padded region pad base.bitEntry) :
    (layout.toSplitSources region pad).SplitSumEq :=
  layout.part.close_splitSumEq (layout.part_regionEq covers base.bitEntry) padded

/-- **The identity of each leaf mode of the Xbigint front** (`LeafMode.TotalEq`): the Boolean
bits, or the committed cells `entry` read at every logical bit, given the cover of the region and
entries that are the public padding outside it. -/
theorem leafMode_totalEq (covers : layout.Covers region) {entry? : Option base.Entries}
    (padded : base.Padded region pad (entry?.getD base.bitEntry)) :
    (layout.leafMode region pad entry?).TotalEq := by
  cases entry? with
  | none => exact layout.part.closeMode_totalEq (layout.part_regionEq covers _) padded
  | some entry => exact layout.part.closeMode_totalEq (layout.part_regionEq covers entry) padded

end XbigintLayout

end BinaryJoltQed.Piop.Integer
