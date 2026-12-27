import BinaryJoltQed.Piop.Integer.Exponent.Defs.SplitParts

/-!
# The split identity from the identities of the parts

A group of classes that satisfies its region identity, over a base whose bits outside the region
are public padding, closes into split sources with the split identity, and its physical reads
with the total identity. Two groups on disjoint regions satisfy the identity on the union.

## Main statements

* `SplitPart.regionEq_append`: the region identity of two groups on disjoint regions.
* `SplitPart.close_splitSumEq`: the split identity of a closed group.
* `SplitPart.closeRead_totalEq`, `SplitPart.closeMode_totalEq`: the identity of every leaf mode
  of a closed group.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

namespace SplitPart

variable {base : SplitBase} (part : SplitPart base)

/-- **Two groups on disjoint regions satisfy the identity on the union**, read through one table
of entries. -/
theorem regionEq_append {other : SplitPart base} {entry : base.Entries} {values : part.Values}
    {others : other.Values} {region otherRegion : Finset base.Index}
    (disjoint : Disjoint region otherRegion) (own : part.RegionEq entry values region)
    (theirs : other.RegionEq entry others otherRegion) :
    (part.append other).RegionEq entry (part.appendValues values others)
      (region ∪ otherRegion) := by
  intro data weight
  change ∑ i : Fin (part.classCount + other.classCount),
      Fin.append (values data weight) (others data weight) i = _ +
    (part.constant weight + other.constant weight)
  rw [Fin.sum_univ_add, Finset.sum_union disjoint]
  simp only [Fin.append_left, Fin.append_right]
  rw [own data weight, theirs data weight]
  ring

variable {region : Finset base.Index} {pad : base.Index → Bool}

/-- The region identity and the public padding give the identity on the whole vector, with the
closed group's dummy contribution. -/
theorem sum_eq_of_regionEq {entry : base.Entries} {values : part.Values}
    (own : part.RegionEq entry values region) (padded : base.Padded region pad entry)
    (data : base.bundle.Data) (weight : base.Weight) :
    ∑ i, values data weight i =
      (∑ index, weight index * entry data index) + (part.close region pad).constant weight := by
  have hpad : ∑ index ∈ regionᶜ, weight index * entry data index =
      base.padding region pad weight :=
    Finset.sum_congr rfl fun index h => by rw [padded data index (Finset.mem_compl.1 h)]
  rw [own data weight, ← Finset.sum_add_sum_compl region, hpad]
  change _ = _ + (part.constant weight - base.padding region pad weight)
  ring

/-- **The split identity of a closed group** from its region identity on the Boolean bits and
the public padding. -/
theorem close_splitSumEq (own : part.RegionEq base.bitEntry part.honestSplit region)
    (padded : base.Padded region pad base.bitEntry) : (part.close region pad).SplitSumEq :=
  part.sum_eq_of_regionEq own padded

/-- **The total identity of a physical read of a closed group** from the region identity of its
values through its entries, and entries that are the public padding outside the region. -/
theorem closeRead_totalEq {entry : base.Entries} {values : part.Values}
    (own : part.RegionEq entry values region) (padded : base.Padded region pad entry) :
    (part.closeRead region pad entry values).TotalEq := by
  intro data weight
  have entry_eq : ∀ index : base.Index,
      (part.closeRead region pad entry values).entry data index = entry data index :=
    fun index => dite_eq_left index.isLt
  simp only [entry_eq]
  exact part.sum_eq_of_regionEq own padded data weight

/-- **The identity of a leaf mode of a closed group** from the region identity of the chosen
values through the chosen entries, and entries that are the public padding outside the region. -/
theorem closeMode_totalEq {choice : Option (base.Entries × part.Values)}
    (own : part.RegionEq (part.choiceEntry choice) (part.choiceValues choice) region)
    (padded : base.Padded region pad (part.choiceEntry choice)) :
    (part.closeMode region pad choice).TotalEq := by
  cases choice with
  | none => exact part.close_splitSumEq own padded
  | some choice => exact part.closeRead_totalEq own padded

end SplitPart

end BinaryJoltQed.Piop.Integer
