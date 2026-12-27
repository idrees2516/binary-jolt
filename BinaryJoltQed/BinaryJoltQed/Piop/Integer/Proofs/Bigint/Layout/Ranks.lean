import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Records

/-!
# The first rank of each span of the Xbigint plan

Rust's verifier starts each block at a rank: the number of slots of the class's earlier blocks.
The plan's span records its own first rank, from the dyadic split of the class's capacity. This
file proves that the two agree.

The spans are sorted by decreasing height, then class number, then first rank. Within one class
the heights are distinct. So the sort keeps the class's spans in the order of the dyadic split.
In that order, each span starts where the earlier ones end.

## Main statements

* `classRanks_filter_sorted`: the sorted spans of one class are its dyadic split.
* `dyadicRanges_first_eq_sum`: each range of a dyadic split starts after the earlier ones.
* `spanRanksFollowCapacity`: `SpanRanksFollowCapacity` holds for every capacity.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (dyadicRanges dyadicExponents dyadicStart)

/-- **The rank of a span**: its class, first rank and height exponent, without its slots. -/
def ClassSpan.rank (span : ClassSpan) : CatalogueClass × ℕ × ℕ :=
  (span.cls, span.firstRank, span.logHeight)

/-- The plan's spans are the sorted ranks, placed from slot zero. -/
theorem classSpans_eq (capacities : CatalogueClass → ℕ) :
    classSpans capacities = placeSpans 0 ((classRanks capacities).mergeSort classRankBefore) := rfl

/-- **Placement keeps the ranks.** It only adds the slot bases. -/
theorem placeSpans_map_rank : ∀ (base : ℕ) (ranks : List (CatalogueClass × ℕ × ℕ)),
    (placeSpans base ranks).map ClassSpan.rank = ranks
  | _, [] => rfl
  | base, (cls, first, log) :: rest => by
    simp only [placeSpans, List.map_cons, placeSpans_map_rank (base + 2 ^ log) rest]
    rfl

/-- **The sorted ranks are in Rust's order.** -/
theorem pairwise_sortedRanks (ranks : List (CatalogueClass × ℕ × ℕ)) :
    (ranks.mergeSort classRankBefore).Pairwise fun a b => classRankBefore a b = true :=
  List.pairwise_mergeSort
    (fun a b c hab hbc => by
      simp only [classRankBefore, decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [classRankBefore, Bool.or_eq_true, decide_eq_true_eq]
      omega)
    ranks

/-- The exponents of a dyadic split strictly decrease. -/
theorem dyadicExponents_pairwise (n : ℕ) : (dyadicExponents n).Pairwise fun a b => b < a := by
  rw [dyadicExponents, List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

/-- The Xbigint catalogue lists each class once. -/
theorem xbigintCatalogue_nodup : BitzVersion.xbigint.catalogue.Nodup := by decide

/-- **The ranks of one class**, before the sort, are its dyadic split. -/
theorem classRanks_filter (capacities : CatalogueClass → ℕ) {cls : CatalogueClass}
    (hmem : cls ∈ BitzVersion.xbigint.catalogue) :
    (classRanks capacities).filter (fun r => decide (r.1 = cls)) =
      (dyadicRanges (capacities cls)).map fun r => (cls, r.1, r.2) := by
  have each (a : CatalogueClass) :
      ((dyadicRanges (capacities a)).map fun (first, log) => (a, first, log)).filter
          (fun r => decide (r.1 = cls)) =
        if a = cls then (dyadicRanges (capacities a)).map fun r => (a, r.1, r.2) else [] := by
    split_ifs with h
    · exact (List.filter_eq_self.mpr fun r hr => by
        obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp hr
        simp [h]).trans (List.map_congr_left fun ⟨_, _⟩ _ => rfl)
    · exact List.filter_eq_nil_iff.mpr fun r hr => by
        obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp hr
        simp [h]
  have gather (classes : List CatalogueClass) :
      (classes.flatMap fun a =>
          if a = cls then (dyadicRanges (capacities a)).map fun r => (a, r.1, r.2) else []) =
        (classes.filter fun a => decide (a = cls)).flatMap fun a =>
          (dyadicRanges (capacities a)).map fun r => (a, r.1, r.2) := by
    induction classes with
    | nil => rfl
    | cons a rest ih => by_cases h : a = cls <;> simp [h, ih]
  rw [classRanks, List.filter_flatMap]
  simp only [each]
  rw [gather, List.filter_eq, List.count_eq_one_of_mem xbigintCatalogue_nodup hmem]
  simp

/-- **The sorted spans of one class are its dyadic split.** The sort keeps a class's spans in
decreasing height, and the split lists them that way. -/
theorem classRanks_filter_sorted (capacities : CatalogueClass → ℕ) {cls : CatalogueClass}
    (hmem : cls ∈ BitzVersion.xbigint.catalogue) :
    ((classRanks capacities).mergeSort classRankBefore).filter (fun r => decide (r.1 = cls)) =
      (dyadicRanges (capacities cls)).map fun r => (cls, r.1, r.2) := by
  apply List.Perm.eq_of_pairwise
    (le := fun a b : CatalogueClass × ℕ × ℕ => b.2.2 < a.2.2 ∨ b.2.2 = a.2.2 ∧ a.2.1 ≤ b.2.1)
  · intro a b ha hb hab hba
    have h1 : a.1 = cls := of_decide_eq_true (List.mem_filter.mp ha).2
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
    simp only at hab hba
    exact Prod.ext h1 (Prod.ext (by show a.2.1 = r.1; omega) (by show a.2.2 = r.2; omega))
  · refine ((pairwise_sortedRanks _).filter _).imp_of_mem fun ha hb hab => ?_
    have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
    simp only [classRankBefore, decide_eq_true_eq] at hab
    rw [h1, h2] at hab
    omega
  · rw [List.pairwise_map, dyadicRanges, List.pairwise_map]
    exact (dyadicExponents_pairwise _).imp fun h => Or.inl h
  · exact ((List.mergeSort_perm _ _).filter _).trans
      (List.Perm.of_eq (classRanks_filter capacities hmem))

/-- **Each range of a dyadic split starts after the earlier ones.** Split `n` into its dyadic
ranges, widest first. The first index of a range is the total size of the ranges before it. -/
theorem dyadicRanges_first_eq_sum {n : ℕ} {A B : List (ℕ × ℕ)} {y : ℕ × ℕ}
    (h : dyadicRanges n = A ++ y :: B) : y.1 = (A.map fun r => 2 ^ r.2).sum := by
  have hy : y ∈ dyadicRanges n := by rw [h]; simp
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
  have hexp : dyadicExponents n = A.map Prod.snd ++ e :: B.map Prod.snd := by
    simpa [dyadicRanges, Function.comp_def] using congrArg (List.map Prod.snd) h
  have cover := Records.LayoutProof.flatMap_dyadicExponents_eq_range n
  rw [hexp, List.flatMap_append, List.flatMap_cons] at cover
  have len : ((A.map Prod.snd).flatMap fun j =>
      (List.range (2 ^ j)).map (dyadicStart n j + ·)).length = (A.map fun r => 2 ^ r.2).sum := by
    simp [List.length_flatMap, Function.comp_def]
  have key : (List.range n)[(A.map fun r => 2 ^ r.2).sum]? = some (dyadicStart n e) := by
    rw [← cover, List.getElem?_append_right len.le, len, Nat.sub_self,
      List.getElem?_append_left (by simp), List.getElem?_map,
      List.getElem?_range (Nat.two_pow_pos e), Option.map_some, add_zero]
  obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp key
  rw [List.getElem_range] at he
  exact he.symm

/-- **Each span's first rank counts the slots of its class's earlier spans**, for every
capacity. Rust's block rank start is this sum. So is its prover's running count of a class's
records, until the live records run out. -/
theorem spanRanksFollowCapacity (capacities : CatalogueClass → ℕ) :
    SpanRanksFollowCapacity capacities := by
  intro index span hget
  obtain ⟨S, hS⟩ : ∃ S, S = (classRanks capacities).mergeSort classRankBefore := ⟨_, rfl⟩
  have hmap : (classSpans capacities).map ClassSpan.rank = S := by
    rw [hS]; exact placeSpans_map_rank 0 _
  have hx : S[index]? = some span.rank := by
    rw [← hmap, List.getElem?_map, hget, Option.map_some]
  obtain ⟨hlt, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  have hsplit : S = S.take index ++ span.rank :: S.drop (index + 1) := by
    rw [← hxe, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hmem : span.cls ∈ BitzVersion.xbigint.catalogue := by
    have hin : span.rank ∈ S := by rw [← hmap]; exact List.mem_map_of_mem (List.mem_of_getElem? hget)
    rw [hS] at hin
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp ((List.mergeSort_perm _ _).mem_iff.mp hin)
    obtain ⟨⟨f, l⟩, -, he⟩ := List.mem_map.mp hr
    have : a = span.cls := congrArg Prod.fst he
    exact this ▸ ha
  have hF := congrArg (List.filter fun r => decide (r.1 = span.cls)) hsplit
  rw [List.filter_append, List.filter_cons_of_pos (by simp [ClassSpan.rank])] at hF
  rw [hS, classRanks_filter_sorted capacities hmem] at hF
  obtain ⟨A, rest, hd, hA, hrest⟩ := List.map_eq_append_iff.mp hF
  obtain ⟨⟨f, l⟩, B, rfl, hy, -⟩ := List.map_eq_cons_iff.mp hrest
  have first : f = _ := dyadicRanges_first_eq_sum hd
  have hf : f = span.firstRank := congrArg (fun r => r.2.1) hy
  rw [← hf, first]
  have hA' := congrArg (fun L => (L.map fun r => 2 ^ r.2.2).sum) hA
  rw [← hS, ← hmap, ← List.map_take, List.filter_map] at hA'
  simp only [List.map_map, Function.comp_def, ClassSpan.rank] at hA'
  exact hA'

end BinaryJoltQed.Piop.Integer
