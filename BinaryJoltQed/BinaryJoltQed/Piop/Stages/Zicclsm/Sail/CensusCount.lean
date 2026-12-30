import BinaryJoltQed.Piop.Straddle.Projection
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# Counting the steps of a crossing class against its public tile

A crossing table holds the live records of class $h$ in the ranks of its public tile, and each
such rank has a class-local index below the class's live count. If every step of a set is the
cycle that some rank of class $h$ points to, the set has at most as many steps as the class has
live records: distinct steps have distinct cycle numbers, so the map from local indices to
pointed cycles reaches every step, and its image is no larger than its domain. Several records
may point to the same step; the bound only gets looser.

## Main statements

* `countCoveredClass`: a set of steps covered by the ranks of class $h$ has at most the live
  count of $h$ elements.

## References

* `crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles`: the
  public tile of each class, sized by its live count.
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Piop.Straddle (Family Table)

/-- **A covered class fits its live count.** If every step of `steps` is the cycle that a rank of
class `h` points to, then `steps` has at most the live count of `h` elements. Distinct steps have
distinct cycle numbers, so the image of all local indices can only shrink when several of their
records point to the same cycle.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles` -/
theorem countCoveredClass {n : ℕ} {f : Family} (table : Table f) (h : Fin f.flagCount)
    (steps : Finset (Fin n))
    (cover : ∀ j ∈ steps, ∃ g i, table.census.unrank g = some (h, i) ∧
      (table.row g).cycle = j.val) :
    steps.card ≤ table.census.count h := by
  let pointer := fun i => (table.census.rank h i).map fun g => (table.row g).cycle
  let localRanks := Finset.range (table.census.count h)
  calc
    steps.card ≤ (localRanks.image pointer).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin n => some j.val)
      · intro j hj
        obtain ⟨g, i, tile, cycle⟩ := cover j hj
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (table.census.unrank_lt tile), ?_⟩
        simp only [pointer, table.census.rank_unrank tile, Option.map_some, cycle]
      · exact fun _ _ _ _ eq => Fin.ext (Option.some.inj eq)
    _ ≤ localRanks.card := Finset.card_image_le
    _ = table.census.count h := Finset.card_range _

end BinaryJoltQed.Constraints.Run.Epoch1
