import BinaryJoltQed.Piop.Straddle.Defs.Family

/-!
# The flag catalogue of a family

Every pair in the flag catalogue of a family straddles. The catalogue keeps exactly the offsets
at which a kind straddles, so the fact follows from its definition. It sits below the key link so
that stage modules can use it without importing the executable value check.

## Main results

* `Family.pair_straddles`: the pair of every flag straddles.
-/

namespace BinaryJoltQed.Piop.Straddle

open BinaryJoltQed.Bytecode

/-- Every class of a family straddles. -/
theorem Family.pair_straddles (family : Family) (h : Fin family.flagCount) :
    straddles (family.pair h).kind.width (family.pair h).offset = true := by
  have mem : family.pair h ∈ family.pairs := List.get_mem _ _
  simp only [Family.pairs, List.mem_flatMap, List.mem_map, List.mem_filter] at mem
  obtain ⟨_, _, _, ⟨_, hs⟩, same⟩ := mem
  rw [← same]
  exact hs

end BinaryJoltQed.Piop.Straddle
