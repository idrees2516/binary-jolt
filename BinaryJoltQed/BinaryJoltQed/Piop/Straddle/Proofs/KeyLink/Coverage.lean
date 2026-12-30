import BinaryJoltQed.Piop.KeyLink.Agreement
import BinaryJoltQed.Piop.Straddle.KeyLink

/-!
# Class coverage

The coverage identity forces, at every cycle, the number of live records that point at it to
have the parity of the straddle bit. A straddling cycle is therefore covered by an odd number of
records, at least one, and a cycle that does not straddle by an even number. With the pair link
and base words below $2^{61}$, every record that covers a cycle names the same family, class and
base word (`KeyAgrees.unique`). Equal keys alone do not give the covering records a common
update: their increments also depend on their old pairs, which the value equations and the
authenticated RAM history fix.

The field's characteristic enters through the hypothesis that every element is its own
negative.

## Main results

* `coverage_parity`: the covering count has the parity of the straddle bit.
* `covered_of_straddling`: a straddling cycle has a covering record.
-/

namespace BinaryJoltQed.Piop.Straddle

open scoped BigOperators
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)

variable {F : Type} [Field F]

/-- **Coverage parity.** In characteristic two, the coverage identity makes the number of live
records at each cycle odd exactly when the cycle straddles. -/
theorem coverage_parity (two : ∀ x : F, x + x = 0) {logT : ℕ} {straddling : ℕ → Bool}
    {tables : List RecordTable} (covers : CoverageHolds F logT straddling tables) :
    ∀ j < 2 ^ logT, (tables.map fun T => coverCount T j).sum % 2 = (straddling j).toNat :=
  KeyLink.coverage_parity two covers

/-- **Class coverage.** In characteristic two, every straddling cycle is the cycle of some live
record of some family. -/
theorem covered_of_straddling (two : ∀ x : F, x + x = 0) {logT : ℕ} {straddling : ℕ → Bool}
    {tables : List RecordTable} (covers : CoverageHolds F logT straddling tables) {j : ℕ}
    (hj : j < 2 ^ logT) (straddles : straddling j = true) :
    ∃ T ∈ tables, ∃ g < T.live, T.pointer g = j :=
  KeyLink.covered_of_straddling two covers hj straddles

end BinaryJoltQed.Piop.Straddle
