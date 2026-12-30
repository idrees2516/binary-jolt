import BinaryJoltQed.Piop.KeyLink.Bounds
import BinaryJoltQed.Piop.Stages.Zicclsm.KeyLink
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# The straddle key link against random draws

A key mismatch at a live record makes the difference of the two sides of the key link a nonzero
polynomial in the draws. In the coefficients and the record point it has degree at most
$m + 1$: one for the coefficients and at most $m$ for the multilinear record weight. The address
is lifted at a bit point $b$, and a word lifts to a multilinear polynomial of degree at most six
in $b$. The Schwartz-Zippel lemma then bounds the bad draws.

At capacity one ($m = 0$) the record point is empty and the bounds read $|F|$ out of $|F|^2$
coefficient draws and $7\,|F|^7$ out of $|F|^8$ draws of coefficients and bit point.

## Main statements

* `card_keyLink_bad_le`: the bad draws of the key link at fixed addresses.
* `card_tableKeyLink_bad_le`: the bad draws of a decoded table's key link.
* `card_tableKeyLink_bad_le_of_logRecords_eq_zero`: the same at capacity one.
-/

namespace BinaryJoltQed.Piop.Stages.Zicclsm

open scoped BigOperators
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Straddle (Family Table)
open BinaryJoltQed.Verifier.Transcript (F128)

export BinaryJoltQed.Piop.KeyLink (card_keyLink_bad_le card_tableKeyLink_bad_le)

variable {family : Family}

/-- **The pair link at capacity one.** For a table of record dimension zero the bad draws of
the coefficient pair and the bit point number at most $7\,|F|^7$ of $|F|^8$. -/
theorem card_tableKeyLink_bad_le_of_logRecords_eq_zero (logT : ℕ) (table : Table family)
    (valid : table.Valid) (zero : table.logRecords = 0) (cycles : ℕ → KeyCycle)
    (bad : ∃ g < table.census.live, ∃ pair, tablePair table g = some pair ∧
      ¬((table.row g).cycle < 2 ^ logT ∧
        KeyAgrees (cycles (table.row g).cycle) pair (table.row g).baseWord)) :
    (Finset.univ.filter fun draw :
        (Fin 2 → F128) × (Fin 6 → F128) × (Fin table.logRecords → F128) =>
        TableKeyLinkAt logT table cycles (KeyCoefficients.ofVector draw.1) draw.2.1
          draw.2.2).card ≤
      7 * Fintype.card F128 ^ 7 := by
  simpa only [zero, Nat.zero_add] using card_tableKeyLink_bad_le logT table valid cycles bad

end BinaryJoltQed.Piop.Stages.Zicclsm
