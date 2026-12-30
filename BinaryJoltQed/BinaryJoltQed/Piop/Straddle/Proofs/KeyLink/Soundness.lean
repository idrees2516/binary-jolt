import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Piop.KeyLink.Bounds
import BinaryJoltQed.Piop.Straddle.Proofs.KeyLink.Agreement
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# The pair link against random draws

A key mismatch at a live record makes the difference of the two sides a nonzero polynomial in the
draws. In the coefficients and the record point it has degree at most $m + 1$: one for the
coefficients and at most $m$ for the multilinear record weight. The address is lifted at a bit
point $b$, and a nonzero word lifts to a nonzero multilinear polynomial of degree at most six in
$b$. The counts apply the shared ones of `BinaryJoltQed.Piop.KeyLink`.

## Main results

* `card_keyLink_bad_le`: the bad draws of the key link over a finite field at a fixed bit point.
* `card_lift_zero_le`: the bit points at which a nonzero word lifts to zero.
* `card_tableKeyLink_bad_le`: the bad draws of a decoded table's key link.
-/

namespace BinaryJoltQed.Piop.Straddle

open scoped BigOperators
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Verifier.Transcript (F128)

open MvPolynomial

/-- **The key link at random draws.** If the trace key at some live record's cycle differs from
the record key, at most $(m + 1)\,|F|^{m+1}$ of the $|F|^{m+2}$ draws of the coefficient pair and
the record point satisfy the key link. -/
theorem card_keyLink_bad_le {F : Type} [Field F] [Fintype F] [DecidableEq F] (logT : ℕ)
    (T : RecordTable) {traceCode traceAddress recordCode recordAddress : ℕ → F}
    (inside : ∀ g < T.live, T.pointer g < 2 ^ logT) (fits : T.live ≤ 2 ^ T.logRecords)
    (bad : ∃ g < T.live, traceCode (T.pointer g) ≠ recordCode g ∨
      traceAddress (T.pointer g) ≠ recordAddress g) :
    (Finset.univ.filter fun draw : (Fin 2 → F) × (Fin T.logRecords → F) =>
        keyCycleSum logT T traceCode traceAddress (KeyCoefficients.ofVector draw.1) draw.2 =
          keyRecordSum T recordCode recordAddress (KeyCoefficients.ofVector draw.1) draw.2).card ≤
      (T.logRecords + 1) * Fintype.card F ^ (T.logRecords + 1) := by
  refine Eq.trans_le ?_ (KeyLink.card_keyLink_bad_le logT T inside fits bad)
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

/-- A nonzero word lifts to zero on at most $6\,|F|^5$ of the $|F|^6$ bit points. -/
theorem card_lift_zero_le {d : BitVec 64} (nonzero : d ≠ 0) :
    (Finset.univ.filter fun b : Fin 6 → F128 => lift d b = 0).card ≤
      6 * Fintype.card F128 ^ 5 := by
  refine KeyLink.card_draws_le (Equiv.refl (Fin 6 → F128)) (lift d (fun i => X (id i)))
    (by simp) (KeyLink.lift_degree id d) (fun b => by rw [KeyLink.eval_lift]; rfl) ?_
  intro allBits
  apply nonzero
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have h := allBits (Protocol.bits (⟨i, hi⟩ : Fin 64))
  rw [Protocol.lift_bits] at h
  change (if d.getLsbD i then (1 : F128) else 0) = 0 at h
  cases hb : d.getLsbD i <;> simp_all

variable {family : Family}

/-- **The pair link at random draws.** If some live record of a valid table points outside the
trace or disagrees with its cycle's key words, at most $(m + 7)\,|F|^{m+7}$ of the $|F|^{m+8}$
draws of the coefficient pair, the bit point and the record point satisfy the key link. -/
theorem card_tableKeyLink_bad_le (logT : ℕ) (table : Table family) (valid : table.Valid)
    (cycles : ℕ → KeyCycle)
    (bad : ∃ g < table.census.live, ∃ pair, table.pairAt g = some pair ∧
      ¬((table.row g).cycle < 2 ^ logT ∧
        KeyAgrees (cycles (table.row g).cycle) pair (table.row g).baseWord)) :
    (Finset.univ.filter fun draw :
        (Fin 2 → F128) × (Fin 6 → F128) × (Fin table.logRecords → F128) =>
        keyCycleSum logT table.records (fun j => (cycles j).code)
            (fun j => lift (cycles j).address draw.2.1) (KeyCoefficients.ofVector draw.1)
            draw.2.2 =
          keyRecordSum table.records table.recordCode (table.recordAddress draw.2.1)
            (KeyCoefficients.ofVector draw.1) draw.2.2).card ≤
      (table.logRecords + 7) * Fintype.card F128 ^ (table.logRecords + 7) := by
  refine Eq.trans_le ?_ (KeyLink.card_tableKeyLink_bad_le logT table valid cycles bad)
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

end BinaryJoltQed.Piop.Straddle
