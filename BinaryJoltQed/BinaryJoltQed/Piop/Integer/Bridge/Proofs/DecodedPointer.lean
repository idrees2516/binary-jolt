import BinaryJoltQed.Piop.Integer.Bridge.Proofs.PointerRelation
import BinaryJoltQed.Piop.Integer.Bridge.Statements

/-!
# The cycle that a one-hot pointer names

A committed pointer stores, for each record, one indicator row per digit. When the pointer is
one-hot, each digit row selects one value. The selected values spell one cycle in mixed radix,
low digit first. This file reads that cycle off the committed data.

The decoded cycle is defined for every pointer. It always lies inside the trace, because it is
an element of `Fin (2 ^ logT)`. Only for a one-hot pointer does it carry meaning. Then the
cycle indicator of the record is one at the decoded cycle and zero elsewhere. On an unused
record the decoded cycle is zero.

These facts hold for any pointer layout. The M table and each Xbigint class share them.

## Main definitions

* `PointerLayout.decodedDigit`: the value that one digit row selects.
* `PointerLayout.decodedCycle`: the cycle that the selected digits spell.

## Main statements

* `PointerLayout.entryAt_decodedDigit`: on a one-hot pointer, the digit row is the indicator of
  the decoded digit.
* `PointerLayout.indicator_decodedCycle`: on a one-hot pointer, the cycle indicator of a record
  is the indicator of its decoded cycle.
* `PointerLayout.decodedCycle_unused`: on a one-hot pointer, an unused record decodes to zero.
* `PointerLayout.exists_selected_cycle`: a one-hot pointer selects one cycle per record.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge.PointerLayout

open Interactive Verifier.Transcript

variable {O : OracleBundle} {logT logRecords : ℕ} (c : PointerLayout O logT logRecords)
  (data : O.Data) (record : Fin (2 ^ logRecords))

/-- The digit value zero, as a digit of width `w`. -/
private def zeroDigit (w : ℕ) : Fin (2 ^ w) := ⟨0, Nat.two_pow_pos w⟩

/-- A digit row is one-hot at `selected`: its restored entry is one there and zero elsewhere. -/
private def RowSelects (digit : Fin c.digitCount) (selected : Fin (2 ^ c.width digit)) : Prop :=
  ∀ value : Fin (2 ^ c.width digit),
    c.entryAt data record digit value = if value = selected then 1 else 0

open Classical in
/-- **The value that one digit row selects.** It is the value whose restored entry is one,
when the row is one-hot. It is zero when the row is not one-hot.

How to read it: `entryAt` restores digit zero as one plus the sum of the stored indicators. A
one-hot row has exactly one value with entry one. The choice picks that value.

Why the fallback: the definition must not depend on a proof of one-hotness. The fallback value
is never used when the pointer is one-hot.
`crates/binary-jolt-arith/src/family/pointer.rs:129` (`Pointer::indicators`) -/
def decodedDigit (digit : Fin c.digitCount) : Fin (2 ^ c.width digit) :=
  if selects : ∃ selected, c.RowSelects data record digit selected then selects.choose
  else zeroDigit _

/-- **The cycle that a record's pointer names**: the decoded digits, read in mixed radix with
the low digit first.

How to read it: `cycleEquiv` is the mixed-radix bijection between digit values and cycles.
The result always lies inside the trace. It names the record's call only on a one-hot pointer.
`crates/binary-jolt-arith/src/family/pointer.rs:111` (`Pointer::cycle`) -/
def decodedCycle : Fin (2 ^ logT) :=
  c.cycleEquiv (c.decodedDigit data record)

/-- **The decoded cycle lies inside the trace.** This holds for every committed pointer. -/
theorem decodedCycle_lt : (c.decodedCycle data record).val < 2 ^ logT :=
  (c.decodedCycle data record).isLt

/-- Reading the decoded cycle digit by digit gives the decoded digits back. -/
theorem decodedCycle_digit (digit : Fin c.digitCount) :
    (c.decodedCycle data record).val / 2 ^ c.start digit % 2 ^ c.width digit =
      (c.decodedDigit data record digit).val := by
  rw [← cycle_digit, decodedCycle, Equiv.symm_apply_apply]

variable {c data} {live : ℕ}

/-- On a one-hot pointer, every digit row selects some value. -/
private theorem rowSelects_decodedDigit (hot : c.OneHot live data) (digit : Fin c.digitCount) :
    c.RowSelects data record digit (c.decodedDigit data record digit) := by
  have selects : ∃ selected, c.RowSelects data record digit selected := by
    obtain ⟨selected, -, entries⟩ := hot record digit
    exact ⟨selected, entries⟩
  rw [decodedDigit, dite_eq_left selects]
  exact selects.choose_spec

/-- **On a one-hot pointer, a digit row is the indicator of its decoded digit.** The restored
entry is one at the decoded value and zero at every other value.

Why the premise: `OneHot` says each digit row selects one value. Without it the row may have
no value or several values with nonzero entries.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:194` (`AuxRead::evaluate`) -/
theorem entryAt_decodedDigit (hot : c.OneHot live data) (digit : Fin c.digitCount)
    (value : Fin (2 ^ c.width digit)) :
    c.entryAt data record digit value =
      if value = c.decodedDigit data record digit then 1 else 0 :=
  rowSelects_decodedDigit record hot digit value

/-- Two values that a row selects are equal, since one is not zero in the field. -/
private theorem rowSelects_unique {digit : Fin c.digitCount} {first second : Fin (2 ^ c.width digit)}
    (selectsFirst : c.RowSelects data record digit first)
    (selectsSecond : c.RowSelects data record digit second) : first = second := by
  have atFirst := selectsSecond first
  rw [selectsFirst first, ite_eq_left rfl] at atFirst
  by_contra different
  rw [ite_eq_right different] at atFirst
  exact one_ne_zero atFirst

/-- **On a one-hot pointer, an unused record decodes digit zero in every digit.**

Why the premises: `OneHot` selects digit zero on every record at index `live` or above. -/
theorem decodedDigit_unused (hot : c.OneHot live data) (unused : live ≤ record.val)
    (digit : Fin c.digitCount) : (c.decodedDigit data record digit).val = 0 := by
  obtain ⟨selected, padding, entries⟩ := hot record digit
  rw [rowSelects_unique record (rowSelects_decodedDigit record hot digit) entries]
  exact padding unused

/-- **On a one-hot pointer, an unused record decodes to cycle zero.**

Why the premises: `OneHot` selects digit zero on every record at index `live` or above.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:28` (`PointerRelation`) -/
theorem decodedCycle_unused (hot : c.OneHot live data) (unused : live ≤ record.val) :
    (c.decodedCycle data record).val = 0 := by
  let zero : Fin (2 ^ logT) := ⟨0, Nat.two_pow_pos _⟩
  have digits : c.cycleEquiv.symm zero = c.decodedDigit data record := by
    funext digit
    apply Fin.ext
    rw [decodedDigit_unused record hot unused digit, cycle_digit]
    simp [zero]
  exact congrArg Fin.val (c.cycleEquiv.symm_apply_eq.mp digits).symm

/-- **On a one-hot pointer, the cycle indicator of a record is the indicator of its decoded
cycle.** The product of the digit entries is one at the decoded cycle and zero elsewhere.

How to read it: `indicator` multiplies, over the digits, the entry of the cycle's digit. Each
entry is one exactly at the decoded digit. So the product is one exactly when every digit of
the cycle is the decoded digit.

Why the premise: `OneHot` makes each digit row the indicator of one value.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:194` (`AuxRead::evaluate`) -/
theorem indicator_decodedCycle (hot : c.OneHot live data) (cycle : Fin (2 ^ logT)) :
    c.indicator data record cycle = if cycle = c.decodedCycle data record then 1 else 0 := by
  unfold indicator
  simp only [← cycle_digit (c := c) cycle]
  simp only [entryAt_decodedDigit record hot]
  by_cases equal : cycle = c.decodedCycle data record
  · simp [equal, decodedCycle]
  · have different : c.cycleEquiv.symm cycle ≠ c.decodedDigit data record :=
      fun same => equal (c.cycleEquiv.symm_apply_eq.mp same)
    obtain ⟨digit, mismatch⟩ := Function.ne_iff.mp different
    rw [ite_eq_right equal]
    exact Finset.prod_eq_zero (Finset.mem_univ digit) (ite_eq_right mismatch)

/-- **A one-hot pointer selects one cycle per record.** The cycle indicator of the record is one
at that cycle and zero elsewhere. On an unused record the cycle is zero.

How to read it: the cycle is `decodedCycle`. This is the form that the M table's digit
decoding reads.

Why the premise: `OneHot` makes each digit row the indicator of one value.
`crates/binary-jolt-arith/src/family/pointer.rs:111` (`Pointer::cycle`) -/
theorem exists_selected_cycle (hot : c.OneHot live data) :
    ∃ cycle : Fin (2 ^ logT), (live ≤ record.val → cycle.val = 0) ∧
      ∀ index, c.indicator data record index = if index = cycle then 1 else 0 :=
  ⟨c.decodedCycle data record, decodedCycle_unused record hot,
    indicator_decodedCycle record hot⟩

/-- **The decoded cycle is the only cycle a one-hot record names.** Any cycle whose indicator
is one is the decoded cycle.

Why the premise: `OneHot` makes the indicator zero away from the decoded cycle. -/
theorem eq_decodedCycle_of_indicator (hot : c.OneHot live data) {cycle : Fin (2 ^ logT)}
    (one : c.indicator data record cycle = 1) : cycle = c.decodedCycle data record := by
  rw [indicator_decodedCycle record hot] at one
  by_contra different
  rw [ite_eq_right different] at one
  exact zero_ne_one one

end BinaryJoltQed.Piop.Integer.Bridge.PointerLayout
