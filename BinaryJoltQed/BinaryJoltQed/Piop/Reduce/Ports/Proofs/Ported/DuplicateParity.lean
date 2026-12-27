import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Duplicates
import BinaryJoltQed.Piop.Ports.Proofs.Memory

/-!
# What an unweighted count member gives at each cycle: the parity of the record count

The record checks do not rule out duplicate records (`NoDuplicateCalls`, in
`Defs/Ported/Duplicates.lean`). What an unweighted count member does give is a parity. It adds
one for each counted record whose pointer names the cycle, in characteristic two. So when the
member's value at a cycle is one, the number of counted records at that cycle is odd.

That parity is the premise `odd` of the straddle protection theorem
`PortRecord.keepsProtected_of_portsKeepProtected`. This file states it in that form.

Which records count. Keccak's `LinkCount` adds both flags of each record, so a row with no flag
adds zero and a row with one flag adds one. The parity is then that of the flagged rows at the
cycle, over both flags together. Apply the lemmas here to those rows. The member does not split
the count by flag.

## Main statements

* `sum_indicator_eq_count`: the unweighted count at a cycle is the number of records there.
* `count_mod_two_of_cast_eq_one`: a count that is one in characteristic two is odd.
* `odd_of_countMember`: a count member equal to one at each record's cycle gives `odd`.
* `keepsProtected_of_countMember`: the straddle protection theorem with that premise.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open BinaryJoltQed.Piop.Ports (PortRecord PortsKeepProtected)

/-- **The unweighted count at a cycle is the number of records there.** Each record adds one when
its cycle is `t`, and zero otherwise. The sum is the length of the records at `t`, cast to `M`. -/
theorem sum_indicator_eq_count {M R : Type} [Ring M] (cycle : R → ℕ) (records : List R) (t : ℕ) :
    (records.map fun other => if cycle other = t then (1 : M) else 0).sum =
      ((records.filter fun other => cycle other = t).length : M) := by
  induction records with
  | nil => simp
  | cons head tail ih =>
    by_cases h : cycle head = t
    · simp [h, ih, add_comm]
    · simp [h, ih]

/-- **A count that is one in characteristic two is odd.** -/
theorem count_mod_two_of_cast_eq_one {M : Type} [Ring M] [CharP M 2] [Nontrivial M] {n : ℕ}
    (one : (n : M) = 1) : n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · have zero : (n : M) = 0 := (CharP.cast_eq_zero_iff M 2 n).mpr (Nat.dvd_of_mod_eq_zero even)
    exact absurd (one.symm.trans zero) one_ne_zero
  · exact odd

/-- **A count member equal to one at each record's cycle gives an odd count there.**

How to read it. `records` are the counted records, `cycle` names each record's cycle, and `M` is
the field of the check, of characteristic two. `count` says that the member's unweighted sum at
each record's cycle is one, the value the trace gives at a cycle with a call. The conclusion is
the premise `odd` of `PortRecord.keepsProtected_of_portsKeepProtected`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
`:164` (`LinkCount`),
`ports/coverage.rs::check_port_advice_coverage` -/
theorem odd_of_countMember {M R : Type} [Ring M] [CharP M 2] [Nontrivial M] (cycle : R → ℕ)
    {records : List R}
    (count : ∀ record ∈ records,
      (records.map fun other => if cycle other = cycle record then (1 : M) else 0).sum = 1) :
    ∀ record ∈ records,
      (records.filter fun other => cycle other = cycle record).length % 2 = 1 := by
  intro record mem
  have one := count record mem
  rw [sum_indicator_eq_count] at one
  exact count_mod_two_of_cast_eq_one one

/-- **The aggregate protection check gives per-record protection, from a count member.** This is
`PortRecord.keepsProtected_of_portsKeepProtected` with its premise `odd` replaced by `count`: the
member's unweighted sum at each record's cycle is one.

Why each premise is there:
* `h`: the aggregate check bounds the summed increments at each cycle.
* `agree`: records at one cycle have equal addressed increments.
* `count`: the count member at each record's cycle is one, in a field of characteristic two. -/
theorem keepsProtected_of_countMember {M : Type} [Ring M] [CharP M 2] [Nontrivial M]
    {isProtected : ℕ → Prop} {records : List PortRecord}
    (h : PortsKeepProtected isProtected records)
    (agree : ∀ record ∈ records, ∀ other ∈ records, record.cycle = other.cycle →
      record.writeAt = other.writeAt)
    (count : ∀ record ∈ records,
      (records.map fun other => if other.cycle = record.cycle then (1 : M) else 0).sum = 1)
    {record : PortRecord} (mem : record ∈ records) :
    record.KeepsProtected isProtected :=
  BinaryJoltQed.Piop.Ports.PortRecord.keepsProtected_of_portsKeepProtected h agree
    (odd_of_countMember (M := M) BinaryJoltQed.Piop.Ports.PortRecord.cycle count) mem

end BinaryJoltQed.Piop.Reduce.Ports.Ported
