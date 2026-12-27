import BinaryJoltQed.Piop.Bigint.Proofs.ClassCode
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.DecodedPointer
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The records of an Xbigint class, with the pointer decoded from its commitment

`ClassRecords` sends each record to the cycle of its call. This file reads that map off the
class's committed pointer: each record's digits, read in mixed radix. The decoded pointer is
fixed by the committed data, so it is fixed before the registration draws, as in Rust.

The decoded pointer lies inside the trace for every committed pointer
(`RecordReduction.decodedPointer_lt`). So the premise "every live record points inside the
trace" of the membership certificates holds with no further check.

What ties the decoded pointer to the protocol is the one-hot property, which the pointer
certificate yields. On a one-hot pointer, the committed cycle indicator of a record is one
exactly at its decoded cycle (`RecordReduction.indicator_eq_decodedPointer`). So pushing a
record weight along the decoded pointer gives the trace table that the committed indicators
give (`RecordReduction.push_decodedTable`).

## Main definitions

* `RecordReduction.decodedPointer`: the cycle of each record, decoded from the commitment.
* `RecordReduction.decodedTable`: the class's record table with that pointer.
* `RegisteredClass.decodedRecords`: the class's records with the decoded pointer and its code.

## Main statements

* `RecordReduction.decodedPointer_lt`: every decoded pointer lies inside the trace.
* `RecordReduction.decodedTable_valid`: the decoded record table fits the trace.
* `RecordReduction.indicator_eq_decodedPointer`: on a one-hot pointer, the committed indicator
  of a record is the indicator of its decoded cycle.
* `RecordReduction.push_decodedTable`: on a one-hot pointer, the push along the decoded pointer
  is the push along the committed indicators.
* `RegisteredClass.decodedRecords_valid`: the `hValid` premise for the decoded records.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open VirtualOperands (Weight RecordTable)

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O) (data : O.Data)

/-- **The cycle of each record, decoded from the committed pointer.** A record inside the
record space gets the cycle its digits spell. A record outside it gets cycle zero.

How to read it: `PointerLayout.decodedCycle` reads the selected digit values in mixed radix.
Records at index $2^m$ or above have no committed digits. The membership sums never read them.
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::cycle` -/
def decodedPointer (record : ℕ) : ℕ :=
  if inside : record < 2 ^ R.logRecords then (R.pointer.decodedCycle data ⟨record, inside⟩).val
  else 0

/-- **Every decoded pointer lies inside the trace**, for any committed pointer. -/
theorem decodedPointer_lt (record : ℕ) : R.decodedPointer data record < 2 ^ R.logT := by
  unfold decodedPointer
  split_ifs
  · exact Fin.isLt _
  · exact Nat.two_pow_pos _

/-- On a record of the record space, the decoded pointer is the decoded cycle. -/
theorem decodedPointer_val (record : Fin (2 ^ R.logRecords)) :
    R.decodedPointer data record = (R.pointer.decodedCycle data record).val :=
  dite_eq_left record.isLt

/-- **The live records fit the record space**: $\ell \le B \le 2^m$.

Why it holds: `live_le` bounds the live count by the capacity $B$, and $m = \lceil \log_2 B
\rceil$. -/
theorem live_le_records : R.live ≤ 2 ^ R.logRecords :=
  R.live_le.trans (Full.le_two_pow_clog2 _)

/-- **The record table of the class with the decoded pointer.** -/
def decodedTable : RecordTable :=
  ⟨R.logRecords, R.live, R.decodedPointer data⟩

/-- **The decoded record table fits the trace**: the record space is no larger than the trace,
the live records fit the record space, and every live pointer lies inside the trace.

Why it holds: the pointer layout requires $m \le \log T$, as Rust's record shape does. The
capacity bounds the live count.
`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordShape::new` -/
theorem decodedTable_valid : (R.decodedTable data).Valid R.logT :=
  ⟨R.pointer.records_le, R.live_le_records, fun record _ => R.decodedPointer_lt data record⟩

variable {R data}

/-- **On a one-hot pointer, the committed indicator of a record is the indicator of its decoded
cycle.** It is one at the cycle `decodedPointer` names and zero at every other cycle.

Why the premise: `OneHot` is the state that the pointer certificate yields. Without it the
committed indicator need not single out one cycle.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::evaluate` -/
theorem indicator_eq_decodedPointer (hot : R.pointer.OneHot R.live data)
    (record : Fin (2 ^ R.logRecords)) (cycle : Fin (2 ^ R.logT)) :
    R.pointer.indicator data record cycle =
      if cycle.val = R.decodedPointer data record then 1 else 0 := by
  rw [R.pointer.indicator_decodedCycle record hot, decodedPointer_val]
  simp only [Fin.ext_iff]

/-- **On a one-hot pointer, the push along the decoded pointer is the push along the committed
indicators.** Each cycle receives $\sum_{i < \ell} \omega(i, b)\, P_i(t)$, for the committed
cycle indicators $P_i$.

How to read it: the left side is `RecordTable.push` of the decoded table. The right side is the
trace table that the cycle member reads, as the M table's `pushedWeightTable` writes it.

Why the premise: `OneHot` makes each $P_i$ the indicator of the decoded cycle.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::evaluate` -/
theorem push_decodedTable (hot : R.pointer.OneHot R.live data) (weight : Weight F128)
    (cycle : Fin (2 ^ R.logT)) (bit : ℕ) :
    (R.decodedTable data).push weight cycle bit = ∑ record : Fin (2 ^ R.logRecords),
      if record.val < R.live then weight record bit * R.pointer.indicator data record cycle
      else 0 := by
  rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ R.live_le_records]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun record member => by
    simp [Nat.not_lt.mpr (Finset.mem_Ico.mp member).1], add_zero]
  refine Finset.sum_congr rfl fun record member => ?_
  have live := Finset.mem_range.mp member
  rw [dite_eq_left (live.trans_le R.live_le_records), ite_eq_left live,
    indicator_eq_decodedPointer hot]
  simp [eq_comm, decodedTable]

end RecordReduction

namespace RegisteredClass

variable {O : OracleBundle} (c : RegisteredClass) (R : RecordReduction O) (data : O.Data)

/-- **The records of a registered class, with the pointer decoded from its commitment**: its
record reduction, the decoded cycle of each record, and the class's code.

How to read it: this is `classRecords` with `RecordReduction.decodedPointer` as the pointer.
The committed data fixes the pointer before the registration draws.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def decodedRecords : ClassRecords O :=
  c.classRecords R (R.decodedPointer data)

/-- The decoded records have the decoded record table. -/
@[simp] theorem decodedRecords_table : (c.decodedRecords R data).table = R.decodedTable data :=
  rfl

/-- **Every live record of the decoded records points inside the trace.** This is the `hValid`
premise of the membership certificates. It holds for any committed pointer. -/
theorem decodedRecords_valid :
    ∀ record < (c.decodedRecords R data).reduction.live,
      (c.decodedRecords R data).pointer record < 2 ^ R.logT :=
  fun record _ => R.decodedPointer_lt data record

end RegisteredClass

end BinaryJoltQed.Piop.Bigint
