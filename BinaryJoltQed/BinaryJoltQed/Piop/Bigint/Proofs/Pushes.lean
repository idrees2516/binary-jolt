import BinaryJoltQed.Piop.Bigint.Proofs.CycleMember
import BinaryJoltQed.Piop.Bigint.Proofs.RecordInput
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.PointerRelation
import BinaryJoltQed.Piop.Integer.Bridge.Statements

/-!
# The record side's true pushes are the cycle side's pushed weights

The record phase reads each class's pushes as sums over records: the true `Advice` push is
$\gamma_A \sum_i \omega_A(i, r_{\mathrm{bit}}) \prod_u D_u(i)$, with the direct digit product
$\prod_u D_u(i)$ of the committed pointer at the cycle point
(`RecordReduction.trueAdvice`). The cycle side reads the same push as the extension of the
pushed weight table at the common point (`MemberClass.pushedAt`), with each record placed on the
cycle of its call. The two agree when the committed pointer is one-hot and names each live
record's cycle: the digit product of a live record is then the equality weight of its cycle, and
the registered weights vanish on the dead records.

Rust compares the two through one value: the cycle stage sends the pushed weights
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::Cycles::outputs`), its gather reads them
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`),
and the record phase takes the same values as the pushes of each record member's input
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`).

## Main definitions

* `ClassRecords.PointerNames`: the committed pointer of each live record is the indicator of the
  record's cycle.

## Main statements

* `ClassRecords.digitProduct_of_names`: a live record's digit product is the equality weight of
  its cycle.
* `MemberClass.recordSum_eq_pushedAt`: the record sum of a weight that vanishes on dead records
  is the cycle side's pushed weight.
* `MemberClass.trueAdvice_eq_pushedAt`, `MemberClass.trueImm_eq_pushedAt`: the true pushes of
  the record input are the cycle side's two pushed weights.
* `MemberClass.trueCount_eq`: the true coverage count is the sum of the live records' equality
  weights.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (Weight)

variable {O : OracleBundle}

/-- A sum over the record slots of a term cut to the live records is the sum over the live
records. -/
private theorem sum_live {m live : ℕ} (hLive : live ≤ 2 ^ m) (g : ℕ → F128) :
    ∑ record : Fin (2 ^ m), (if record.val < live then g record else 0) =
      ∑ record ∈ Finset.range live, g record := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < live then g i else 0),
    ← Finset.sum_range_add_sum_Ico _ hLive,
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun i hi =>
      ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), add_zero]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)

namespace ClassRecords

variable (k : ClassRecords O)

/-- **The committed pointer names each live record's cycle.** For every live record, the product
of its committed digit indicators is one at the cycle of the record's call and zero at every
other cycle: the pointer is one-hot and encodes the cycle `k.pointer`.

How to read it: `PointerLayout.indicator` reads one committed indicator per digit, at the digit
of the cycle. Rust commits these indicators for each record of the class
(`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_cell`) and checks them
through the pointer certificate. `PointerLayout.certified_iff_oneHot` gives the one-hot part
from the certificate; that the selected cycle is the call's cycle is the prover's trace fact.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::evaluate` -/
def PointerNames (data : O.Data) : Prop :=
  ∀ record : Fin (2 ^ k.reduction.logRecords), record.val < k.reduction.live →
    ∀ cycle : Fin (2 ^ k.reduction.logT),
      k.reduction.pointer.indicator data record cycle =
        if cycle.val = k.pointer record.val then 1 else 0

/-- **A live record's digit product is the equality weight of its cycle**, when the pointer
names it and the cycle is inside the trace. -/
theorem digitProduct_of_names {data : O.Data} (hNames : k.PointerNames data)
    (point : Fin k.reduction.logT → F128) (record : Fin (2 ^ k.reduction.logRecords))
    (hLive : record.val < k.reduction.live) (hValid : k.pointer record < 2 ^ k.reduction.logT) :
    k.reduction.pointer.digitProduct data point record = cubeWeight point (k.pointer record) := by
  rw [Integer.Bridge.PointerLayout.digitProduct_eq_indicator, multilinearAt]
  simp only [hNames record hLive, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨k.pointer record, hValid⟩]
  · exact ite_eq_left rfl
  · exact fun t _ ht => ite_eq_right fun h => ht (Fin.ext h)
  · exact fun h => absurd (Finset.mem_univ _) h

end ClassRecords

namespace MemberClass

variable (k : MemberClass O)

/-- **The record sum of a weight is the cycle side's pushed weight**, for a weight that
vanishes on the dead records, a pointer that names each live record's cycle, and cycles inside
the trace.

Why each premise: `hDead` drops the dead record slots, which the record sum reads and the
pushed table does not. `hValid` is the trace bound of `pushedAt_eq`. `hNames` turns each digit
product into the equality weight of the record's cycle. -/
theorem recordSum_eq_pushedAt (data : O.Data) (cycle : Fin k.reduction.logT → F128)
    (bitPoint : Fin wordBits → F128) (weight : Weight F128)
    (hDead : ∀ record, k.reduction.live ≤ record → ∀ bit, weight record bit = 0)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ k.reduction.logT)
    (hNames : k.PointerNames data) :
    k.reduction.recordSum data cycle bitPoint weight =
      k.pushedAt k.reduction.logT bitPoint cycle weight := by
  have hLive : k.reduction.live ≤ 2 ^ k.reduction.logRecords :=
    k.reduction.live_le.trans (Full.le_two_pow_clog2 _)
  have hTerm (record : Fin (2 ^ k.reduction.logRecords)) :
      Binary.RecordReduction.bitWeight weight bitPoint record *
          k.reduction.pointer.digitProduct data cycle record =
        if record.val < k.reduction.live then cubeWeight cycle (k.pointer record) *
          Binary.RecordReduction.bitWeight weight bitPoint record else 0 := by
    split_ifs with h
    · rw [k.digitProduct_of_names hNames cycle record h (hValid _ h), mul_comm]
    · have zero : Binary.RecordReduction.bitWeight weight bitPoint record = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hDead _ (not_lt.mp h), mul_zero]
      rw [zero, zero_mul]
  rw [k.pushedAt_eq bitPoint cycle weight hValid, RecordReduction.recordSum,
    Finset.sum_congr rfl fun record _ => hTerm record]
  exact sum_live hLive fun record => cubeWeight cycle (k.pointer record) *
    Binary.RecordReduction.bitWeight weight bitPoint record

/-- **The true `Advice` push is the cycle side's `Advice` pushed weight.** The record phase's
true value $\gamma_A \sum_i \omega_A(i, r_{\mathrm{bit}}) \prod_u D_u(i)$ is
`MemberClass.pushedAt` of the class's `Advice` weight $\gamma_A \omega_A$ at the cycle point.

Why each premise: `hValid` says every live record points inside the trace, as Rust's record
shape asks (`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordShape::new`).
`hNames` says the committed pointer is one-hot and names each live record's cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem trueAdvice_eq_pushedAt (data : O.Data) (cycle : Fin k.reduction.logT → F128)
    (bitPoint : Fin wordBits → F128)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ k.reduction.logT)
    (hNames : k.PointerNames data) :
    k.reduction.trueAdvice k.gather data cycle bitPoint =
      k.pushedAt k.reduction.logT bitPoint cycle k.adviceWeight := by
  have dead : ∀ record, k.reduction.live ≤ record → ∀ bit, k.adviceWeight record bit = 0 :=
    fun record h bit => by
      simp only [adviceWeight, RecordReduction.adviceGatherWeight, not_lt.mpr h, false_and,
        ite_false, mul_zero]
  rw [← k.recordSum_eq_pushedAt data cycle bitPoint _ dead hValid hNames,
    RecordReduction.trueAdvice, RecordReduction.recordSum, RecordReduction.recordSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [k.bitWeight_adviceWeight, mul_assoc]

/-- **The true `Imm` push is the cycle side's `Imm` pushed weight**, under the premises of
`trueAdvice_eq_pushedAt`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem trueImm_eq_pushedAt (data : O.Data) (cycle : Fin k.reduction.logT → F128)
    (bitPoint : Fin wordBits → F128)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ k.reduction.logT)
    (hNames : k.PointerNames data) :
    k.reduction.trueImm k.gather data cycle bitPoint =
      k.pushedAt k.reduction.logT bitPoint cycle k.immWeight := by
  have dead : ∀ record, k.reduction.live ≤ record → ∀ bit, k.immWeight record bit = 0 :=
    fun record h bit => by
      simp only [immWeight, RecordReduction.immGatherWeight, not_lt.mpr h, false_and,
        ite_false, mul_zero]
  rw [← k.recordSum_eq_pushedAt data cycle bitPoint _ dead hValid hNames,
    RecordReduction.trueImm, RecordReduction.recordSum, RecordReduction.recordSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [k.bitWeight_immWeight, mul_assoc]

/-- **The true coverage count is the sum of the live records' equality weights**: on a pointer
that names each live record's cycle, the count at the cycle point $r$ is
$\sum_{i < \ell} \mathrm{eq}(r, c_i)$, which at a Boolean point counts the live records whose
call is at that cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
theorem trueCount_eq (data : O.Data) (cycle : Fin k.reduction.logT → F128)
    (hValid : ∀ record < k.reduction.live, k.pointer record < 2 ^ k.reduction.logT)
    (hNames : k.PointerNames data) :
    k.reduction.trueCount data cycle =
      ∑ record ∈ Finset.range k.reduction.live, cubeWeight cycle (k.pointer record) := by
  rw [RecordReduction.trueCount, ← sum_live (k.reduction.live_le.trans
    (Full.le_two_pow_clog2 _)) fun record => cubeWeight cycle (k.pointer record)]
  refine Finset.sum_congr rfl fun record _ => ?_
  split_ifs with h
  · exact k.digitProduct_of_names hNames cycle record h (hValid _ h)
  · rfl

end MemberClass

end BinaryJoltQed.Piop.Bigint
