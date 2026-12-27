import BinaryJoltQed.Spec.Full.Epoch1.Planner.PerClassProducts

/-!
# The pointer fields of a plan

A plan records an estimate of the committed record pointer: the largest pointer chunk count and
the committed advice and pointer bits. Rust computes the estimate by rule P7 in `pointers`. The
schedule search never reads it. Admission later replaces it by the admitted pointer.

Rule P7 picks the least chunk count `d ≤ min(12, log T)` whose balanced pointer fits the record
budget beside the widest advice word. At `d = 12` it accepts any balanced pointer. The M classes
share one pointer. The Xbigint classes share a pointer for a 64-bit advice word.

This module defines the estimate and the plan fields from it. The per-class rectangles stay a
parameter: the integer model's `Records.Rectangle` is M-only and names blocks, while the plan's
`Full.JointRectangle` names classes and bit parts. No definition in the library converts one into
the other.

## Main definitions

* `p7Pointer`: rule P7 for one advice width.
* `mPointerEstimate`, `bigintPointerEstimate`: the shared pointer of each family.
* `pointerExtrasOf`: the chunk count and committed bits of a header.
* `planExtrasWith`: the plan fields, with only the rectangles as a parameter.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open _root_.BinaryJoltQed.Full (balancedPointer pointerCommittedBits maxChunks logTMax)

/-- **Rule P7 for one advice width.** It returns the digit widths of the least chunk count
`d ≤ min(12, log T)` with a balanced pointer and with `advice + P(log T, d) ≤ budget`. Here
`P(log T, d)` counts the committed indicator bits. At `d = 12` the budget is not checked. It is
`none` where Rust returns `PointerError`: no count qualifies, or `log T > 31`.

Read `p7Pointer advice logT recordBits`. `recordBits` is the version's record budget, 128 in the
default version.

`crates/binary-jolt-arith/src/integer/record.rs::RecordLayout::new`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT` -/
def p7Pointer (adviceBits logT recordBits : ℕ) : Option (List ℕ) :=
  ((List.range (min maxChunks logT)).map (· + 1)).findSome? fun chunks =>
    (balancedPointer logT chunks).filter fun widths =>
      chunks == maxChunks || decide (adviceBits + pointerCommittedBits widths ≤ recordBits)

/-- **The shared M pointer estimate.** It is P7 at the widest advice word of a present M class.
The outer `none` is Rust's `PointerError`. The inner `none` means no M class is present.

`crates/binary-jolt-arith/src/integer/record.rs::RecordLayout::shared`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::pointers` -/
def mPointerEstimate (entries : Full.Epoch1.RecordEntries) (logT recordBits : ℕ) :
    Option (Option (List ℕ)) :=
  if logTMax < logT then none
  else
    match ((presentMClasses entries).map fun i =>
        (_root_.BinaryJoltQed.Full.mDescriptor i).adviceBits).max? with
    | none => some none
    | some widest => (p7Pointer widest logT recordBits).map some

/-- **The shared Xbigint pointer estimate.** It is P7 for a 64-bit advice word, when the version
includes Xbigint and some Xbigint class is present. The outer `none` is Rust's `PointerError`.

The model takes no prepared pointer. Rust's `pointers` may receive one from its caller.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::pointers_from_m`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::bigint_record_layout` -/
def bigintPointerEstimate (xbigint : Bool) (entries : Full.Epoch1.RecordEntries)
    (logT recordBits : ℕ) : Option (Option (List ℕ)) :=
  if !xbigint || !headerHasBigint entries then some none
  else (p7Pointer 64 logT recordBits).map some

/-- **The pointer fields of a header.** The chunk count is the larger chunk count of the two
family pointers. The committed bits charge each present class its capacity times its advice bits
plus its family's indicator bits. It is `none` where Rust fails: a pointer error, or a total of
`2^128` or more.

Rust checks each partial sum. The terms are natural numbers, so the final check is the same.

Read `pointerExtrasOf xbigint entries logT recordBits`. The result is the chunk count and the
committed bits.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::pointers_from_m`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::charge_records` -/
def pointerExtrasOf (xbigint : Bool) (entries : Full.Epoch1.RecordEntries) (logT recordBits : ℕ) :
    Option (Option ℕ × ℕ) := do
  let m ← mPointerEstimate entries logT recordBits
  let bigint ← bigintPointerEstimate xbigint entries logT recordBits
  let chunks := ((m.toList ++ bigint.toList).map List.length).max?
  let indicators := fun c : Fin 23 =>
    if c.val < 13 then (m.map pointerCommittedBits).getD 0
    else (bigint.map pointerCommittedBits).getD 0
  let committed := ((requestClasses entries).map fun c =>
    entries.capacityOf (classRecordType c) *
      ((_root_.BinaryJoltQed.Full.classDescriptor c).adviceBits + indicators c)).sum
  if 2 ^ 128 ≤ committed then none
  some (chunks, committed)

/-- **The plan fields from the header.** The defect bound, the `F_q` rows and the guard flag come
from the present classes. The pointer fields come from `pointerExtrasOf`. A failed pointer reads
as no chunks and zero bits: Rust then aborts the plan.

Read `planExtrasWith rectangles xbigint recordBits logT entries`. `rectangles entries` is the
rectangle list of Rust's per-class layout.

The Xbigint version with a priced frontier takes the M pointer from the frontier's cache
(`BigintFrontier::m_pointer`). The model computes it by P7 directly.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def planExtrasWith (rectangles : Full.Epoch1.RecordEntries →
      List _root_.BinaryJoltQed.Full.JointRectangle)
    (xbigint : Bool) (recordBits logT : ℕ) (entries : Full.Epoch1.RecordEntries) : PlanExtras :=
  let pointer := (pointerExtrasOf xbigint entries logT recordBits).getD (none, 0)
  { rectangles := rectangles entries
    defectBits := requestDefectBits entries
    fqRows := requestFqRows entries
    guards := requestGuards entries
    pointerChunks := pointer.1
    committedBits := pointer.2 }

/-- **Without classes the pointer fields are empty.** No family pointer exists, so the chunk
count is `none` and no bits are committed. -/
theorem pointerExtrasOf_empty {xbigint : Bool} {entries : Full.Epoch1.RecordEntries} {logT : ℕ}
    (recordBits : ℕ) (hT : logT ≤ logTMax) (hnone : requestClasses entries = [])
    (hm : presentMClasses entries = []) (hb : headerHasBigint entries = false) :
    pointerExtrasOf xbigint entries logT recordBits = some (none, 0) := by
  unfold pointerExtrasOf mPointerEstimate bigintPointerEstimate
  simp [hm, hb, hnone, not_lt.mpr hT]

end BinaryJoltQed.Spec.Full.Epoch1
