import BinaryJoltQed.Piop.Integer.Defs.Bigint.Front
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Forms
import BinaryJoltQed.Piop.Bigint.Proofs.Class

/-!
# The logical bits of an Xbigint record decode to its views

Rust packs an Xbigint record into logical bits: each view sits at its offset, in its width. This
file reads those bits back. If the bits of a slot are a fitting record's logical bits, the views
decoded from them are the record's view values. Rust's encoded records and padding records fit.
So their class equations hold on the decoded views, which is the honest premise of
`ClassLayout.classFront_complete`.

What this file does not show: that the honest prover's bit vector puts a record's logical bits at
the slot's positions. The lemmas below take that as the premise `hbits`.

## Main definitions

* `Bigint.logicalValue`, `Bigint.logicalBit`: a record's logical bits.

## Main statements

* `CatalogueClass.decodedViews_bigint_record`: a fitting record's logical bits decode to its views.
* `ClassLayout.equationsHoldOn_projectBit_encode`, `ClassLayout.equationsHoldOn_projectBit_dummy`:
  a slot that holds an encoded or a padding record satisfies its class equations on the decoded
  views.
-/

namespace BinaryJoltQed.Piop.Bigint

open Ext.Bigint (Call)

/-- **A record's logical bits read as one number.** View $v$ starts at its offset, so the number
is $\sum_v \mathrm{value}_v \cdot 2^{\mathrm{offset}_v}$. Fitting views do not overlap.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
def logicalValue (call : Call) (r : RecordValues) : ℕ :=
  ((List.range (viewKinds call).length).map fun view =>
    viewValues call r view * 2 ^ viewOffset call view).sum

/-- **Logical bit `bit` of a record**: bit `bit` of its views placed side by side. These are the
bits of the record in the integer front's logical vector.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs`,
`crates/binary-jolt-arith/src/integer/bigint.rs::place` -/
def logicalBit (call : Call) (r : RecordValues) (bit : ℕ) : Bool :=
  (logicalValue call r).testBit bit

/-- Each view starts where its predecessor ends. -/
theorem viewOffset_succ (call : Call) (view : ℕ) :
    viewOffset call (view + 1) =
      viewOffset call view + (Integer.CatalogueClass.bigint call).viewWidthAt view := by
  simp only [viewOffset, Integer.CatalogueClass.viewWidthAt]
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases (viewKinds call)[view]? <;> simp

/-- The offset past the last view is the number of logical bits. -/
theorem viewOffset_length (call : Call) :
    viewOffset call (viewKinds call).length = logicalBits call := by
  simp [viewOffset, sum_viewWidth]

/-- The value of each view of a fitting record fits the view's width. Past the last view both
the value and the width are zero. -/
theorem viewValues_lt_of_fits (call : Call) {r : RecordValues} (hfit : Fits call r)
    (view : ℕ) :
    viewValues call r view < 2 ^ (Integer.CatalogueClass.bigint call).viewWidthAt view := by
  simp only [viewValues, Integer.CatalogueClass.viewWidthAt]
  cases h : (viewKinds call)[view]? with
  | none => simp
  | some kind => simpa using hfit kind (List.mem_of_getElem? h)

/-- **A fitting record's logical bits hold its views.** Bit `offset + i` is bit `i` of the view,
for each `i` below the view's width. -/
theorem logicalBit_viewOffset_add (call : Call) {r : RecordValues} (hfit : Fits call r)
    {view : ℕ} (hview : view < (viewKinds call).length) {i : ℕ}
    (hi : i < (Integer.CatalogueClass.bigint call).viewWidthAt view) :
    logicalBit call r (viewOffset call view + i) = (viewValues call r view).testBit i := by
  have packed := Integer.Records.packedViews_lt_and_testBit (viewOffset call) (viewValues call r)
    (Integer.CatalogueClass.bigint call).viewWidthAt (viewOffset_succ call)
    (viewValues_lt_of_fits call hfit) (viewKinds call).length
  exact packed.2 view hview i hi

/-- Every view ends by the last logical bit. -/
theorem viewOffset_add_viewWidthAt_le (call : Call) {view : ℕ}
    (hview : view < (viewKinds call).length) :
    viewOffset call view + (Integer.CatalogueClass.bigint call).viewWidthAt view ≤
      logicalBits call := by
  have mono : Monotone (viewOffset call) :=
    monotone_nat_of_le_succ fun j => by rw [viewOffset_succ]; omega
  rw [← viewOffset_succ, ← viewOffset_length]
  exact mono hview

end Bigint

namespace Integer

open Ext.Bigint (Call)

/-- **A fitting Xbigint record's logical bits decode to its views.** Take bits that agree with
the record's logical bits below the class's logical bit count. The views decoded from them are
the record's view values, at every view position.

The premise `hfit` asks every view to fit its width. Otherwise a view's high bits would land in
the next view.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::read_slice` -/
theorem CatalogueClass.decodedViews_bigint_record (call : Call) {r : Bigint.RecordValues}
    (hfit : Bigint.Fits call r) (bits : ℕ → Bool)
    (hbits : ∀ i < Bigint.logicalBits call, bits i = Bigint.logicalBit call r i) :
    (CatalogueClass.bigint call).decodedViews bits = Bigint.viewValues call r := by
  funext view
  apply Nat.eq_of_testBit_eq
  intro i
  have decoded : ((CatalogueClass.bigint call).decodedViews bits view).testBit i =
      (decide (i < (CatalogueClass.bigint call).viewWidthAt view) &&
        bits (Bigint.viewOffset call view + i)) :=
    Protocol.Routes.testBit_sum_pow (fun j => bits (Bigint.viewOffset call view + j)) _ _
  rw [decoded]
  by_cases hi : i < (CatalogueClass.bigint call).viewWidthAt view
  · have hview : view < (Bigint.viewKinds call).length := by
      by_contra! hlen
      simp [CatalogueClass.viewWidthAt, List.getElem?_eq_none hlen] at hi
    have hend := Bigint.viewOffset_add_viewWidthAt_le call hview
    rw [decide_eq_true hi, Bool.true_and, hbits _ (by omega)]
    exact Bigint.logicalBit_viewOffset_add call hfit hview hi
  · rw [decide_eq_false hi, Bool.false_and]
    exact (Nat.testBit_lt_two_pow ((Bigint.viewValues_lt_of_fits call hfit view).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))).symm

namespace ClassLayout

variable (layout : ClassLayout)

/-- **A slot that holds an encoded Xbigint record satisfies its class equations.** Take a record
from Rust's encoder, and bits whose projection to the slot is the record's logical bits. The
class equations then hold on the views decoded from the slot. This is the premise `honest` of
`classFront_complete` at that slot.

The premise `hbits` is the placement fact: the honest prover's bits carry the record at the
slot's positions.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem equationsHoldOn_projectBit_encode (bits : Fin (2 ^ layout.logBits) → Bool) (slot : ℕ)
    (call : Call) {a b : ℕ} {r : Bigint.RecordValues} (h : Bigint.encode call a b = some r)
    (hbits : ∀ i < Bigint.logicalBits call,
      layout.projectBit bits slot i = Bigint.logicalBit call r i) :
    (CatalogueClass.bigint call).EquationsHoldOn
      ((CatalogueClass.bigint call).decodedViews (layout.projectBit bits slot)) := by
  rw [CatalogueClass.decodedViews_bigint_record call (Bigint.encode_fits call h) _ hbits]
  exact Bigint.encode_equationsHold call h

/-- **A slot that holds a padding Xbigint record satisfies its class equations.** Take bits whose
projection to the slot is the padding record's logical bits. The class equations then hold on
the views decoded from the slot.

The premise `hbits` is the placement fact, as in `equationsHoldOn_projectBit_encode`.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem equationsHoldOn_projectBit_dummy (bits : Fin (2 ^ layout.logBits) → Bool) (slot : ℕ)
    (call : Call)
    (hbits : ∀ i < Bigint.logicalBits call,
      layout.projectBit bits slot i = Bigint.logicalBit call (Bigint.dummyRecord call) i) :
    (CatalogueClass.bigint call).EquationsHoldOn
      ((CatalogueClass.bigint call).decodedViews (layout.projectBit bits slot)) := by
  rw [CatalogueClass.decodedViews_bigint_record call (Bigint.dummyRecord_fits call) _ hbits]
  exact Bigint.dummyRecord_equationsHold call

end ClassLayout

end Integer

end BinaryJoltQed.Piop
