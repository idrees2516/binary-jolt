import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Forms

/-!
# Linear forms on decoded bits, for any view offsets and widths

A class reads each view from a run of consecutive logical bits. A form's constant plus its bit
coefficients times the bits equals the form evaluated on the views read back from the bits. This
holds when every slice stays inside its view and every view ends inside the logical bits.

The M classes prove this in `Records/Proofs/Layout/Forms.lean` with offsets and widths fixed by
the class. Here the offsets, widths and number of logical bits are parameters, so the Xbigint
classes can use it too.

## Main definitions

* `decodeViewsAt`: the views read back from bits.
* `OperandFits`: a slice stays inside its view, and its view ends inside the logical bits.

## Main statements

* `LinearForm.expand_eq_eval`: a form's bit expansion equals its value on the decoded views.
-/

namespace BinaryJoltQed.Piop.Integer.Records

open scoped BigOperators

/-- **The views read back from bits.** View `v` starts at logical bit `offset v` and has
`width v` bits. Its value is the number whose bit $i$ is logical bit `offset v + i`, for $i$
below the width. The bits need not come from a record. -/
def decodeViewsAt (offset width : ℕ → ℕ) (bits : ℕ → Bool) (v : ℕ) : ℕ :=
  ((List.range (width v)).map fun i => if bits (offset v + i) then 2 ^ i else 0).sum

/-- **An operand fits the views.** A slice of `len` bits from bit `lo` of view `v` stays inside
the view, and the view ends by logical bit `total`. The constant one always fits. -/
def OperandFits (offset width : ℕ → ℕ) (total : ℕ) : Operand → Prop
  | .slice v lo len => lo + len ≤ width v ∧ offset v + width v ≤ total
  | .one => True

/-- A decoded view has exactly its own bits below its width. -/
private theorem decodeViewsAt_testBit (offset width : ℕ → ℕ) (bits : ℕ → Bool) (v i : ℕ) :
    (decodeViewsAt offset width bits v).testBit i = (decide (i < width v) && bits (offset v + i)) :=
  Protocol.Routes.testBit_sum_pow (fun j => bits (offset v + j)) _ _

/-- The bit coefficients of one slice add up to the slice of its decoded view, scaled. -/
private theorem slice_expand (offset width : ℕ → ℕ) (total : ℕ) (bits : ℕ → Bool)
    (v lo len : ℕ) (c : ℤ) (fits : lo + len ≤ width v) (hend : offset v + width v ≤ total) :
    (∑ i ∈ Finset.range total,
      (if offset v + lo ≤ i ∧ i < offset v + lo + len then c * 2 ^ (i - (offset v + lo))
        else 0) * (if bits i then 1 else 0)) =
      c * ↑(decodeViewsAt offset width bits v / 2 ^ lo % 2 ^ len) := by
  have hend' : offset v + lo + len ≤ total := by omega
  simp only [ite_mul, zero_mul]
  rw [sum_range_ite_interval _ _ _ hend', ← sum_two_pow_mul_testBit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have below : j + lo < width v := by
    rw [Finset.mem_range] at hj
    omega
  rw [Nat.testBit_div_two_pow, decodeViewsAt_testBit, decide_eq_true below, Bool.true_and,
    Nat.add_sub_cancel_left, mul_assoc, show offset v + lo + j = offset v + (j + lo) by omega]

/-- **A form's bit expansion is its value on the decoded views.** Read the left side as the
form's constant plus each logical bit times its coefficient. The right side evaluates the form
on the views read back from the bits.

The premise `fits` asks every slice to stay inside its view, and every view to end inside the
`total` logical bits. Otherwise a slice would read bits that the sum does not count.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::visit_bits` -/
theorem LinearForm.expand_eq_eval (offset width : ℕ → ℕ) (total : ℕ) (bits : ℕ → Bool)
    (form : LinearForm) (fits : ∀ t ∈ form.terms, OperandFits offset width total t.operand) :
    form.constantTerm + (∑ i ∈ Finset.range total,
      form.bitCoefficient offset i * (if bits i then 1 else 0)) =
        form.eval (decodeViewsAt offset width bits) := by
  rcases form with ⟨terms⟩
  induction terms with
  | nil => simp [LinearForm.constantTerm, LinearForm.bitCoefficient, LinearForm.eval]
  | cons t rest ih =>
    have ht := fits t List.mem_cons_self
    have tail := ih (fun s hs => fits s (List.mem_cons_of_mem t hs))
    simp only [LinearForm.constantTerm, LinearForm.bitCoefficient, LinearForm.eval,
      List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at tail ⊢
    rw [add_add_add_comm, tail]
    congr 1
    cases h : t.operand with
    | one => simp
    | slice v lo len =>
      simp only [OperandFits, h] at ht
      rw [zero_add]
      exact slice_expand offset width total bits v lo len _ ht.1 ht.2

end BinaryJoltQed.Piop.Integer.Records
