import BinaryJoltQed.Piop.Integer.Records.Defs.Class
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Evaluating linear forms

The integer classes write each side of an equation as a linear form: a list of scaled, shifted
slices of views and constants. This file computes the value of each way of building a form. Both
class catalogues use these facts: the M classes and the Xbigint classes.

## Main definitions

* `FormTerm.value`: the value of one term on given view values.

## Main statements

* `LinearForm.eval_eq_sum`, `LinearForm.eval_map_terms`: a form's value is the sum of its terms'.
* `LinearForm.eval_slice`, `LinearForm.eval_constant`, `LinearForm.eval_zero`: the basic forms.
* `LinearForm.eval_add`, `LinearForm.eval_neg`, `LinearForm.eval_sub`, `LinearForm.eval_shl`:
  sums, negations, differences and shifts of forms.
-/

namespace BinaryJoltQed.Piop.Integer.Records

/-- **The value of one term** on the view values `v`: its coefficient $s \cdot 2^h$ times its
operand. A slice of `len` bits of view `view` from bit `lo` reads $\lfloor v / 2^{lo} \rfloor
\bmod 2^{len}$, and the constant operand reads one. `LinearForm.eval` adds these values. -/
def FormTerm.value (v : ℕ → ℕ) (term : FormTerm) : ℤ :=
  term.coefficient *
    match term.operand with
    | .slice view lo len => ((v view / 2 ^ lo % 2 ^ len : ℕ) : ℤ)
    | .one => 1

namespace LinearForm

/-- **A form's value is the sum of its terms' values.** -/
theorem eval_eq_sum (form : LinearForm) (v : ℕ → ℕ) :
    form.eval v = (form.terms.map (FormTerm.value v)).sum := rfl

/-- **Changing every term by a map that scales each term's value by `c` scales the form's value
by `c`.** The premise `hg` says the map scales each single term. -/
theorem eval_map_terms (terms : List FormTerm) (g : FormTerm → FormTerm) (c : ℤ) (v : ℕ → ℕ)
    (hg : ∀ term, FormTerm.value v (g term) = c * FormTerm.value v term) :
    LinearForm.eval ⟨terms.map g⟩ v = c * LinearForm.eval ⟨terms⟩ v := by
  rw [eval_eq_sum, eval_eq_sum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun term _ => hg term)

/-- **A slice reads its bits of the view** as a natural number, cast to $\mathbb{Z}$. -/
theorem eval_slice (v i n : ℕ) (a : ℕ → ℕ) :
    (LinearForm.slice v i n).eval a = ((a v / 2 ^ i % 2 ^ n : ℕ) : ℤ) := by
  simp [LinearForm.eval, LinearForm.slice, FormTerm.coefficient]

/-- **A constant form has value $s \cdot 2^i$**, whatever the views hold. -/
theorem eval_constant (s : ℤ) (i : ℕ) (a : ℕ → ℕ) :
    (LinearForm.constant s i).eval a = s * 2 ^ i := by
  simp [LinearForm.eval, LinearForm.constant, FormTerm.coefficient]

/-- **The empty form has value zero.** -/
theorem eval_zero (a : ℕ → ℕ) : (0 : LinearForm).eval a = 0 := rfl

/-- **The sum of two forms has the sum of their values.** The sum concatenates the terms. -/
theorem eval_add (f g : LinearForm) (a : ℕ → ℕ) :
    (f + g).eval a = f.eval a + g.eval a := by
  change LinearForm.eval ⟨f.terms ++ g.terms⟩ a = _
  rw [eval_eq_sum, eval_eq_sum, eval_eq_sum, List.map_append, List.sum_append]

/-- **The negated form has the negated value.** Negation negates every scale. -/
theorem eval_neg (f : LinearForm) (a : ℕ → ℕ) : (-f).eval a = -f.eval a := by
  change LinearForm.eval ⟨f.terms.map fun term => { term with scale := -term.scale }⟩ a = _
  rw [eval_map_terms f.terms _ (-1) a (fun term => by
    simp [FormTerm.value, FormTerm.coefficient])]
  ring

/-- **The difference of two forms has the difference of their values.** -/
theorem eval_sub (f g : LinearForm) (a : ℕ → ℕ) :
    (f - g).eval a = f.eval a - g.eval a := by
  change (f + -g).eval a = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

/-- **Shifting every term by `n` multiplies the value by $2^n$.** -/
theorem eval_shl (f : LinearForm) (n : ℕ) (a : ℕ → ℕ) :
    (f.shl n).eval a = 2 ^ n * f.eval a :=
  eval_map_terms f.terms _ _ a fun term => by
    simp only [FormTerm.value, FormTerm.coefficient, pow_add]
    ring

end LinearForm

end BinaryJoltQed.Piop.Integer.Records
