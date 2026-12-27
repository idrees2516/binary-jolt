import BinaryJoltQed.Piop.Bigint.Defs.Class
import BinaryJoltQed.Ext.Bigint.Proofs.Arithmetic
import BinaryJoltQed.Ext.Bigint.Proofs.Decode
import BinaryJoltQed.Piop.Integer.Records.Proofs.FormEval
import BinaryJoltQed.Spec.Defs.PortId

/-!
# The Xbigint class equations hold exactly on the correct results

Take a record whose views fit their widths. It satisfies the two class equations exactly when its
result is the one `Ext/Bigint` computes, its slack is $p - 1 - C$ and its quotient is the honest
one (`equationsHold_iff`). `INVMOD` of an operand with no inverse modulo $p$ has no such record.

The forms read only the low bits of each view, as many as its width. So on a record of arbitrary
natural numbers the equations fix only those low bits. `compute_of_equationsHold` states this
form: the low 256 bits of $C$ are the result on the low 256 bits of $A$ and $B$.

## Main statements

* `eval_viewForm`: the form of a view reads the view's value cut to its width.
* `sum_viewWidth`: the view widths add up to the logical bits of the class.
* `equationsHold_mulmod_iff`, `equationsHold_invmod_iff`: the equations as integer identities.
* `equationsHold_iff`: on a record that fits, the equations hold exactly on the honest record.
* `exists_record_iff`: a fitting record with result $C$ exists exactly when $C$ is correct.
* `not_equationsHold_of_invmod_eq_none`: `INVMOD` of an operand with no inverse has no record.
* `equationsHold_reduceToWidths`, `compute_of_equationsHold`: on a record of arbitrary
  naturals, the equations fix the low bits of the result.
* `encode_isSome_iff`, `encode_fits`, `encode_equationsHold`, `dummyRecord_fits`,
  `dummyRecord_equationsHold`: Rust's records satisfy the class, and Rust's encoder fails exactly
  where it should.
* `compute_operands`, `operandsFit_operands`: the operands in memory fit, and `compute` on them
  is `Ext/Bigint`'s result.
* `index_eq_bigintFlavour`: the flavour index agrees with the port family's flavour number.
-/

namespace BinaryJoltQed.Piop.Bigint

open Ext.Bigint (Call Modulus)
open Integer.Records (LinearForm FormTerm RankOneEquation)
open Integer.Records.LinearForm (eval_eq_sum eval_map_terms eval_add eval_sub eval_zero)

/-! ## Evaluating forms -/

/-- **The constant form one has value one** on any view values.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::constant` -/
theorem eval_oneForm (v : ℕ → ℕ) : oneForm.eval v = 1 := by
  simp [oneForm, LinearForm.eval, LinearForm.constant, FormTerm.coefficient]

/-- A sum of forms has the sum of their values. -/
private theorem eval_formSum (forms : List LinearForm) (v : ℕ → ℕ) :
    (formSum forms).eval v = (forms.map (LinearForm.eval · v)).sum := by
  induction forms with
  | nil => rfl
  | cons f fs ih =>
    change (f + formSum fs).eval v = _
    rw [eval_add, ih, List.map_cons, List.sum_cons]

/-- Scaling the terms by `s` and shifting them by `h` multiplies the value by $s 2^h$. -/
private theorem eval_scaleTerms (f : LinearForm) (s : ℤ) (h : ℕ) (v : ℕ → ℕ) :
    (scaleTerms f s h).eval v = s * 2 ^ h * f.eval v :=
  eval_map_terms f.terms _ _ v fun term => by
    simp only [FormTerm.value, FormTerm.coefficient, pow_add]
    ring

/-- Eight base-$2^{32}$ digits give a number below $2^{256}$ back. -/
private theorem sum_digits (n : ℕ) :
    ((List.range 8).map fun i => (n / 2 ^ (32 * i) % 2 ^ 32 : ℕ) * 2 ^ (32 * i)).sum =
      n % 2 ^ 256 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  norm_num
  omega

/-- **A form times a constant has the form's value times the constant.** The constant is cut to
its low 256 bits, because Rust scales by its eight base-$2^{32}$ digits.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::scale_unit_terms`,
`crates/binary-jolt-arith/src/integer/bigint.rs::digits` -/
theorem eval_scaleByConstant (f : LinearForm) (n : ℕ) (v : ℕ → ℕ) :
    (scaleByConstant f n).eval v = f.eval v * ((n % 2 ^ 256 : ℕ) : ℤ) := by
  rw [scaleByConstant, eval_formSum, List.map_map, ← sum_digits n]
  push_cast [Nat.cast_list_sum, List.map_map]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply]
  split_ifs with hd
  · rw [eval_zero, hd]; simp
  · rw [eval_scaleTerms]; push_cast; ring

/-- Limbs of `k` bits give back a number cut to `w` bits, when `n` limbs cover `w`. -/
private theorem sum_limbs (k : ℕ) : ∀ (n w x : ℕ), w ≤ k * n →
    ((List.range n).map fun j => x / 2 ^ (k * j) % 2 ^ (min k (w - k * j)) * 2 ^ (k * j)).sum =
      x % 2 ^ w
  | 0, w, x, hw => by
    obtain rfl : w = 0 := by simpa using hw
    simp only [List.range_zero, List.map_nil, List.sum_nil, pow_zero, Nat.mod_one]
  | n + 1, w, x, hw => by
    have ih := sum_limbs k n (w - k) (x / 2 ^ k) (by rw [Nat.mul_succ] at hw; omega)
    have hterm : ∀ j ∈ List.range n,
        x / 2 ^ (k * (j + 1)) % 2 ^ (min k (w - k * (j + 1))) * 2 ^ (k * (j + 1)) =
          2 ^ k * (x / 2 ^ k / 2 ^ (k * j) % 2 ^ (min k (w - k - k * j)) * 2 ^ (k * j)) := by
      intro j _
      have e1 : k * (j + 1) = k + k * j := by ring
      have e2 : w - k * (j + 1) = w - k - k * j := by rw [e1]; omega
      rw [e2, e1, pow_add, ← Nat.div_div_eq_div_mul]
      ring
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.map_congr_left (fun j hj => by exact hterm j hj), List.sum_map_mul_left, ih]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.sub_zero, mul_one]
    rcases Nat.lt_or_ge w k with h | h
    · rw [min_eq_right h.le, show w - k = 0 by omega]
      simp only [pow_zero, Nat.mod_one, mul_zero, add_zero]
    · rw [min_eq_left h]
      conv_rhs => rw [show w = k + (w - k) by omega, pow_add, Nat.mod_mul]

/-- **A limb form reads its view cut to the width.** The form sums 64-bit limbs of view `view`.
Its value is the view's value modulo $2^{\mathrm{width}}$.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`form`) -/
theorem eval_limbForm (view width : ℕ) (v : ℕ → ℕ) :
    (limbForm view width).eval v = ((v view % 2 ^ width : ℕ) : ℤ) := by
  rw [← sum_limbs 64 ((width + 63) / 64) width (v view) (by omega), eval_eq_sum, limbForm,
    List.map_map]
  push_cast [Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp [FormTerm.value, FormTerm.coefficient, mul_comm]

/-- The value at a view's position is the view's value. -/
private theorem viewValues_viewIndex (call : Call) (r : RecordValues) {kind : ViewKind}
    (hkind : kind ∈ viewKinds call) : viewValues call r (viewIndex call kind) = r.get kind := by
  rcases call with m | m <;> cases kind <;>
    first | rfl | simp [viewKinds, portKinds] at hkind

/-! ## The forms -/

/-- **A view's form reads the view's value cut to its width.** Read `↑` as the cast to
$\mathbb{Z}$. The premise says the class has the view: `A` of `INVMOD` has no form value.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`form`) -/
theorem eval_viewForm (call : Call) (r : RecordValues) {kind : ViewKind}
    (hkind : kind ∈ viewKinds call) :
    (viewForm call kind).eval (viewValues call r) =
      ((r.get kind % 2 ^ viewWidth call kind : ℕ) : ℤ) := by
  rw [viewForm, eval_limbForm, viewValues_viewIndex call r hkind]

/-! ## Widths -/

/-- The bit width of $p - 1$ is between 1 and 256, and $p - 1$ is at least half its range. -/
private theorem slackBits_mulmod_bounds (m : Modulus) :
    1 ≤ Nat.size (m.value - 1) ∧ Nat.size (m.value - 1) ≤ 256 ∧
      2 ^ (Nat.size (m.value - 1) - 1) ≤ m.value - 1 := by
  have hb := m.value_bounds
  have hpos : 0 < Nat.size (m.value - 1) := Nat.size_pos.mpr (by omega)
  exact ⟨hpos, Nat.size_le.mpr (by omega), Nat.lt_size.mp (by omega)⟩

/-- The quotient width of `MULMOD` is $513$ minus the slack width. -/
private theorem quotientBits_mulmod (m : Modulus) :
    quotientBits (.mulmod m) = 513 - Nat.size (m.value - 1) := by
  simp [quotientBits, logicalBits, portKinds, slackBits, portWidth]

/-- The quotient width of `INVMOD` is 256. -/
private theorem quotientBits_invmod (m : Modulus) : quotientBits (.invmod m) = 256 := by
  simp [quotientBits, logicalBits, portKinds, slackBits, portWidth]

/-- A `MULMOD` record fits when its five views fit. -/
private theorem fits_mulmod_iff (m : Modulus) (r : RecordValues) :
    Fits (.mulmod m) r ↔ r.a < 2 ^ 256 ∧ r.b < 2 ^ 256 ∧ r.c < 2 ^ 256 ∧
      r.slack < 2 ^ Nat.size (m.value - 1) ∧
        r.quotient < 2 ^ (513 - Nat.size (m.value - 1)) := by
  rw [← quotientBits_mulmod]
  simp [Fits, viewKinds, portKinds, viewWidth, slackBits, RecordValues.get, portWidth]

/-- An `INVMOD` record fits when its four views fit. -/
private theorem fits_invmod_iff (m : Modulus) (r : RecordValues) :
    Fits (.invmod m) r ↔ r.b < 2 ^ 256 ∧ r.c < 2 ^ 256 ∧ r.slack < 2 ^ 256 ∧
      r.quotient < 2 ^ 256 := by
  simp [Fits, viewKinds, portKinds, viewWidth, slackBits, quotientBits_invmod,
    RecordValues.get, portWidth]


/-- **The view widths add up to the logical bits**: 1281 for `MULMOD` and 1024 for `INVMOD`. So
the quotient width is never cut by the truncated subtraction in `quotientBits`.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`quotient`) -/
theorem sum_viewWidth (call : Call) :
    ((viewKinds call).map (viewWidth call)).sum = logicalBits call := by
  rcases call with m | m
  · have := (slackBits_mulmod_bounds m).2.1
    simp only [viewKinds, portKinds, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, viewWidth, quotientBits_mulmod, slackBits,
      logicalBits, portWidth]
    omega
  · simp [viewKinds, portKinds, viewWidth, quotientBits_invmod, slackBits, logicalBits,
      portWidth]

/-! ## The equations on the cut record -/

/-- The `MULMOD` equations read the record cut to its widths. -/
private theorem equationsHold_mulmod_cut (m : Modulus) (r : RecordValues) :
    EquationsHold (.mulmod m) r ↔
      (reduceToWidths (.mulmod m) r).a * (reduceToWidths (.mulmod m) r).b =
          (reduceToWidths (.mulmod m) r).quotient * m.value + (reduceToWidths (.mulmod m) r).c ∧
        (reduceToWidths (.mulmod m) r).c + (reduceToWidths (.mulmod m) r).slack =
          m.value - 1 := by
  have hb := m.value_bounds
  simp only [EquationsHold, equations, List.forall_mem_cons,
    mainEquation, guardEquation, eval_add, eval_sub, eval_zero, eval_oneForm,
    eval_scaleByConstant, Nat.mod_eq_of_lt hb.2,
    Nat.mod_eq_of_lt (show m.value - 1 < 2 ^ 256 by omega), modulus, Call.modulus,
    eval_viewForm (.mulmod m) r (kind := .a) (by simp [viewKinds, portKinds]),
    eval_viewForm (.mulmod m) r (kind := .b) (by simp [viewKinds, portKinds]),
    eval_viewForm (.mulmod m) r (kind := .c) (by simp [viewKinds, portKinds]),
    eval_viewForm (.mulmod m) r (kind := .slack) (by simp [viewKinds, portKinds]),
    eval_viewForm (.mulmod m) r (kind := .quotient) (by simp [viewKinds, portKinds])]
  simp only [reduceToWidths, RecordValues.get, viewWidth]
  generalize r.a % 2 ^ portWidth = A
  generalize r.b % 2 ^ portWidth = B
  generalize r.c % 2 ^ portWidth = C
  generalize r.slack % 2 ^ slackBits (.mulmod m) = S
  generalize r.quotient % 2 ^ quotientBits (.mulmod m) = Q
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨by exact_mod_cast h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by omega, by simp⟩

/-- The `INVMOD` equations read the record cut to its widths. -/
private theorem equationsHold_invmod_cut (m : Modulus) (r : RecordValues) :
    EquationsHold (.invmod m) r ↔
      (reduceToWidths (.invmod m) r).c * (reduceToWidths (.invmod m) r).b =
          (reduceToWidths (.invmod m) r).quotient * m.value + 1 ∧
        (reduceToWidths (.invmod m) r).c + (reduceToWidths (.invmod m) r).slack =
          m.value - 1 := by
  have hb := m.value_bounds
  simp only [EquationsHold, equations, List.forall_mem_cons,
    mainEquation, guardEquation, eval_add, eval_sub, eval_zero, eval_oneForm,
    eval_scaleByConstant, Nat.mod_eq_of_lt hb.2,
    Nat.mod_eq_of_lt (show m.value - 1 < 2 ^ 256 by omega), modulus, Call.modulus,
    eval_viewForm (.invmod m) r (kind := .b) (by simp [viewKinds, portKinds]),
    eval_viewForm (.invmod m) r (kind := .c) (by simp [viewKinds, portKinds]),
    eval_viewForm (.invmod m) r (kind := .slack) (by simp [viewKinds, portKinds]),
    eval_viewForm (.invmod m) r (kind := .quotient) (by simp [viewKinds, portKinds])]
  simp only [reduceToWidths, RecordValues.get, viewWidth]
  generalize r.b % 2 ^ portWidth = B
  generalize r.c % 2 ^ portWidth = C
  generalize r.slack % 2 ^ slackBits (.invmod m) = S
  generalize r.quotient % 2 ^ quotientBits (.invmod m) = Q
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨by exact_mod_cast h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by omega, by simp⟩

/-! ## The equations as integer identities -/

/-- **The `MULMOD` equations on a record that fits**: $A B = Q p + C$ and $C + S = p - 1$, over
$\mathbb{N}$. The premise `Fits` lets the forms read the whole views.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` -/
theorem equationsHold_mulmod_iff (m : Modulus) (r : RecordValues) (hfit : Fits (.mulmod m) r) :
    EquationsHold (.mulmod m) r ↔
      r.a * r.b = r.quotient * m.value + r.c ∧ r.c + r.slack = m.value - 1 := by
  obtain ⟨ha, hb, hc, hs, hq⟩ := (fits_mulmod_iff m r).mp hfit
  rw [equationsHold_mulmod_cut]
  simp only [reduceToWidths, portWidth, slackBits, quotientBits_mulmod, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hq]

/-- **The `INVMOD` equations on a record that fits**: $C B = Q p + 1$ and $C + S = p - 1$, over
$\mathbb{N}$. The premise `Fits` lets the forms read the whole views.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` -/
theorem equationsHold_invmod_iff (m : Modulus) (r : RecordValues) (hfit : Fits (.invmod m) r) :
    EquationsHold (.invmod m) r ↔
      r.c * r.b = r.quotient * m.value + 1 ∧ r.c + r.slack = m.value - 1 := by
  obtain ⟨hb, hc, hs, hq⟩ := (fits_invmod_iff m r).mp hfit
  rw [equationsHold_invmod_cut]
  simp only [reduceToWidths, portWidth, slackBits, quotientBits_invmod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hq]

/-- **The class cannot tell a record from its cut to the view widths.** The forms read only the
low bits of each view. -/
theorem equationsHold_reduceToWidths (call : Call) (r : RecordValues) :
    EquationsHold call (reduceToWidths call r) ↔ EquationsHold call r := by
  rcases call with m | m
  · rw [equationsHold_mulmod_cut, equationsHold_mulmod_cut]
    simp only [reduceToWidths, Nat.mod_mod]
  · rw [equationsHold_invmod_cut, equationsHold_invmod_cut]
    simp only [reduceToWidths, Nat.mod_mod]

/-- A record cut to the view widths fits them. -/
theorem fits_reduceToWidths (call : Call) (r : RecordValues) :
    Fits call (reduceToWidths call r) := by
  intro kind _
  cases kind <;> exact Nat.mod_lt _ (by positivity)

/-! ## Arithmetic of the two operations -/

/-- On a fitting `MULMOD` record, the equations say $C = AB \bmod p$ with the honest slack and
quotient. -/
private theorem mulmod_equations_iff (m : Modulus) (r : RecordValues)
    (hfit : Fits (.mulmod m) r) :
    EquationsHold (.mulmod m) r ↔
      compute (.mulmod m) r.a r.b = some r.c ∧ r.slack = modulus (.mulmod m) - 1 - r.c ∧
        r.quotient = honestQuotient (.mulmod m) r.a r.b r.c := by
  have hb := m.value_bounds
  rw [equationsHold_mulmod_iff m r hfit]
  simp only [compute, modulus, Call.modulus, honestQuotient, Option.some.injEq,
    Ext.Bigint.mulmod]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : r.c < m.value := by omega
    refine ⟨?_, by omega, ?_⟩
    · rw [h1, mul_comm r.quotient, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · rw [h1, mul_comm r.quotient, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  · rintro ⟨h1, h2, h3⟩
    have hc : r.c < m.value := h1 ▸ Nat.mod_lt _ (by omega)
    refine ⟨?_, by omega⟩
    rw [h3, ← h1]
    exact (Nat.div_add_mod' _ _).symm

/-- On a fitting `INVMOD` record, the equations say $C$ is the inverse of $B$ below $p$, with the
honest slack and quotient. -/
private theorem invmod_equations_iff (m : Modulus) (r : RecordValues)
    (hfit : Fits (.invmod m) r) :
    EquationsHold (.invmod m) r ↔
      compute (.invmod m) r.a r.b = some r.c ∧ r.slack = modulus (.invmod m) - 1 - r.c ∧
        r.quotient = honestQuotient (.invmod m) r.a r.b r.c := by
  have hb := m.value_bounds
  rw [equationsHold_invmod_iff m r hfit]
  simp only [compute, modulus, Call.modulus, honestQuotient]
  rw [Ext.Bigint.invmod_eq_some_iff hb.1]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : r.c < m.value := by omega
    refine ⟨⟨hc, ?_⟩, by omega, ?_⟩
    · show r.c * r.b % m.value = 1 % m.value
      rw [h1, mul_comm r.quotient, Nat.mul_add_mod]
    · rw [h1, mul_comm r.quotient, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb.1, add_zero]
  · rintro ⟨⟨hc, h1⟩, h2, h3⟩
    refine ⟨?_, by omega⟩
    have hmod : r.c * r.b % m.value = 1 := by
      have h1' : r.c * r.b % m.value = 1 % m.value := h1
      rw [h1', Nat.mod_eq_of_lt hb.1]
    rw [h3]
    conv_lhs => rw [← Nat.div_add_mod' (r.c * r.b) m.value, hmod]

/-- A record from Rust's encoder has fitting operands and a result that `compute` gives. -/
private theorem encode_eq_some {call : Call} {a b : ℕ} {r : RecordValues}
    (h : encode call a b = some r) :
    OperandsFit call a b ∧ ∃ c, compute call (packedA call a) b = some c ∧
      r = ⟨packedA call a, b, c, modulus call - 1 - c, honestQuotient call (packedA call a) b c⟩ := by
  unfold encode at h
  split_ifs at h with hfit
  refine ⟨hfit, ?_⟩
  cases hc : compute call (packedA call a) b with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    exact ⟨c, rfl, h.symm⟩

/-- The honest `MULMOD` record fits: $C < p$, $S \le p - 1$, and $AB/p$ fits the quotient
width because $p > 2^{k-1}$ for the slack width $k$. -/
private theorem mulmod_honest_fits (m : Modulus) {a b c : ℕ} (ha : a < 2 ^ portWidth)
    (hb : b < 2 ^ portWidth) (hc : compute (.mulmod m) a b = some c) :
    Fits (.mulmod m)
      ⟨a, b, c, modulus (.mulmod m) - 1 - c, honestQuotient (.mulmod m) a b c⟩ := by
  have hp := m.value_bounds
  obtain ⟨k1, k2, k3⟩ := slackBits_mulmod_bounds m
  simp only [compute, Option.some.injEq, Ext.Bigint.mulmod] at hc
  subst hc
  simp only [portWidth] at ha hb
  have hcp : a * b % m.value < m.value := Nat.mod_lt _ (by omega)
  rw [fits_mulmod_iff]
  simp only [modulus, Call.modulus, honestQuotient]
  refine ⟨ha, hb, by omega, lt_of_le_of_lt (by omega) (Nat.lt_size_self _), ?_⟩
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hab : a * b < 2 ^ 512 := by
    calc a * b < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 512 := by rw [← pow_add]
  have h512 : (2 : ℕ) ^ 512 =
      2 ^ (513 - Nat.size (m.value - 1)) * 2 ^ (Nat.size (m.value - 1) - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hhalf : 2 ^ (Nat.size (m.value - 1) - 1) < m.value := lt_of_le_of_lt k3 (by omega)
  calc a * b < 2 ^ 512 := hab
    _ = _ := h512
    _ < _ := mul_lt_mul_of_pos_left hhalf (by positivity)

/-- The honest `INVMOD` record fits: $C < p$, and $CB/p < 2^{256}$ because $C < p$. -/
private theorem invmod_honest_fits (m : Modulus) {a b c : ℕ} (hb : b < 2 ^ portWidth)
    (hc : compute (.invmod m) a b = some c) :
    Fits (.invmod m)
      ⟨a, b, c, modulus (.invmod m) - 1 - c, honestQuotient (.invmod m) a b c⟩ := by
  have hp := m.value_bounds
  simp only [compute] at hc
  have hcp := ((Ext.Bigint.invmod_eq_some_iff hp.1).mp hc).1
  simp only [portWidth] at hb
  rw [fits_invmod_iff]
  simp only [modulus, Call.modulus, honestQuotient]
  refine ⟨hb, by omega, by omega, ?_⟩
  rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm (2 ^ 256)]
  exact Nat.mul_lt_mul'' hcp hb

/-! ## The equations decide the result -/

/-- **On a record that fits, the equations hold exactly on the honest record.** The result is
the one `Ext/Bigint` computes. The slack is $p - 1 - C$. The quotient is $\lfloor AB/p \rfloor$
for `MULMOD` and $\lfloor CB/p \rfloor$ for `INVMOD`. The premise `Fits` says each view is
below $2^{\text{width}}$, as the integer argument commits it.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintOutputs::of_operands` -/
theorem equationsHold_iff (call : Call) (r : RecordValues) (hfit : Fits call r) :
    EquationsHold call r ↔
      compute call r.a r.b = some r.c ∧ r.slack = modulus call - 1 - r.c ∧
        r.quotient = honestQuotient call r.a r.b r.c := by
  rcases call with m | m
  · exact mulmod_equations_iff m r hfit
  · exact invmod_equations_iff m r hfit

/-- **On any record, the equations force the correct result.** Read `x % 2 ^ portWidth` as the
low 256 bits of `x`, which are what the ports hold. No premise on the record is needed. -/
theorem compute_of_equationsHold (call : Call) (r : RecordValues) (h : EquationsHold call r) :
    compute call (r.a % 2 ^ portWidth) (r.b % 2 ^ portWidth) = some (r.c % 2 ^ portWidth) := by
  rw [← equationsHold_reduceToWidths] at h
  exact ((equationsHold_iff call _ (fits_reduceToWidths call r)).mp h).1

/-- **`INVMOD` of an operand with no inverse has no record.** No result, slack or quotient
satisfies the equations, even outside the view widths. The premise `hb` says the operand fits its
port, so the class reads it whole.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintError::NonInvertible` -/
theorem not_equationsHold_of_invmod_eq_none (m : Modulus) (r : RecordValues)
    (hb : r.b < 2 ^ portWidth) (h : Ext.Bigint.invmod m.value r.b = none) :
    ¬ EquationsHold (.invmod m) r := by
  intro hh
  have := compute_of_equationsHold _ _ hh
  simp [compute, Nat.mod_eq_of_lt hb, h] at this

/-! ## Rust's records satisfy the class -/

/-- **Rust's encoder succeeds exactly when the operands fit their ports and the result exists.**
It fails on a wide operand (`InputWidth`) and on `INVMOD` with no inverse (`NonInvertible`).
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem encode_isSome_iff (call : Call) (a b : ℕ) :
    (encode call a b).isSome ↔ OperandsFit call a b ∧ (compute call a b).isSome := by
  rcases call with m | m <;> unfold encode <;> split_ifs with hfit <;>
    simp [hfit, compute, packedA]

/-- **A record from Rust's encoder fits the view widths.** No operand bound is needed: the encoder
checks the operands itself. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem encode_fits (call : Call) {a b : ℕ} {r : RecordValues} (h : encode call a b = some r) :
    Fits call r := by
  obtain ⟨hfit, c, hc, rfl⟩ := encode_eq_some h
  rcases call with m | m
  · exact mulmod_honest_fits m hfit.1 hfit.2 hc
  · exact invmod_honest_fits m hfit hc

/-- **A record from Rust's encoder satisfies the equations.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem encode_equationsHold (call : Call) {a b : ℕ} {r : RecordValues}
    (h : encode call a b = some r) : EquationsHold call r := by
  have hfit := encode_fits call h
  obtain ⟨-, c, hc, rfl⟩ := encode_eq_some h
  exact (equationsHold_iff call _ hfit).mpr ⟨hc, rfl, rfl⟩

/-- **A record with operands $A$, $B$ and result $C$ exists exactly when $C$ is the correct
result.** Read the left side as: some slack and quotient complete a record that fits and
satisfies the equations. The premise says the operands fit their 256-bit ports. `INVMOD` reads
no $A$. For `INVMOD` with no inverse, the right side is false, so no record exists.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem exists_record_iff (call : Call) (a b c : ℕ) (hfit : OperandsFit call a b) :
    (∃ slack quotient, Fits call ⟨a, b, c, slack, quotient⟩ ∧
        EquationsHold call ⟨a, b, c, slack, quotient⟩) ↔
      compute call a b = some c := by
  constructor
  · rintro ⟨_, _, hf, he⟩
    exact ((equationsHold_iff call _ hf).mp he).1
  · intro hc
    have hf : Fits call ⟨a, b, c, modulus call - 1 - c, honestQuotient call a b c⟩ := by
      rcases call with m | m
      · exact mulmod_honest_fits m hfit.1 hfit.2 hc
      · exact invmod_honest_fits m hfit hc
    exact ⟨_, _, hf, (equationsHold_iff call _ hf).mpr ⟨hc, rfl, rfl⟩⟩

/-- **The record of an unused slot fits the view widths.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem dummyRecord_fits (call : Call) : Fits call (dummyRecord call) := by
  rcases call with m | m
  · have := Nat.lt_size_self (m.value - 1)
    rw [fits_mulmod_iff]
    exact ⟨by positivity, by positivity, by positivity, this, by positivity⟩
  · have hb := m.value_bounds
    rw [fits_invmod_iff]
    exact ⟨by simp [dummyRecord], by simp [dummyRecord], by simp only [dummyRecord]; omega,
      by positivity⟩

/-- **The record of an unused slot satisfies the equations.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem dummyRecord_equationsHold (call : Call) : EquationsHold call (dummyRecord call) := by
  rcases call with m | m
  · rw [equationsHold_mulmod_iff m _ (dummyRecord_fits _)]
    simp [dummyRecord]
  · have hb := m.value_bounds
    rw [equationsHold_invmod_iff m _ (dummyRecord_fits _)]
    simp only [dummyRecord]
    omega

/-- **`compute` on the operands in memory is the result that `Ext/Bigint` defines** for the
instruction. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintOutputs::new` -/
theorem compute_operands (call : Call) (regs : Rv64i.Reg → Rv64i.Word) (mem : Ext.Mem) :
    compute call (operands call regs mem).1 (operands call regs mem).2 =
      call.result regs mem := by
  rcases call with m | m <;> rfl

/-- **The operands read from memory fit their ports**: each is four 64-bit words.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode_mulmod_words` -/
theorem operandsFit_operands (call : Call) (regs : Rv64i.Reg → Rv64i.Word) (mem : Ext.Mem) :
    OperandsFit call (operands call regs mem).1 (operands call regs mem).2 := by
  rcases call with m | m
  · exact ⟨Ext.Bigint.toNat_lt _, Ext.Bigint.toNat_lt _⟩
  · exact Ext.Bigint.toNat_lt _

/-- **The flavour index is the port family's flavour number.** Both are twice the modulus slot,
plus one for `INVMOD`. So `classId` is 13 plus the number that `PortId.ofBigint` uses.
`crates/binary-jolt-xbigint/src/lib.rs::BigintFlavour::index` -/
theorem index_eq_bigintFlavour (call : Call) : call.index = (Ports.bigintFlavour call).val := by
  rcases call with m | m <;> cases m <;> rfl

end BinaryJoltQed.Piop.Bigint
