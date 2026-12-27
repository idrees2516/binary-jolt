import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Algebra.Field.Rat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# The planner's score and its order

Rust's schedule search keeps the first candidate of least score. The score is a tuple compared
lexicographically: the cost, the expected bytes, the work, the grind ratio, the symbol bytes and
the row chain. This module defines the score with that order.

Expected bytes are a whole part and a fraction in units of `2^-128` bytes. Their order is the
order of the value, so the model counts them in units of `2^-128` bytes, as one natural number.
`expectedUnits_lt_iff` proves that this order is Rust's derived order on the two parts.

The grind is a ratio of two integers. Rust compares two ratios by cross-multiplication. The model
holds the grind as a nonnegative rational. `ratio_lt_iff` proves that the two orders agree.

A row chain compares by its length, then by its rows packed four bits each, first row on top.

## Main definitions

* `expectedUnits`: expected bytes in units of `2^-128` bytes.
* `packRows`: Rust's packed row chain.
* `Score`: the score of a candidate, with its lexicographic `LinearOrder`.

## Main results

* `expectedUnits_lt_iff`: the order of the units is Rust's order on (whole, fraction).
* `ratio_lt_iff`: the order of the rationals is Rust's cross-multiplied order.
* `Score.lt_iff`: the score order, spelled out key by key.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **Expected bytes in units of `2^-128` bytes.** Rust stores a whole part and a fraction below
`2^128`.

Read `expectedUnits whole frac`. It is `whole * 2^128 + frac`.

`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::ExpectedBytes` -/
def expectedUnits (whole frac : ℕ) : ℕ :=
  whole * 2 ^ 128 + frac

/-- **The units order is Rust's derived order on expected bytes.** Rust derives `Ord` on the
pair (whole, fraction). It compares the whole parts first, then the fractions.

The premises say that both fractions are below `2^128`, as Rust's `u128` field is.

`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::ExpectedBytes` -/
theorem expectedUnits_lt_iff {w₁ f₁ w₂ f₂ : ℕ} (h₁ : f₁ < 2 ^ 128) (h₂ : f₂ < 2 ^ 128) :
    expectedUnits w₁ f₁ < expectedUnits w₂ f₂ ↔ w₁ < w₂ ∨ (w₁ = w₂ ∧ f₁ < f₂) := by
  unfold expectedUnits
  constructor
  · intro h
    rcases lt_trichotomy w₁ w₂ with hw | hw | hw
    · exact Or.inl hw
    · subst hw
      exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (w₂ + 1) * 2 ^ 128 ≤ w₁ * 2 ^ 128 := Nat.mul_le_mul_right _ hw
      rw [add_one_mul] at this
      linarith
  · rintro (hw | ⟨rfl, hf⟩)
    · have : (w₁ + 1) * 2 ^ 128 ≤ w₂ * 2 ^ 128 := Nat.mul_le_mul_right _ hw
      rw [add_one_mul] at this
      linarith
    · omega

/-- **The rational order is Rust's cross-multiplied order on ratios.** Rust compares `a / b` with
`c / d` by comparing `a * d` with `c * b`, computed exactly in 256 bits.

The premises say that both denominators are nonzero. Rust's `Ratio::new` rejects a zero one.

`crates/binary-jolt-verifier/src/bitz/plan/arith.rs::Ratio::cmp` -/
theorem ratio_lt_iff {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    ((a : ℚ≥0) / b < (c : ℚ≥0) / d) ↔ a * d < c * b := by
  have hb' : (0 : ℚ≥0) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hd' : (0 : ℚ≥0) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [div_lt_div_iff₀ hb' hd']
  norm_cast

/-- **Rust's packed row chain.** The first row sits in the top four bits of a 128-bit word, and
each later row four bits lower.

Read `packRows rows`. It is the sum of `rows[i] * 16^(31 - i)`. For chains of one length with rows
below 16, its order is the lexicographic order of the rows.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Rows::prepend` -/
def packRows (rows : List ℕ) : ℕ :=
  (rows.zipIdx.map fun (r, i) => r * 16 ^ (31 - i)).sum

/-- **The score of a candidate schedule.** Rust keeps the first candidate of least score.

Read a value `s`.

* `cost` is the P5 cost, in units of `2^-128` bytes.
* `bytes` is the expected proof bytes, in units of `2^-128` bytes.
* `work` is the verifier work in weight units, rounded up.
* `grind` is the expected grind of the prime choice.
* `symbols` is the initial code-symbol bytes of the auxiliary root.
* `rows` is the row chain, first level first.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Score` -/
structure Score where
  /-- The P5 cost, in units of `2^-128` bytes. -/
  cost : ℕ
  /-- The expected proof bytes, in units of `2^-128` bytes. -/
  bytes : ℕ
  /-- The verifier work in weight units. -/
  work : ℕ
  /-- The expected grind of the prime choice. -/
  grind : ℚ≥0
  /-- The initial code-symbol bytes. -/
  symbols : ℕ
  /-- The row chain, first level first. -/
  rows : List ℕ
  deriving DecidableEq

/-- **The comparison key of a score.** The row chain enters as its length and its packed word,
as Rust's `Rows` derives its order. -/
abbrev Score.Key := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℚ≥0 ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- **The comparison key of a score, field by field in Rust's order.**

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Score` (`Score`, derived `Ord`) -/
def Score.key (s : Score) : Score.Key :=
  toLex (s.cost, toLex (s.bytes, toLex (s.work, toLex (s.grind,
    toLex (s.symbols, toLex (s.rows.length, packRows s.rows))))))

/-- **The full comparison key of a score.** It is `Score.key`, then the rows themselves. The rows
break ties that the packed word cannot, so the order is linear for every row chain. Rust's chains
have at most 32 rows below 16, where the packed word already decides. -/
def Score.fullKey (s : Score) : Score.Key ×ₗ List ℕ :=
  toLex (s.key, s.rows)

/-- **Distinct scores have distinct full keys.** So the order on full keys is a linear order on
scores. -/
theorem Score.fullKey_injective : Function.Injective Score.fullKey := by
  intro s t h
  simp only [Score.fullKey, Score.key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, -, -⟩, h7⟩ := h
  cases s; cases t
  simp_all

/-- **Rust's order on scores.** It compares the keys of `Score.key` lexicographically. Ties on
the whole key, which Rust's packing rules out, fall back on the rows. -/
instance : LinearOrder Score :=
  LinearOrder.lift' Score.fullKey Score.fullKey_injective

/-- **The score order is lexicographic on Rust's fields.** One score is below another when its
key is below, or the keys agree and its rows are lexicographically below.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Score` (`Score`, derived `Ord`) -/
theorem Score.lt_iff (s t : Score) :
    s < t ↔ s.key < t.key ∨ (s.key = t.key ∧ s.rows < t.rows) := by
  change s.fullKey < t.fullKey ↔ _
  simp only [Score.fullKey, Prod.Lex.toLex_lt_toLex]

end BinaryJoltQed.Spec.Full.Epoch1
