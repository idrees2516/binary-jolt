import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CarryClasses

/-!
# The plain and address reads of a ported family have their class's coefficients

Rust skips a read whose support is empty, and puts two reads of one digit in one field when
their alias classes agree (`Linear::support`, `Linear::alias_index`). `CarryClasses.lean` checks
both tests on the carry reads. This file checks them on the other reads with a fixed weight.

* A plain read (cycle, direct, mirrored) is skipped only on a digit of width zero, which has no
  column. It has a class only on a one-bit digit, where its one column has coefficient one.
* An address read without carry is skipped only on a digit of width zero. An address read with
  carry on a one-bit digit has the same weight on both values, so its column has coefficient
  zero. An address read has no class.

## Main statements

* `PortedLayouts.plain_keyCoefficient_eq_zero`, `PortedLayouts.plain_keyCoefficient_eq_class`:
  the two tests on a plain read.
* `PortedLayouts.address_keyCoefficient_eq_zero`: a skipped address read has zero coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **Whether a key is a plain read**: a cycle, direct or mirrored read of one digit. Rust calls
these `Kind::Plain`. -/
def EndpointKey.isPlain : EndpointKey → Bool
  | .cycle _ _ | .direct _ _ | .mirror _ _ => true
  | _ => false

/-- On a one-bit digit, the weights of the two values sum to one. -/
theorem digitWeight_one_add_zero (point : ℕ → F128) (start : ℕ) :
    digitWeight point start 1 1 + digitWeight point start 1 0 = 1 := by
  simp [digitWeight]
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-- On a one-bit digit, the mirrored weights of the two values sum to one. -/
theorem mirroredWeight_one_add_zero (point : ℕ → F128) (start : ℕ) :
    mirroredWeight point start 1 1 + mirroredWeight point start 1 0 = 1 := by
  rw [add_comm]
  exact digitWeight_one_add_zero point start

/-- On a one-bit digit, the address word with carry is the same on both values. -/
theorem addressWord_delta_one {widths : List ℕ} {u : ℕ} (origin : ℕ)
    (width : digitWidth widths u = 1) :
    addressWord widths origin u true 1 = addressWord widths origin u true 0 := by
  simp only [addressWord, width, pow_one, ↓reduceIte]
  rw [show (1 + digitOf widths origin u + 1) % 2 = (0 + digitOf widths origin u + 0) % 2 by omega,
    show (1 + digitOf widths origin u + 0) % 2 = (0 + digitOf widths origin u + 1) % 2 by omega,
    Nat.xor_comm]

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports) (points : PortedPoints) (origin lane : ℕ)

/-- A plain read with a class is on a one-bit digit, and its class is zero. -/
theorem plain_aliasIndex {headClass : ℕ → ℕ → Bool → Bool → Option ℕ} {key : EndpointKey}
    (plain : key.isPlain = true) {i : ℕ} (cls : layouts.aliasIndex headClass key = some i) :
    layouts.keyWidth key = 1 ∧ i = 0 := by
  cases key <;> simp only [EndpointKey.isPlain, Bool.false_eq_true] at plain <;>
    simp only [aliasIndex] at cls <;> split_ifs at cls with h <;> simp_all

/-- **A skipped plain read has zero coefficients.** Rust skips it only when its digit has width
zero, and such a digit has no nonzero value.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
theorem plain_keyCoefficient_eq_zero (headConstant : ℕ → ℕ → Bool → Bool → Bool)
    {key : EndpointKey} (plain : key.isPlain = true) {v : ℕ}
    (skipped : layouts.supportEmpty headConstant key = true)
    (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth key) :
    layouts.keyCoefficient points origin lane key v = 0 := by
  have zero : layouts.keyWidth key = 0 := by
    cases key <;> simp_all [supportEmpty, EndpointKey.isPlain]
  rw [zero, pow_zero] at hlt
  omega

/-- **A plain read with a class has the class's coefficients.** Its class is zero on a one-bit
digit, and the one column has coefficient one: the weights $\mathrm{eq}(r, 1)$ and
$\mathrm{eq}(r, 0)$ sum to one.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
theorem plain_keyCoefficient_eq_class (headClass : ℕ → ℕ → Bool → Bool → Option ℕ)
    {key : EndpointKey} (plain : key.isPlain = true) {i v : ℕ}
    (cls : layouts.aliasIndex headClass key = some i)
    (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth key) :
    layouts.keyCoefficient points origin lane key v =
      classCoefficient (layouts.keyWidth key) i v := by
  obtain ⟨w, rfl⟩ := layouts.plain_aliasIndex plain cls
  rw [w] at hlt ⊢
  obtain rfl : v = 1 := by omega
  rw [show classCoefficient 1 0 1 = 1 by simp [classCoefficient]]
  cases key <;> simp only [EndpointKey.isPlain, Bool.false_eq_true] at plain
  next π u =>
    by_cases hπ : π < ports
    · simp only [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, ↓reduceDIte] at w
      simp [keyCoefficient, keyDigitRead, hπ, digitReadOf, DigitRead.coefficient, w,
        digitWeight_one_add_zero]
    · simp [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, digitWidth] at w
  next π u =>
    by_cases hπ : π < ports
    · simp only [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, ↓reduceDIte] at w
      simp [keyCoefficient, keyDigitRead, hπ, digitReadOf, DigitRead.coefficient, w,
        mirroredWeight_one_add_zero]
    · simp [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, digitWidth] at w
  next place u =>
    simp only [keyWidth, EndpointKey.readDigit, pointerWidths] at w
    simp [keyCoefficient, keyDigitRead, digitReadOf, DigitRead.coefficient, w,
      digitWeight_one_add_zero]

/-- **A skipped address read has zero coefficients.** Without carry, Rust skips it only on a
digit of width zero. With carry, it skips it on a one-bit digit. There the address word is the
same on both values, so the column's coefficient is a sum of two equal terms.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
theorem address_keyCoefficient_eq_zero (headConstant : ℕ → ℕ → Bool → Bool → Bool)
    {π u : ℕ} {delta : Bool} {v : ℕ}
    (skipped : layouts.supportEmpty headConstant (.address π u delta) = true)
    (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth (.address π u delta)) :
    layouts.keyCoefficient points origin lane (.address π u delta) v = 0 := by
  cases delta
  · simp only [supportEmpty, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at skipped
    rw [skipped, pow_zero] at hlt
    omega
  · simp only [supportEmpty, ↓reduceIte, beq_iff_eq] at skipped
    rw [skipped] at hlt
    obtain rfl : v = 1 := by omega
    by_cases hπ : π < ports
    · simp only [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, ↓reduceDIte] at skipped
      simp only [keyCoefficient, keyDigitRead, hπ, ↓reduceDIte, digitReadOf,
        DigitRead.coefficient, ↓reduceIte, one_ne_zero, addressWord_delta_one origin skipped]
      exact CharTwo.add_self_eq_zero _
    · simp [keyCoefficient, keyDigitRead, hπ]

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
