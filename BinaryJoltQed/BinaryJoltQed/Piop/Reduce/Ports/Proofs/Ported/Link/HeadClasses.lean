import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.AliasLaw

/-!
# Rust's support and alias tests on a head read, and their facts

A head read of a base digit takes the lane's digit, adds the incoming carry, and reads the sum's
low digit when the sum carries out as the entry says. Rust tests each head read symbolically.
Its support test says whether any column has a nonzero coefficient (`Linear::support`). Its
alias test gives a class on a one-bit digit: the set of (lane, value) atoms the read touches
(`Linear::alias_index`).

This file states both tests as Rust computes them, from the lane count of the digit and the
starts of the matching runs (`shifted_starts`). It proves that they satisfy
`PortedLayouts.HeadClassesRight`. So the alias law of a family needs no head premise.

## Main definitions

* `shiftedStarts`, `headRun`, `AtomRun.mask`: the runs of atoms of a head entry.
* `headSupportEmpty`, `headAliasIndex`: Rust's support and alias tests on a head entry.
* `PortedLayouts.headLanes`: the number of lane values that reach a digit.
* `PortedLayouts.headConstant`, `PortedLayouts.headClass`: the two tests on a family's heads.

## Main statements

* `PortedLayouts.headClassesRight`: the head tests satisfy `HeadClassesRight`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-! ### Rust's tests on one head entry -/

/-- **The first matching lane and value of a head entry** on digit value `digit`.

How to read it. A lane offset $\ell$ matches when $0 \le d + s + \ell - c < r$, for the digit
$d$, the shift $s$ (the incoming carry) and the carry base $c$ (the outgoing carry times the
radix $r$). The result is the first matching offset and the low value it reads. Subtraction on
`ℕ` saturates at zero, as Rust's `saturating_sub` does.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::shifted_starts` -/
def shiftedStarts (radix digit shift carryBase : ℕ) : Option (ℕ × ℕ) :=
  if radix ≤ digit then none
  else if carryBase ≤ shift then some (0, shift - carryBase + digit)
  else some (carryBase - shift - digit, digit - (carryBase - shift))

/-- **An arithmetic run of atom indices**: `len` indices from `first` on, `stride` apart.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Run` -/
structure AtomRun where
  /-- The first atom index. -/
  first : ℕ
  /-- The number of atoms. -/
  len : ℕ
  /-- The distance between two atoms. -/
  stride : ℕ

/-- **The atoms a head entry touches on digit value `digit`**, with `lanes` lane values.

How to read it. Atom $\ell r + x$ stands for lane offset $\ell$ reading value $x$ of the
address digit, for radix $r$. Each next lane offset reads the next value, so the stride is
$r + 1$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::atoms` -/
def headRun (radix lanes digit : ℕ) (carryIn carryOut : Bool) : AtomRun :=
  let starts := (shiftedStarts radix digit carryIn.toNat (carryOut.toNat * radix)).getD (0, 0)
  ⟨starts.1 * radix + starts.2, min (lanes - starts.1) (radix - starts.2), radix + 1⟩

/-- **The atoms of a run as a bit mask.**

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
def AtomRun.mask (run : AtomRun) : ℕ :=
  (List.range run.len).foldl (fun mask i => mask ||| 1 <<< (run.first + i * run.stride)) 0

/-- **Rust's support test on a head entry of an affine digit**: its support interval is empty.

How to read it. An affine digit of radix $r$ has columns for the values $1, \dots, r - 1$; here
they are numbered from one, with the zero value at zero. Without an outgoing carry the support
is every column. With one, it is every column when the entry matches on the zero value. Otherwise
it starts at $r + 1 - c_{\rm in} - L$, for $L$ lane values. The test reads only the interval's
length, so the numbering does not matter.

Why only the affine branch. A head reads its base's layout
(`ports/endpoint.rs::PortFamily::grouped`, `:320`), and every family Rust builds has affine
bases. Keccak bases are `PointerLayout::affine_digits`
(`statement/ports.rs::KeccakPortFamily::port_geometry`, `:24`,
`keccak_port/shape.rs::PackedPointer::new`, `:103`), and Xbigint bases are too
(`statement/bigint/ports.rs::port_family`, `:403`). A straddle family rejects a base that is not
affine (`straddle/geometry.rs::straddle_family`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
def headSupportEmpty (radix lanes : ℕ) (carryIn carryOut : Bool) : Bool :=
  let first :=
    if carryOut && (headRun radix lanes 0 carryIn carryOut).len == 0 then
      max 1 (radix + 1 - carryIn.toNat - lanes)
    else 1
  decide (radix ≤ first)

/-- **Rust's alias class of a head entry of an affine digit.** On a one-bit digit it is the mask
of atoms of both values, or zero when that mask is every atom. On a wider digit there is none.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
def headAliasIndex (radix lanes : ℕ) (carryIn carryOut : Bool) : Option ℕ :=
  if radix = 2 then
    let mask := (headRun radix lanes 0 carryIn carryOut).mask |||
      (headRun radix lanes 1 carryIn carryOut).mask
    some (if mask = 2 ^ (radix * lanes) - 1 then 0 else mask)
  else none

/-- On a one-bit digit, two kept head entries with one class are one entry. -/
theorem headAliasIndex_injective {lanes : ℕ} (hL : lanes = 1 ∨ lanes = 2)
    {cin cout cin' cout' : Bool} (kept : headSupportEmpty 2 lanes cin cout = false)
    (kept' : headSupportEmpty 2 lanes cin' cout' = false)
    (same : headAliasIndex 2 lanes cin cout = headAliasIndex 2 lanes cin' cout') :
    cin = cin' ∧ cout = cout' := by
  revert kept kept' same
  rcases hL with rfl | rfl <;> revert cin cout cin' cout' <;> decide

/-- On a one-bit digit, a kept head entry of class zero has one lane value and no carry. -/
theorem headAliasIndex_eq_zero {lanes : ℕ} (hL : lanes = 1 ∨ lanes = 2) {cin cout : Bool}
    (kept : headSupportEmpty 2 lanes cin cout = false)
    (zero : headAliasIndex 2 lanes cin cout = some 0) :
    lanes = 1 ∧ cin = false ∧ cout = false := by
  revert kept zero
  rcases hL with rfl | rfl <;> revert cin cout <;> decide

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- **The number of lane values that reach digit `u` of port `π`**: two to the number of lane
bits inside the digit's bits. It is one for a port outside the layouts.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
def headLanes (π u : ℕ) : ℕ :=
  if h : π < ports then
    2 ^ (min (digitStart (layouts.baseWidths ⟨π, h⟩) u + digitWidth (layouts.baseWidths ⟨π, h⟩) u)
        (layouts.portLaneBits ⟨π, h⟩) -
      min (digitStart (layouts.baseWidths ⟨π, h⟩) u) (layouts.portLaneBits ⟨π, h⟩))
  else 1

/-- **Rust's support test on the head entry** of digit `u` of port `π` with carries `cin` and
`cout`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
def headConstant (π u : ℕ) (cin cout : Bool) : Bool :=
  headSupportEmpty (2 ^ digitWidth (layouts.pointerWidths (.base π)) u) (layouts.headLanes π u)
    cin cout

/-- **Rust's alias class of the head entry** of digit `u` of port `π` with carries `cin` and
`cout`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
def headClass (π u : ℕ) (cin cout : Bool) : Option ℕ :=
  headAliasIndex (2 ^ digitWidth (layouts.pointerWidths (.base π)) u) (layouts.headLanes π u)
    cin cout

/-- The lane's digit is below the digit's lane count. -/
theorem laneDigit_lt_headLanes {π u : ℕ} (hπ : π < ports) (lane : ℕ) :
    laneDigit (layouts.baseWidths ⟨π, hπ⟩) (layouts.portLaneBits ⟨π, hπ⟩) lane u <
      layouts.headLanes π u := by
  simp only [headLanes, hπ, dite_true, laneDigit]
  generalize digitStart (layouts.baseWidths ⟨π, hπ⟩) u = s
  generalize digitWidth (layouts.baseWidths ⟨π, hπ⟩) u = w
  generalize layouts.portLaneBits ⟨π, hπ⟩ = b
  have low : lane % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  by_cases hbs : b ≤ s
  · have : lane % 2 ^ b / 2 ^ s = 0 :=
      Nat.div_eq_of_lt (low.trans_le (Nat.pow_le_pow_right two_pos hbs))
    rw [this, Nat.zero_mod]
    exact Nat.two_pow_pos _
  · have quot : lane % 2 ^ b / 2 ^ s < 2 ^ (b - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← pow_add]
      rwa [Nat.sub_add_cancel (by omega)]
    by_cases hw : w ≤ b - s
    · rw [show min (s + w) b - min s b = w by omega]
      exact Nat.mod_lt _ (Nat.two_pow_pos w)
    · rw [show min (s + w) b - min s b = b - s by omega]
      exact (Nat.mod_le _ _).trans_lt quot

/-- On a one-bit digit, one or two lane values reach it. -/
theorem headLanes_of_width_one {π u : ℕ} (hπ : π < ports)
    (hw : digitWidth (layouts.baseWidths ⟨π, hπ⟩) u = 1) :
    layouts.headLanes π u = 1 ∨ layouts.headLanes π u = 2 := by
  simp only [headLanes, hπ, dite_true, hw]
  generalize digitStart (layouts.baseWidths ⟨π, hπ⟩) u = s
  generalize layouts.portLaneBits ⟨π, hπ⟩ = b
  rcases (show min (s + 1) b - min s b = 0 ∨ min (s + 1) b - min s b = 1 by omega) with h | h <;>
    simp [h]

/-- The coefficient of a head read at a nonzero value: its weights there and at zero. -/
theorem head_keyCoefficient (points : PortedPoints) (origin lane : ℕ) {π u : ℕ}
    (hπ : π < ports) (cin cout : Bool) {v : ℕ} (hv : v ≠ 0) :
    layouts.keyCoefficient points origin lane (.head π u cin cout) v =
      headWeight (layouts.baseWidths ⟨π, hπ⟩) (layouts.portLaneBits ⟨π, hπ⟩) points.address
          lane u cin cout v +
        headWeight (layouts.baseWidths ⟨π, hπ⟩) (layouts.portLaneBits ⟨π, hπ⟩) points.address
          lane u cin cout 0 := by
  simp [keyCoefficient, keyDigitRead, hπ, digitReadOf, DigitRead.coefficient, hv]

/-- The width of a head read's digit is the width of that digit of its port's base. -/
theorem keyWidth_head {π u : ℕ} (hπ : π < ports) (cin cout : Bool) :
    layouts.keyWidth (.head π u cin cout) = digitWidth (layouts.baseWidths ⟨π, hπ⟩) u := by
  simp [keyWidth, EndpointKey.readDigit, pointerWidths, hπ]

/-- A head entry with an outgoing carry and no incoming carry, on a lane digit of zero, has
weight zero on every digit value. -/
theorem headWeight_eq_zero {widths : List ℕ} {lanes : ℕ} (address : ℕ → F128) {lane u v : ℕ}
    (zero : laneDigit widths lanes lane u = 0) (hv : v < 2 ^ digitWidth widths u) :
    headWeight widths lanes address lane u false true v = 0 := by
  simp [headWeight, zero, Nat.div_eq_of_lt hv]

variable (points : PortedPoints) (origin : ℕ)

/-- A skipped head read has zero coefficients. -/
theorem head_skipped (π u : ℕ) (cin cout : Bool) (skipped : layouts.headConstant π u cin cout)
    (lane v : ℕ) (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth (.head π u cin cout)) :
    layouts.keyCoefficient points origin lane (.head π u cin cout) v = 0 := by
  by_cases hπ : π < ports
  swap
  · simp [keyCoefficient, keyDigitRead, hπ]
  rw [layouts.keyWidth_head hπ] at hlt
  have lanes := layouts.laneDigit_lt_headLanes hπ lane (u := u)
  simp only [headConstant, headSupportEmpty, pointerWidths, hπ, dite_true,
    decide_eq_true_eq] at skipped
  split_ifs at skipped with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, -⟩ := h
    have : cin.toNat + layouts.headLanes π u ≤ 1 := by
      rcases le_max_iff.mp skipped with h | h <;> omega
    have hcin : cin = false := by cases cin <;> simp_all
    subst hcin
    rw [layouts.head_keyCoefficient points origin lane hπ _ _ hv.ne',
      headWeight_eq_zero _ (by omega) hlt, headWeight_eq_zero _ (by omega) (Nat.two_pow_pos _),
      add_zero]
  · omega

/-- A one-bit digit's head read with no carries, on a lane digit of zero, has coefficient one. -/
theorem head_keyCoefficient_one {π u : ℕ} (hπ : π < ports)
    (hw : digitWidth (layouts.baseWidths ⟨π, hπ⟩) u = 1) {lane : ℕ}
    (zero : laneDigit (layouts.baseWidths ⟨π, hπ⟩) (layouts.portLaneBits ⟨π, hπ⟩) lane u = 0) :
    layouts.keyCoefficient points origin lane (.head π u false false) 1 = 1 := by
  rw [layouts.head_keyCoefficient points origin lane hπ _ _ one_ne_zero]
  simp only [headWeight, zero, hw, Bool.toNat_false, add_zero, pow_one, Nat.reduceDiv,
    Nat.reduceMod, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
  exact digitWeight_one_add_zero _ _

/-- A head read with a class lies on a one-bit digit of a port of the layouts. -/
theorem head_of_headClass {π u : ℕ} {cin cout : Bool} {i : ℕ}
    (cls : layouts.headClass π u cin cout = some i) :
    ∃ hπ : π < ports, digitWidth (layouts.baseWidths ⟨π, hπ⟩) u = 1 := by
  unfold headClass headAliasIndex at cls
  split_ifs at cls with h
  by_cases hπ : π < ports
  · refine ⟨hπ, Nat.pow_right_injective le_rfl ?_⟩
    simpa [pointerWidths, hπ] using h
  · simp [pointerWidths, hπ, digitWidth] at h

/-- **Rust's head tests satisfy `HeadClassesRight`.** A skipped head read has zero
coefficients. A kept head read of class zero has the class's coefficients. Two kept head reads
of one digit and one class are the same entry.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
theorem headClassesRight :
    layouts.HeadClassesRight points origin layouts.headConstant layouts.headClass where
  skipped π u cin cout skipped lane v hv hlt :=
    layouts.head_skipped points origin π u cin cout skipped lane v hv hlt
  common π u cin cout i kept cls common lane v hv hlt := by
    obtain ⟨hπ, hw⟩ := layouts.head_of_headClass cls
    have hwidth := layouts.keyWidth_head hπ cin cout (u := u)
    have hi : i = 0 := by
      rcases common with h | h
      · exact h
      · exact absurd (hwidth.trans hw) h
    subst hi
    simp only [headConstant, headClass, pointerWidths, hπ, dite_true, hw, pow_one] at kept cls
    obtain ⟨hL, rfl, rfl⟩ := headAliasIndex_eq_zero (layouts.headLanes_of_width_one hπ hw) kept cls
    rw [hwidth, hw] at hlt ⊢
    obtain rfl : v = 1 := by omega
    have lanes := layouts.laneDigit_lt_headLanes hπ lane (u := u)
    rw [layouts.head_keyCoefficient_one points origin hπ hw (by omega)]
    simp [classCoefficient]
  masks π u cin cout cin' cout' i kept kept' cls cls' lane v hv hlt := by
    obtain ⟨hπ, hw⟩ := layouts.head_of_headClass cls
    simp only [headConstant, headClass, pointerWidths, hπ, dite_true, hw,
      pow_one] at kept kept' cls cls'
    obtain ⟨rfl, rfl⟩ := headAliasIndex_injective (layouts.headLanes_of_width_one hπ hw) kept
      kept' (cls.trans cls'.symm)
    rfl

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
