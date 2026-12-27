import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.AliasClasses

/-!
# The carry reads of a ported family have their class's coefficients

Rust puts two carry reads of one digit in one field when their alias classes agree, and skips a
carry read whose support is empty (`Linear::alias_index`, `Linear::support`). This file proves
that both tests are right for the carry reads the read plan lists. A kept carry read with a
class has the coefficients of that class (`classCoefficient`). A skipped carry read has zero
coefficients.

Both need the carry's addend to be a digit value, below $2^w$ on a digit of width $w$. Every
carry read of the read plan has such an addend, since it is a digit of a bound's addend.

## Main statements

* `FamilyReadPlan.addend_lt_of_mem_carries`: a listed carry's addend is below its digit's radix.
* `PortedLayouts.carry_keyCoefficient_eq_zero`: a skipped carry read has zero coefficients.
* `PortedLayouts.carry_keyCoefficient_eq_class`: a kept carry read with a class has the
  class's coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

/-- A digit of a scalar has the scalar's addend digit. -/
theorem addend_of_mem_scalarDigits {widths : List ℕ} {addend u : ℕ} {address : Bool}
    {d : ScalarDigit} (h : d ∈ ((scalarDigits widths addend address)[u]?).toList) :
    d.addend = digitOf widths addend u := by
  unfold scalarDigits at h
  rw [List.getElem?_map] at h
  rcases hu : (List.range widths.length)[u]? with _ | w
  · simp [hu] at h
  · have hw : w = u := by
      rw [List.getElem?_eq_some_iff] at hu
      obtain ⟨_, hw⟩ := hu
      simpa using hw.symm
    subst hw
    simp only [hu, Option.map_some, Option.toList_some, List.mem_singleton] at h
    subst h
    rfl

namespace FamilyReadPlan

variable {flavours ports : ℕ} (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
  (words : Fin flavours → Fin ports → ℕ)

/-- **A carry read of the read plan has an addend below its digit's radix.** The addend is a
digit of a bound's addend, and a digit of width $w$ is below $2^w$.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds` -/
theorem addend_lt_of_mem_carries {π : Fin ports} {u : ℕ} {generate : Bool} {addend : ℕ}
    (h : (generate, addend) ∈ (reads.chunk layouts words π u).carries) :
    addend < 2 ^ digitWidth (layouts.baseWidths π) u := by
  simp only [chunk, List.mem_eraseDups, List.mem_flatMap] at h
  obtain ⟨digits, hdigits, d, hd, hc⟩ := h
  have ha : addend = d.addend := by
    unfold ScalarDigit.carryReads at hc
    by_cases h1 : d.generate <;> by_cases h2 : d.propagate <;> simp [h1, h2] at hc <;>
      first | exact hc.2 | (rcases hc with h | h <;> exact h.2)
  have scalar : ∃ addend' address, digits = scalarDigits (layouts.baseWidths π) addend' address := by
    simp only [scalars, List.mem_append, List.mem_map, List.mem_singleton] at hdigits
    rcases hdigits with ⟨n, _, rfl⟩ | rfl
    · exact ⟨_, _, rfl⟩
    · unfold addressDigits at hd ⊢
      split_ifs at hd ⊢
      · simp at hd
      · exact ⟨_, _, rfl⟩
  obtain ⟨addend', address, rfl⟩ := scalar
  rw [ha, addend_of_mem_scalarDigits hd]
  exact digitOf_lt _ _ _

end FamilyReadPlan

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports) (points : PortedPoints) (origin lane : ℕ)

/-- The width of a carry read's digit is the width of that digit of its port's base. -/
theorem keyWidth_carry {π u : ℕ} (hπ : π < ports) (generate : Bool) (addend : ℕ) :
    layouts.keyWidth (.carry π u generate addend) =
      digitWidth (layouts.baseWidths ⟨π, hπ⟩) u := by
  simp [keyWidth, EndpointKey.readDigit, pointerWidths, hπ]

/-- The coefficient of a carry read at a nonzero value: its weights there and at zero. -/
theorem carry_keyCoefficient {π u : ℕ} (hπ : π < ports) (generate : Bool) (addend : ℕ)
    {v : ℕ} (hv : v ≠ 0) :
    layouts.keyCoefficient points origin lane (.carry π u generate addend) v =
      carryWeight (layouts.baseWidths ⟨π, hπ⟩) u addend generate v +
        carryWeight (layouts.baseWidths ⟨π, hπ⟩) u addend generate 0 := by
  simp [keyCoefficient, keyDigitRead, hπ, digitReadOf, DigitRead.coefficient, hv]

/-- **A skipped carry read has zero coefficients.** Rust skips it when it is a generate read
with addend zero, or its digit has width zero.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
theorem carry_keyCoefficient_eq_zero (headConstant : ℕ → ℕ → Bool → Bool → Bool)
    {π u : ℕ} (hπ : π < ports) {generate : Bool} {addend v : ℕ}
    (skipped : layouts.supportEmpty headConstant (.carry π u generate addend) = true)
    (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth (.carry π u generate addend)) :
    layouts.keyCoefficient points origin lane (.carry π u generate addend) v = 0 := by
  rw [layouts.carry_keyCoefficient points origin lane hπ generate addend hv.ne']
  rw [layouts.keyWidth_carry hπ] at hlt
  simp only [supportEmpty, layouts.keyWidth_carry hπ, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at skipped
  rcases skipped with ⟨rfl, rfl⟩ | zero
  · simp [carryWeight, Nat.not_le.mpr hlt]
  · rw [zero, pow_zero] at hlt
    omega

/-- **A kept carry read with a class has the class's coefficients.**

How to read it. `kept` says Rust does not skip the read, and `cls` gives its class `i`. Then
each column's coefficient is `classCoefficient w i v`, on a digit of width $w$.

Why `addendLt` is there. The tests read the addend as a digit value. A listed carry has one
(`FamilyReadPlan.addend_lt_of_mem_carries`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
theorem carry_keyCoefficient_eq_class (headConstant : ℕ → ℕ → Bool → Bool → Bool)
    (headClass : ℕ → ℕ → Bool → Bool → Option ℕ) {π u : ℕ} (hπ : π < ports)
    {generate : Bool} {addend i v : ℕ}
    (addendLt : addend < 2 ^ layouts.keyWidth (.carry π u generate addend))
    (kept : layouts.supportEmpty headConstant (.carry π u generate addend) = false)
    (cls : layouts.aliasIndex headClass (.carry π u generate addend) = some i)
    (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth (.carry π u generate addend)) :
    layouts.keyCoefficient points origin lane (.carry π u generate addend) v =
      classCoefficient (layouts.keyWidth (.carry π u generate addend)) i v := by
  rw [layouts.carry_keyCoefficient points origin lane hπ generate addend hv.ne']
  simp only [supportEmpty, aliasIndex, layouts.keyWidth_carry hπ] at kept cls
  rw [layouts.keyWidth_carry hπ] at addendLt hlt ⊢
  unfold carryWeight classCoefficient
  generalize digitWidth (layouts.baseWidths ⟨π, hπ⟩) u = w at *
  have two : 2 ^ w = 2 ↔ w = 1 :=
    ⟨fun h => Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm), fun h => by simp [h]⟩
  simp only [← two] at cls ⊢
  have positive : 0 < 2 ^ w := Nat.two_pow_pos w
  generalize 2 ^ w = N at *
  cases generate <;> simp at kept cls ⊢ <;> split_ifs at cls ⊢ <;> simp_all <;> omega

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
