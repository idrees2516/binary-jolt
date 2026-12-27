import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.DigitClasses

/-!
# The alias law of a ported family from Rust's tests on each read

`AliasesShareLinearParts` says that a skipped read has the zero linear part, and that reads in
one group share their linear part. This file proves it when the plan's tests are Rust's
(`PortedLayouts.supportEmpty`, `PortedLayouts.aliasIndex`), from the facts about each kind of
read in `DigitClasses.lean` and `CarryClasses.lean`.

The statements here take two facts as parameters.

* The head tests. This file takes Rust's support and alias tests on a head read as the
  parameters `headConstant` and `headClass`, and `PortedLayouts.HeadClassesRight` states what
  they must satisfy. `HeadClasses.lean` computes Rust's two tests (`PortedLayouts.headConstant`,
  `PortedLayouts.headClass`) and proves `HeadClassesRight` for them
  (`PortedLayouts.headClassesRight`).
* A carry read's addend must be a digit value. Every carry of the read plan has one
  (`FamilyReadPlan.addend_lt_of_mem_carries`).

`TestedReaders.lean` puts these together and states the alias law of a read plan under Rust's
tests with no premise (`PortedLayouts.aliasesShareLinearParts_tested`).

## Main statements

* `PortedLayouts.HeadClassesRight`: the facts Rust's head tests must satisfy.
* `PortedLayouts.aliasesShareLinearParts_of_classes`: the alias law of any endpoint shape.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

namespace PortedLayouts

variable {laneBits recordBits flavours ports : ℕ} (layouts : PortedLayouts ports)
  (points : PortedPoints) (origin : ℕ)
  (headConstant : ℕ → ℕ → Bool → Bool → Bool) (headClass : ℕ → ℕ → Bool → Bool → Option ℕ)

/-- **What Rust's head tests must satisfy.** A skipped head read has zero coefficients. A kept
head read of class zero, or of any class on a wider digit, has the class's coefficients. Two kept
head reads of one digit and one class have the same coefficients.

How to read it. `headConstant π u cin cout` and `headClass π u cin cout` are Rust's support and
alias tests for the head entry of digit `u` of port `π` with carries `cin` and `cout`. Rust
gives a head a class other than zero only on a one-bit digit: the set of entries it reads.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
structure HeadClassesRight : Prop where
  /-- A skipped head read has zero coefficients. -/
  skipped : ∀ π u cin cout, headConstant π u cin cout = true → ∀ lane v, 0 < v →
    v < 2 ^ layouts.keyWidth (.head π u cin cout) →
      layouts.keyCoefficient points origin lane (.head π u cin cout) v = 0
  /-- A kept head read of class zero, or on a wider digit, has its class's coefficients. -/
  common : ∀ π u cin cout i, headConstant π u cin cout = false →
    headClass π u cin cout = some i → (i = 0 ∨ layouts.keyWidth (.head π u cin cout) ≠ 1) →
    ∀ lane v, 0 < v → v < 2 ^ layouts.keyWidth (.head π u cin cout) →
      layouts.keyCoefficient points origin lane (.head π u cin cout) v =
        classCoefficient (layouts.keyWidth (.head π u cin cout)) i v
  /-- Two kept head reads of one digit and one class have the same coefficients. -/
  masks : ∀ π u cin cout cin' cout' i, headConstant π u cin cout = false →
    headConstant π u cin' cout' = false → headClass π u cin cout = some i →
    headClass π u cin' cout' = some i → ∀ lane v, 0 < v →
    v < 2 ^ layouts.keyWidth (.head π u cin cout) →
      layouts.keyCoefficient points origin lane (.head π u cin cout) v =
        layouts.keyCoefficient points origin lane (.head π u cin' cout') v

variable {layouts points origin headConstant headClass}

/-- The width of a digit read is its digit's width. -/
theorem keyWidth_of_readDigit {key : EndpointKey} {p : PointerOf} {u : ℕ}
    (h : key.readDigit = some (p, u)) :
    layouts.keyWidth key = digitWidth (layouts.pointerWidths p) u := by
  unfold keyWidth
  rw [h]

/-- **A skipped digit read has zero coefficients**, for every kind of read.

Why each premise is there: `heads` covers the head reads, and `carry` says a carry's addend is a
digit value. -/
theorem keyCoefficient_eq_zero_of_skipped
    (heads : layouts.HeadClassesRight points origin headConstant headClass)
    {key : EndpointKey} (carry : ∀ π u g a, key = .carry π u g a → a < 2 ^ layouts.keyWidth key)
    (skipped : layouts.supportEmpty headConstant key = true) (lane : ℕ) {v : ℕ} (hv : 0 < v)
    (hlt : v < 2 ^ layouts.keyWidth key) :
    layouts.keyCoefficient points origin lane key v = 0 := by
  cases key
  case head π u cin cout => exact heads.skipped π u cin cout skipped lane v hv hlt
  case carry π u g a =>
    by_cases hπ : π < ports
    · exact layouts.carry_keyCoefficient_eq_zero points origin lane headConstant hπ skipped hv hlt
    · simp [keyCoefficient, keyDigitRead, hπ]
  case address => exact layouts.address_keyCoefficient_eq_zero points origin lane _ skipped hv hlt
  case word | flag | padding => simp [supportEmpty] at skipped
  all_goals exact layouts.plain_keyCoefficient_eq_zero points origin lane _ rfl skipped hv hlt

/-- **A kept read of class `i` has the class's coefficients**, when the class is zero or the
digit is wider than one bit.

Why each premise is there: `heads` covers the head reads, `carry` says a carry's addend is a
digit value, and `common` excludes a head's entry set on a one-bit digit. -/
theorem keyCoefficient_eq_class
    (heads : layouts.HeadClassesRight points origin headConstant headClass)
    {key : EndpointKey} (carry : ∀ π u g a, key = .carry π u g a → a < 2 ^ layouts.keyWidth key)
    {i : ℕ} (kept : layouts.supportEmpty headConstant key = false)
    (cls : layouts.aliasIndex headClass key = some i) (common : i = 0 ∨ layouts.keyWidth key ≠ 1)
    (lane : ℕ) {v : ℕ} (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth key) :
    layouts.keyCoefficient points origin lane key v = classCoefficient (layouts.keyWidth key) i v := by
  cases key
  case head π u cin cout => exact heads.common π u cin cout i kept cls common lane v hv hlt
  case carry π u g a =>
    by_cases hπ : π < ports
    · exact layouts.carry_keyCoefficient_eq_class points origin lane headConstant headClass hπ
        (carry π u g a rfl) kept cls hv hlt
    · simp [keyWidth, EndpointKey.readDigit, pointerWidths, hπ, digitWidth] at hlt
      omega
  case address | word | flag | padding => simp [aliasIndex] at cls
  all_goals exact layouts.plain_keyCoefficient_eq_class points origin lane _ rfl cls hv hlt

/-- **On a one-bit digit, only a head read has a class other than zero.** -/
theorem head_of_aliasIndex {key : EndpointKey} {i : ℕ}
    (cls : layouts.aliasIndex headClass key = some i) (width : layouts.keyWidth key = 1)
    (nonzero : i ≠ 0) : ∃ π u cin cout, key = .head π u cin cout := by
  cases key
  case head π u cin cout => exact ⟨π, u, cin, cout, rfl⟩
  case carry =>
    simp only [aliasIndex, width, ↓reduceIte, Option.some.injEq] at cls
    exact absurd cls.symm nonzero
  case address | word | flag | padding => simp [aliasIndex] at cls
  all_goals exact absurd (layouts.plain_aliasIndex rfl cls).2 nonzero

/-- **Two kept reads of one digit and one class have the same coefficients.** -/
theorem keyCoefficient_eq_of_class
    (heads : layouts.HeadClassesRight points origin headConstant headClass)
    {k₁ k₂ : EndpointKey} {p : PointerOf} {u : ℕ}
    (r₁ : k₁.readDigit = some (p, u)) (r₂ : k₂.readDigit = some (p, u))
    (carry₁ : ∀ π u g a, k₁ = .carry π u g a → a < 2 ^ layouts.keyWidth k₁)
    (carry₂ : ∀ π u g a, k₂ = .carry π u g a → a < 2 ^ layouts.keyWidth k₂)
    {i : ℕ} (kept₁ : layouts.supportEmpty headConstant k₁ = false)
    (kept₂ : layouts.supportEmpty headConstant k₂ = false)
    (cls₁ : layouts.aliasIndex headClass k₁ = some i)
    (cls₂ : layouts.aliasIndex headClass k₂ = some i)
    (lane : ℕ) {v : ℕ} (hv : 0 < v) (hlt : v < 2 ^ layouts.keyWidth k₁) :
    layouts.keyCoefficient points origin lane k₁ v =
      layouts.keyCoefficient points origin lane k₂ v := by
  have hw : layouts.keyWidth k₁ = layouts.keyWidth k₂ := by
    rw [keyWidth_of_readDigit r₁, keyWidth_of_readDigit r₂]
  by_cases common : i = 0 ∨ layouts.keyWidth k₁ ≠ 1
  · rw [keyCoefficient_eq_class heads carry₁ kept₁ cls₁ common lane hv hlt,
      keyCoefficient_eq_class heads carry₂ kept₂ cls₂ (hw ▸ common) lane hv (hw ▸ hlt), hw]
  · simp only [not_or, not_not] at common
    obtain ⟨π, u₁, c, c', rfl⟩ := head_of_aliasIndex cls₁ common.2 common.1
    obtain ⟨π₂, u₂, e, e', rfl⟩ := head_of_aliasIndex cls₂ (hw ▸ common.2) common.1
    simp only [EndpointKey.readDigit, Option.some.injEq, Prod.mk.injEq] at r₁ r₂
    obtain ⟨rfl, rfl⟩ := r₁
    obtain ⟨h, rfl⟩ := r₂
    cases h
    exact heads.masks π _ c c' e e' i kept₁ kept₂ cls₁ cls₂ lane v hv hlt

variable (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- **The alias law of an endpoint shape under Rust's tests.** With Rust's support and alias
tests, a skipped digit read has the zero linear part, and the reads of one group share theirs.

Why each premise is there:
* `heads`: the head tests are inputs, so their facts are assumed.
* `carries`: a carry read's tests read its addend as a digit value. The read plan's carries
  have one (`FamilyReadPlan.addend_lt_of_mem_carries`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem aliasesShareLinearParts_of_classes (shape : EndpointShape ports)
    {places : List CyclePlace} {forms : ℕ} {flags : List ℕ} {cycleChunks : ℕ}
    (heads : layouts.HeadClassesRight points origin headConstant headClass)
    (carries : ∀ π u g a, (EndpointKey.carry π u g a, some (PointerOf.base π, u)) ∈
      shape.candidates places forms flags cycleChunks →
        a < 2 ^ layouts.keyWidth (.carry π u g a)) :
    AliasesShareLinearParts (layouts.supportEmpty headConstant) (layouts.aliasIndex headClass)
      (shape.candidates places forms flags cycleChunks)
      (layouts.keyLinear points origin words routes selector increment indicator draws) := by
  have bound : ∀ key d, (key, some d) ∈ shape.candidates places forms flags cycleChunks →
      ∀ π u g a, key = .carry π u g a → a < 2 ^ layouts.keyWidth key := by
    rintro key d hmem π u g a rfl
    obtain ⟨hd, -⟩ := shape.readDigit_of_mem_candidates hmem
    simp only [EndpointKey.readDigit, Option.some.injEq] at hd
    subst hd
    exact carries π u g a hmem
  apply aliasesShareLinearParts_of_pairs
  · rintro ⟨key, d⟩ hmem hsome skipped
    obtain ⟨⟨p, u⟩, rfl⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hd, valid⟩ := shape.readDigit_of_mem_candidates hmem
    refine layouts.keyLinear_eq_zero_of_coefficients points origin words routes selector
      increment indicator draws hd valid fun lane v hv hlt => ?_
    rw [← keyWidth_of_readDigit hd] at hlt
    exact keyCoefficient_eq_zero_of_skipped heads (bound _ _ hmem) skipped lane hv hlt
  · rintro k₁ k₂ ⟨p, u⟩ i h₁ h₂ kept₁ kept₂ cls₁ cls₂
    obtain ⟨r₁, valid⟩ := shape.readDigit_of_mem_candidates h₁
    obtain ⟨r₂, -⟩ := shape.readDigit_of_mem_candidates h₂
    refine layouts.keyLinear_eq_of_coefficients points origin words routes selector increment
      indicator draws r₁ r₂ valid fun lane v hv hlt => ?_
    rw [← keyWidth_of_readDigit r₁] at hlt
    exact keyCoefficient_eq_of_class heads r₁ r₂ (bound _ _ h₁) (bound _ _ h₂) kept₁ kept₂
      cls₁ cls₂ lane hv hlt

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
