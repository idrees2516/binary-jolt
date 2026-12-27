import BinaryJoltQed.Spec.Full.Defs.Index

/-!
# The untrusted advice region of an epoch-1 statement

Untrusted advice is a byte string that the prover places in RAM before the run starts. The
verifier fixes only the region: its start word, its capacity and the byte length. The prover
commits to the bytes, and the proof shows that the run starts from a memory holding them.

This module defines the region and the checks that a registration makes on it. Advice needs a
committed program on a route that supports it. A route that requires advice rejects a proof
without it.

## Main definitions

* `AdviceShape`: the full-statement type `Full.AdviceShape`, reused here.
* `AdviceShape.InRam`: the region ends inside RAM.
* `AdviceAdmitted`: the registration accepts the presence or absence of advice.

## Main results

* `programMode_of_route`: every route other than `single` needs a committed program.
* `programMode_of_requiresAdvice`, `programMode_of_supportsSingleAdvice`,
  `programMode_of_isAdvisedSingle`: the same for the three route predicates.
* `route_ne_advisedChunks`: only the advised scope reaches the chunked route.
* `AdviceAdmitted.programMode`: admitted advice implies a committed registration.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### The advice region -/

/-- The region of RAM that holds the untrusted advice of one execution. It is the
full-statement type `Full.AdviceShape`, which this module reuses.

The region starts at word `startWord` and spans `capacityBytes` bytes. The advice fills its first
`byteLength` bytes. The other fields are the checks of `AdviceRegion::new`: the advice is not
empty and fits the capacity, the capacity is a power of two of at least one word, the start is
aligned to the capacity, and the opened table has at most `2^22` words.
`Full.AdviceShape.logWords` is the word exponent of the opened table.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
abbrev AdviceShape : Type := Full.AdviceShape

/-- The advice region ends inside the `2^logKRam` words of RAM. The region spans
`capacityBytes / 8` words from `startWord`.

Read `advice.InRam logKRam`. Rust adds in 64-bit words and rejects an overflow. The sum here is
in naturals. Shape admission bounds `logKRam` by 32, so an overflowing sum fails here too. Rust
checks both advice regions of the memory layout. The trusted region and an unused untrusted
region come from the statement, so the instance checks them.

`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::aligned_capacity_words` -/
def AdviceShape.InRam (advice : AdviceShape) (logKRam : ℕ) : Prop :=
  advice.startWord.toNat + advice.capacityBytes.toNat / 8 ≤ 2 ^ logKRam

instance (advice : AdviceShape) (logKRam : ℕ) : Decidable (advice.InRam logKRam) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-! ### Admission by the registration -/

/-- The registration accepts the advice of a statement, or its absence.

With advice, three checks apply. The program is committed, because Rust scopes advice to a
committed key. The route supports one advised execution. The capacity is within the advice cap of
the statement caps. Without advice, the route must not require it.

Read `AdviceAdmitted r mode advice` with `mode` the program mode of the statement.

`crates/binary-jolt-verifier/src/advice/mod.rs::scoped_row_for_entry`,
`crates/binary-jolt-verifier/src/advice/mod.rs::VerifierPreprocessing::check_advice_profile`,
`descriptor/production.rs::RegistrationDescriptor::validate_statement_caps` -/
def AdviceAdmitted (r : Full.Epoch1.Registration) (mode : Full.ProgramMode) :
    Option AdviceShape → Prop
  | some advice =>
    mode = .committed ∧ r.supportsSingleAdvice = true ∧
      advice.capacityBytes.toNat ≤ r.statementCaps.adviceBytesMax
  | none => r.requiresAdvice = false

instance (r : Full.Epoch1.Registration) (mode : Full.ProgramMode) :
    (advice : Option AdviceShape) → Decidable (AdviceAdmitted r mode advice)
  | some _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | none => inferInstanceAs (Decidable (_ = _))

/-! ### Routes and program modes -/

/-- Every route other than `single` needs a committed program. A public program therefore has the
route `single` or no route at all. -/
theorem programMode_of_route {r : Full.Epoch1.Registration} {route : Full.Route}
    (h : r.route = some route) (hroute : route ≠ .single) : r.programMode = .committed := by
  unfold Full.Epoch1.Registration.route at h
  split at h <;> (try split_ifs at h with hc) <;> simp_all

/-- A route that requires advice needs a committed program. -/
theorem programMode_of_requiresAdvice {r : Full.Epoch1.Registration}
    (h : r.requiresAdvice = true) : r.programMode = .committed := by
  simp only [Full.Epoch1.Registration.requiresAdvice, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> exact programMode_of_route h (by decide)

/-- A route that supports one advised execution needs a committed program. On the route `single`
the registration asks for this directly. -/
theorem programMode_of_supportsSingleAdvice {r : Full.Epoch1.Registration}
    (h : r.supportsSingleAdvice = true) : r.programMode = .committed := by
  unfold Full.Epoch1.Registration.supportsSingleAdvice at h
  split at h
  · exact programMode_of_route (by assumption) (by decide)
  · exact programMode_of_route (by assumption) (by decide)
  · exact programMode_of_route (by assumption) (by decide)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  · simp at h

/-- The Node route `AdvisedSingle` needs a committed program. -/
theorem programMode_of_isAdvisedSingle {r : Full.Epoch1.Registration}
    (h : r.isAdvisedSingle = true) : r.programMode = .committed := by
  simp only [Full.Epoch1.Registration.isAdvisedSingle, beq_iff_eq] at h
  exact programMode_of_route h (by decide)

/-- Only the advised continuation scope reaches the chunked route. -/
theorem route_ne_advisedChunks {r : Full.Epoch1.Registration}
    (h : r.continuationScope ≠ .advised) : r.route ≠ some .advisedChunks := by
  unfold Full.Epoch1.Registration.route
  cases hs : r.continuationScope with
  | singleOnly => simp
  | advised => exact absurd hs h
  | singleAdvised => split_ifs <;> simp

/-- Admitted advice comes with a committed registration. -/
theorem AdviceAdmitted.programMode {r : Full.Epoch1.Registration} {mode : Full.ProgramMode}
    {advice : AdviceShape} (h : AdviceAdmitted r mode (some advice)) :
    r.programMode = .committed :=
  programMode_of_supportsSingleAdvice h.2.1

end BinaryJoltQed.Spec.Full.Epoch1
