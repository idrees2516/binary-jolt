import BinaryJoltQed.Piop.Bigint.Defs.Spans
import BinaryJoltQed.Spec.Full.Defs.Header

/-!
# Size bounds of the Xbigint record reads

Rust computes the record reads with machine words. This module bounds the sizes those reads
meet, so that the model's unbounded arithmetic gives Rust's values.

The stored indicators of a pointer number fewer than $2^{\log T}$. An admitted trace has
$\log T \le 31$. So every offset range of a packed read is shorter than $2^{64}$.

Rust's `block_log` caps the exponent of a block that starts at zero at 63. The model's
`blockLog` drops the cap. The cap never binds on a range shorter than $2^{64}$, so the two agree
on every range that the packed reads use.

## Main statements

* `sum_two_pow_sub_one_lt`: a sum of $2^{w_i} - 1$ is below $2^{\sum_i w_i}$.
* `RecordReduction.indicatorCount_lt`: the stored indicators number fewer than $2^{\log T}$.
* `logT_le_of_traceAdmitted`: an admitted trace exponent is at most 31.
* `cappedBlockLog`, `cappedBlockLog_eq_blockLog`: Rust's capped block exponent agrees with
  `blockLog` on ranges shorter than $2^{64}$.
* `RecordReduction.cappedBlockLog_eq_of_le`: so it does on the ranges of the packed reads.
-/

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript

/-- **A sum of $2^{w_i} - 1$ is below $2^{\sum_i w_i}$.**

How to read it: the stored indicators of the digits number fewer than the cycles they cover. -/
theorem sum_two_pow_sub_one_lt {ι : Type*} (s : Finset ι) (w : ι → ℕ) :
    ∑ i ∈ s, (2 ^ w i - 1) < 2 ^ ∑ i ∈ s, w i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ w a = d + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hd, Nat.add_sub_cancel]
  generalize ∑ i ∈ s, (2 ^ w i - 1) = rest at ih ⊢
  calc d + rest < d * rest + d + rest + 1 := by omega
    _ = (d + 1) * (rest + 1) := by ring
    _ ≤ (d + 1) * 2 ^ ∑ i ∈ s, w i := Nat.mul_le_mul_left _ ih

/-- **An admitted trace exponent is at most 31**, Rust's `LOG_T_MAX`.

Why the premise: the registration rejects a larger trace exponent before it reads the mask.
`descriptor/domain.rs::RegistrationDescriptor::check_trace_exponent`,
`crates/binary-jolt-verifier/src/statement.rs::LOG_T_MAX` -/
theorem logT_le_of_traceAdmitted {r : Full.Epoch1.Registration} {logT : ℕ}
    (h : r.traceAdmitted logT = true) : logT ≤ Full.logTMax := by
  simp only [Full.Epoch1.Registration.traceAdmitted, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **Rust's exponent of the next aligned block**, with its cap: a range that starts at zero takes
at most 63, Rust's `usize::BITS - 1`.

How to read it: `blockLog` is the same exponent without the cap.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::block_log` -/
noncomputable def cappedBlockLog (start stop : ℕ) : ℕ :=
  min (if start = 0 then 63 else multiplicity 2 start) (Nat.log 2 (stop - start))

private theorem log_two_le_63 {n : ℕ} (h : n < 2 ^ 64) : Nat.log 2 n ≤ 63 := by
  by_contra hc
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hc
  have h1 := Nat.pow_log_le_self 2 hn
  have h2 : 2 ^ 64 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The cap never binds below $2^{64}$**: Rust's capped exponent is `blockLog`.

Why the premise: a range that ends below $2^{64}$ is shorter than $2^{64}$. So its largest
block exponent is at most 63. Rust's ranges end below $2^{64}$, as `usize` values.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::block_log` -/
theorem cappedBlockLog_eq_blockLog {start stop : ℕ} (h : stop < 2 ^ 64) :
    cappedBlockLog start stop = blockLog start stop := by
  have hlog := log_two_le_63 (lt_of_le_of_lt (Nat.sub_le stop start) h)
  unfold cappedBlockLog blockLog
  split_ifs <;> omega

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The stored indicators number fewer than $2^{\log T}$.**

Why: digit $i$ stores $2^{w_i} - 1$ indicators, and the digit widths $w_i$ add up to $\log T$.
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::committed_bits` -/
theorem indicatorCount_lt : R.indicatorCount < 2 ^ R.logT := by
  unfold indicatorCount
  exact (sum_two_pow_sub_one_lt _ _).trans_eq (congrArg (2 ^ ·) R.pointer.covers)

/-- **On the ranges of the packed reads, the cap never binds.**

Read it as: if the trace exponent is at most 64, Rust's capped exponent is `blockLog` on every
range that ends at or before the last stored indicator. Every block range of `packedRead` does.

Why the premise: an admitted trace has $\log T \le 31$, by `logT_le_of_traceAdmitted`.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::block_log`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem cappedBlockLog_eq_of_le (hT : R.logT ≤ 64) {start stop : ℕ}
    (h : stop ≤ R.indicatorCount) : cappedBlockLog start stop = blockLog start stop :=
  cappedBlockLog_eq_blockLog (lt_of_le_of_lt h (lt_of_lt_of_le R.indicatorCount_lt
    (Nat.pow_le_pow_right (by norm_num) hT)))

end RecordReduction

end BinaryJoltQed.Piop.Bigint
