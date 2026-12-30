import BinaryJoltQed.Piop.Stages.M.Tail.BytecodeCert
import BinaryJoltQed.Piop.Stages.M.Tail.RecordReduction

/-!
# `memory.bytecode` with the M record reduction is certified

When the M table has reserved ranks, `memory.bytecode` hosts the M record reduction
(`mRecordReductionGroup`) beside its native address batch
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:189-198`, the senders that
`memory_bytecode::verify::verify` hosts; the Keccak partitions before it are absent under
RV64IM). The configured stage with the `Advice` term and this hosted group is
`configuredBytecodeWithM`; with the member facts of `mRecordReductionMemberFacts` it is
certified (`configuredBytecodeWithM_cert`).

The merged batch has `n_bc = max b m` rounds, for `b = log K_bc` native rounds and
`m = log_records` record rounds, and both blocks end at the last round
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule`, lines 156-169). The record
reduction may be longer than the native batch: with `b = 2` and `m = 10` the merged batch has 10
rounds and the native block starts at round 8. The hosted batch expresses this case, so no
premise `m ≤ b` is needed. Round `j` has degree
`deg_bc j = max(2 [j ≥ n_bc − b], D [j ≥ n_bc − m])`, with `D = max(d + 1, 3)` for `d` pointer
digits and an idle block counted as degree `1`
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths`, lines 95-119).
Since `D ≥ 3`, `deg_bc j` is `D` in the last `m` rounds and `2` before them.

The error is `0` at the halt check, `1 / |F|` at the 18 bytecode coefficients, `1 / |F|` at the
batch coefficients and `deg_bc j / |F|` at round `j`: `(2 + ∑_{j < n_bc} deg_bc j) / |F|`
(`configuredBytecodeWithM_errBound`), which is
`(2 + 2 (n_bc − m) + m D) / |F|` (`configuredBytecodeWithM_errBound_eq`).

## Main definitions

* `configuredBytecodeWithM`: the RV64IM `memory.bytecode` with the M record reduction.
* `mBytecodeDegree`: the degree `deg_bc j` of round `j` of the merged batch.

## Main statements

* `configuredBytecodeWithM_cert`: the stage is certified, with no premise.
* `mBytecodeDegree_eq`, `sum_mBytecodeDegree`: `deg_bc j` is `D` in the last `m` rounds and `2`
  before them, so the degrees sum to `2 (n_bc − m) + m D`.
* `configuredBytecodeWithM_errBound`, `configuredBytecodeWithM_errBound_eq`,
  `configuredBytecodeWithM_errBound_of_le`: the error, in the sum form, in closed form, and when
  the record reduction is at least as long as the native batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer.Bridge
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} (view : BridgeView O) (certificate : PointerCertificateView view)
  (bitsOf : O.Data → BitTable view.admitted)

/-- **The RV64IM `memory.bytecode` with the M record reduction**: the halt check on the
configured rows, the draw of the 17 native coefficients and the `Advice` coefficient, then the
native address batch extended by the record reduction (`hostExtend`), both blocks at the tail of
`max b m` rounds. Its input claims are the configured input claims, with the claim `Advice(r₃)`
of `router.cycles`, and the record reduction's input `c_rec` at the run's gather weights; its
output claims are the true address claim, the vanishing bytecode mirror residuals and the
pointer claims at the record point.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:189-234` -/
def configuredBytecodeWithM :
    Stage O (ConfiguredBytecodeInput view.admitted Unit ×
        (MRecordWeights view × MRecordInput view certificate))
      (ConfiguredBytecodeOutput view.admitted Unit × MRecordOutput view certificate) :=
  configuredHostedBytecodeStage view.bytecode (rv64imAdvice view.bytecode) bitsOf
    (mRecordReductionGroup view certificate)

/-- **`memory.bytecode` with the M record reduction is certified**: from true input claims,
`c_rec` included, every honest run passes the halt check and accepts with the true address claim,
vanishing mirror residuals and true pointer claims at the record point; from false input claims
an accepting run ends with true output claims only through a bad draw of the coefficients or a
bad batch challenge. The record reduction's member facts hold with no premise
(`mRecordReductionMemberFacts`). -/
theorem configuredBytecodeWithM_cert :
    (configuredBytecodeWithM view certificate bitsOf).Cert :=
  configuredHostedBytecodeStage_cert view.bytecode (rv64imAdvice view.bytecode) bitsOf _
    (mRecordReductionMemberFacts view certificate)

/-- **The degree `deg_bc j` of round `j`** of the merged batch of `max b m` rounds: the larger of
the native degree `2`, from round `max b m − b` on, and the record degree `max(d + 1, 3)`, from
round `max b m − m` on, with `1` for an idle block.
`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths` (lines 95-119) -/
def mBytecodeDegree (j : Fin (max view.admitted.logKBytecode view.logRecords)) : ℕ :=
  max (paddedDegree _ (fun _ : Fin view.admitted.logKBytecode => 2) j)
    (paddedDegree _ (fun _ : Fin view.logRecords => mRecordReductionDegree view certificate) j)

/-- **The error of `memory.bytecode` with the M record reduction** is
`(2 + ∑_{j < n_bc} deg_bc j) / |F|` over the `n_bc = max b m` rounds: `1 / |F|` at the bytecode
coefficients, `1 / |F|` at the batch coefficients and `deg_bc j / |F|` at round `j`. -/
theorem configuredBytecodeWithM_errBound :
    (configuredBytecodeWithM view certificate bitsOf).errBound =
      (2 + ∑ j, (mBytecodeDegree view certificate j : ℝ≥0∞)) / Fintype.card F128 := by
  have split (S : ℝ≥0∞) : (Fintype.card F128 : ℝ≥0∞)⁻¹ + (1 + S) / Fintype.card F128 =
      (2 + S) / Fintype.card F128 := by
    rw [← one_add_one_eq_two, add_assoc, ENNReal.add_div (b := 1 + S), one_div]
  rw [configuredBytecodeWithM, configuredHostedBytecodeStage_errBound, hostExtend_errBound]
  exact split _

/-- **`deg_bc j` is `D` in the last `m` rounds and `2` before them**, for `D = max(d + 1, 3)`:
in the last `m` rounds `D ≥ 3` exceeds the native degree, and a round before them is in the
native block, since then `m < max b m = b`. -/
theorem mBytecodeDegree_eq (j : Fin (max view.admitted.logKBytecode view.logRecords)) :
    mBytecodeDegree view certificate j =
      if max view.admitted.logKBytecode view.logRecords - view.logRecords ≤ j.val then
        mRecordReductionDegree view certificate else 2 := by
  have hD : 3 ≤ mRecordReductionDegree view certificate := le_max_right _ _
  have hj := j.isLt
  unfold mBytecodeDegree paddedDegree
  dsimp only
  split_ifs <;> omega

/-- The sum of `D` over the last `m` of `N` rounds and `2` over the first `N − m`. -/
private theorem sum_range_tail (N m D : ℕ) (h : m ≤ N) :
    ∑ j ∈ Finset.range N, (if N - m ≤ j then D else 2) = 2 * (N - m) + m * D := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm m a, Finset.sum_range_add]
  have h₁ : ∑ j ∈ Finset.range a, (if a ≤ j then D else 2) = ∑ _j ∈ Finset.range a, 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj
      simp only [show ¬a ≤ j by omega, ↓reduceIte]
  have h₂ : ∑ k ∈ Finset.range m, (if a ≤ a + k then D else 2) = ∑ _k ∈ Finset.range m, D :=
    Finset.sum_congr rfl fun k _ => by simp only [Nat.le_add_right, ↓reduceIte]
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
    smul_eq_mul, smul_eq_mul, Nat.mul_comm a 2]

/-- **The degrees of the merged batch sum to `2 (n_bc − m) + m D`.** -/
theorem sum_mBytecodeDegree :
    ∑ j, mBytecodeDegree view certificate j =
      2 * (max view.admitted.logKBytecode view.logRecords - view.logRecords) +
        view.logRecords * mRecordReductionDegree view certificate := by
  simp only [mBytecodeDegree_eq]
  exact (Fin.sum_univ_eq_sum_range (fun j => if max view.admitted.logKBytecode view.logRecords -
      view.logRecords ≤ j then mRecordReductionDegree view certificate else 2) _).trans
    (sum_range_tail _ _ _ (le_max_right _ _))

/-- **The error of `memory.bytecode` with the M record reduction in closed form** is
`(2 + 2 (n_bc − m) + m D) / |F|` for `n_bc = max b m` and `D = max(d + 1, 3)`: degree `2` in
the `n_bc − m` rounds before the record block and `D` in its `m` rounds. -/
theorem configuredBytecodeWithM_errBound_eq :
    (configuredBytecodeWithM view certificate bitsOf).errBound =
      ((2 + 2 * (max view.admitted.logKBytecode view.logRecords - view.logRecords) +
        view.logRecords * mRecordReductionDegree view certificate : ℕ) : ℝ≥0∞) /
        Fintype.card F128 := by
  rw [configuredBytecodeWithM_errBound, ← Nat.cast_sum, sum_mBytecodeDegree, Nat.add_assoc]
  norm_cast

/-- **The error when the record reduction is at least as long as the native batch**,
`m ≥ b`, is `(2 + m D) / |F|`: every one of the `m` rounds has degree `D`. With `b = 2` and
`m = 10` the native block starts at round 8 and the error is `(2 + 10 D) / |F|`. -/
theorem configuredBytecodeWithM_errBound_of_le
    (h : view.admitted.logKBytecode ≤ view.logRecords) :
    (configuredBytecodeWithM view certificate bitsOf).errBound =
      ((2 + view.logRecords * mRecordReductionDegree view certificate : ℕ) : ℝ≥0∞) /
        Fintype.card F128 := by
  rw [configuredBytecodeWithM_errBound_eq, max_eq_right h, Nat.sub_self, Nat.mul_zero,
    Nat.add_zero]

end BinaryJoltQed.Piop.Stages
