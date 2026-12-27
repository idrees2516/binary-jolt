import BinaryJoltQed.Piop.Bigint.Defs.GatherWeight
import BinaryJoltQed.Piop.Bigint.Proofs.Terminal
import BinaryJoltQed.Piop.Binary.Proofs.Field
import BinaryJoltQed.Piop.Binary.Proofs.SuccinctWeight

/-!
# The registered gather weight is the membership weight's extension

Rust reads the `Imm` bit factor as a product over the six word-bit coordinates. That product
is the packed word row $\sum_b \mathrm{eq}(r, b) X^b$ (`packingProduct_eq`). So the tensors
that the record member reads are the registered weight, read at the word-bit point, plus the
coverage coefficient on live records (`weightTable_registeredMembership`). Rust's membership
weight at $\rho$ is then the extension of that record weight (`membershipWeight_registered`).

## Main statements

* `packingProduct_eq`: Rust's product form of the packed word row is the row.
* `RecordReduction.bitWeight_registeredWeight`: the registered weight at the word-bit point.
* `RecordReduction.weightTable_registeredMembership`: the registered tensors' record weights.
* `RecordReduction.membershipWeight_registered`: Rust's membership weight is the extension of
  the registered record weight.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (rawField wordBits)
open Binary (bitZeroAt packingAt)

open BF128Ghash in
/-- $X^0 = 1$. -/
private theorem rawField_one : rawField 1 = 1 := by
  apply eq_of_toQuot_eq
  rw [toQuot_one]
  simp only [toQuot, rawField, toBitVec_ofBitVec]
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Binary.toPoly_two_pow (by norm_num), pow_zero, map_one]

/-- $X^{\sum_k f_k} = \prod_k X^{f_k}$ when the sum is below 128. -/
private theorem rawField_two_pow_sum : ∀ {n : ℕ} (f : Fin n → ℕ), ∑ k, f k < 128 →
    rawField (2 ^ ∑ k, f k) = ∏ k, rawField (2 ^ f k)
  | 0, _, _ => by simp [rawField_one]
  | n + 1, f, h => by
    rw [Fin.sum_univ_succ] at h ⊢
    rw [Fin.prod_univ_succ, Binary.rawField_two_pow_add h,
      rawField_two_pow_sum (fun k => f k.succ) (by omega)]

/-- Bit $k$ of the number with base-two digits $x$ is digit $k$. -/
private theorem testBit_finFunction {n : ℕ} (x : Fin n → Fin 2) (k : Fin n) :
    (finFunctionFinEquiv x : ℕ).testBit k = decide ((x k : ℕ) = 1) := by
  have h : ((finFunctionFinEquiv.symm (finFunctionFinEquiv x)) k : ℕ) =
      (finFunctionFinEquiv x : ℕ) / 2 ^ (k : ℕ) % 2 := rfl
  rw [Equiv.symm_apply_apply] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]

/-- The factor of coordinate $k$ at digit $j$: $\mathrm{eq}(r_k, j)\, X^{j 2^k}$. -/
private def packingTerm (bitPoint : Fin wordBits → F128) (k : Fin wordBits) (j : Fin 2) : F128 :=
  (if (j : ℕ) = 1 then bitPoint k else 1 - bitPoint k) * rawField (2 ^ ((j : ℕ) * 2 ^ k.val))

/-- One term of the packed word row is the product of its coordinate factors. -/
private theorem packingAt_term (bitPoint : Fin wordBits → F128) (x : Fin wordBits → Fin 2) :
    cubeWeight bitPoint (finFunctionFinEquiv x : ℕ) * rawField (2 ^ (finFunctionFinEquiv x : ℕ)) =
      ∏ k, packingTerm bitPoint k (x k) := by
  have hLt : ∑ k, (x k : ℕ) * 2 ^ (k : ℕ) < 128 := by
    rw [← finFunctionFinEquiv_apply]
    exact lt_of_lt_of_le (finFunctionFinEquiv x).isLt (by decide)
  simp only [cubeWeight, testBit_finFunction]
  rw [finFunctionFinEquiv_apply, rawField_two_pow_sum _ hLt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [packingTerm]

/-- **Rust's product form of the packed word row is the row**: $\prod_j (1 + r_j (1 +
X^{2^j})) = \sum_{b < 64} \mathrm{eq}(r, b) X^b$.

Why it holds: $X^b$ is the product of $X^{2^j}$ over the set bits $j$ of $b$, as $b < 128$.
The sum of products then factors coordinate by coordinate. In characteristic two
$1 - r_j = 1 + r_j$.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::membership_factor` -/
theorem packingProduct_eq (bitPoint : Fin wordBits → F128) :
    packingProduct bitPoint = packingAt bitPoint := by
  rw [packingAt, ← Equiv.sum_comp finFunctionFinEquiv
    (fun b : Fin (2 ^ wordBits) => cubeWeight bitPoint b.val * rawField (2 ^ b.val))]
  simp only [packingAt_term]
  rw [← Fintype.prod_sum, packingProduct]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  simp only [packingTerm, Fin.val_zero, Fin.val_one, zero_mul, pow_zero, rawField_one, one_mul]
  simp only [zero_ne_one, ite_false, ite_true, CharTwo.sub_eq_add]
  ring

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The registered `Advice` weight read at the word-bit point**: $\mathrm{eq}(\tau, i)$ on
live records, times the bit-zero selector. -/
theorem bitWeight_adviceGatherWeight (tau : Fin R.logRecords → F128)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight (R.adviceGatherWeight tau) bitPoint record =
      (if record < R.live then cubeWeight tau record else 0) * bitZeroAt bitPoint := by
  unfold Binary.RecordReduction.bitWeight adviceGatherWeight
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ wordBits))]
  · simp [Binary.cubeWeight_zero, mul_comm]
  · intro bit _ hBit
    have hNe : bit.val ≠ 0 := fun h => hBit (Fin.ext h)
    simp [hNe]
  · simp

/-- **The registered `Imm` weight read at the word-bit point**: $\mathrm{eq}(\tau, i)$ on
live records, times the packed word row. -/
theorem bitWeight_immGatherWeight (tau : Fin R.logRecords → F128)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight (R.immGatherWeight tau) bitPoint record =
      (if record < R.live then cubeWeight tau record else 0) * packingAt bitPoint := by
  unfold Binary.RecordReduction.bitWeight immGatherWeight packingAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit _ => ?_
  have hBit : bit.val < 64 := bit.isLt
  by_cases h : record < R.live
  · simp only [h, hBit, and_self, ↓reduceIte]
    ring
  · simp [h]

/-- **The registered weight read at the word-bit point** is the mix of its two parts: $\mu_A
\gamma_A$ times the `Advice` part plus $\mu_I \gamma_I$ times the `Imm` part. -/
theorem bitWeight_registeredWeight (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    Binary.RecordReduction.bitWeight (R.registeredWeight gather draws) bitPoint record =
      draws.advice * gather.advice *
          Binary.RecordReduction.bitWeight (R.adviceGatherWeight gather.tau) bitPoint record +
        draws.imm * gather.imm *
          Binary.RecordReduction.bitWeight (R.immGatherWeight gather.tau) bitPoint record := by
  unfold Binary.RecordReduction.bitWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [registeredWeight]
  ring

/-- **The registered tensors weigh each record by the registered record weight**: $\beta$ plus
the registered weight at the word-bit point on a live record, and zero on a dead record.

How to read it: `weightTable` is the record weight that the record member's summand uses, for
the tensors that `RegisteredBigint::prepare` hands it. No premise is needed: both tensors lie
over the full record space, which is the shape `bigint_terminal` checks.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
theorem weightTable_registeredMembership (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) :
    R.weightTable draws (R.registeredMembership gather draws bitPoint) =
      R.registeredRecordWeight gather draws bitPoint := by
  funext record
  simp only [weightTable, registeredMembership, registeredRecordWeight, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, R.bitWeight_registeredWeight,
    R.bitWeight_adviceGatherWeight, R.bitWeight_immGatherWeight, packingProduct_eq]
  by_cases h : record.val < R.live
  · simp only [h, ↓reduceIte]
    ring
  · simp [h]

/-- **Rust's membership weight is the extension of the registered record weight** at $\rho$.

How to read it: the left side is what `bigint_terminal` computes from the registered tensors.
The right side is the multilinear extension at $\rho$ of $\beta$ on live records plus the
registered gather weight at the word-bit point. This is the analogue for Xbigint of
`Binary.BinaryView.multilinearAt_gatherWeight`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_terminal` -/
theorem membershipWeight_registered (gather : GatherDraws R) (draws : ClassDraws R)
    (bitPoint : Fin wordBits → F128) (point : Fin R.logRecords → F128) :
    R.membershipWeight draws (R.registeredMembership gather draws bitPoint) point =
      multilinearAt point (R.registeredRecordWeight gather draws bitPoint) := by
  rw [R.membershipWeight_eq, R.weightTable_registeredMembership]

end RecordReduction

end BinaryJoltQed.Piop.Bigint
