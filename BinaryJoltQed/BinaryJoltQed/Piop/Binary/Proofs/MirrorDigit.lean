import BinaryJoltQed.Piop.Binary.Proofs.Pointer
import BinaryJoltQed.Protocol.Tables.OneHotMirror
import ArkLib.Data.MvPolynomial.Degrees
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# One digit's mirror check as a polynomial

This file turns the mirror check of one digit into a statement about one polynomial.

* The stored indicator table of a digit (`digitTable`) has the direct read as its multilinear
  extension (`eval_digitTable`), and the mirrored read as the same extension at $1 + q$
  (`eval_flip_digitTable`).
* The mirror residual of the table vanishes as a polynomial only for a one-hot digit
  (`mirrorResidual_ne_zero`).
* So a digit that is not one-hot passes the mirror check on at most $2w q^{n-1}$ of the $q^n$
  points, wherever its $w$ coordinates sit among the $n$ coordinates (`card_mirrorHolds_le`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open MvPolynomial Verifier.Transcript
open Integer (cubeWeight)

variable {width : ℕ}

/-- Bit $k$ of the index of a Boolean vector is its coordinate $k$. -/
theorem testBit_finFunctionFinEquiv {n : ℕ} (vertex : Fin n → Fin 2) (k : Fin n) :
    (finFunctionFinEquiv vertex).val.testBit k.val = decide (vertex k = 1) := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv vertex) k
  rw [Equiv.symm_apply_apply] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by
    rw [← h]
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩)

/-- **The stored indicator table of a digit**, on Boolean vectors of the digit's width: the
stored indicator of the vector's index. -/
def digitTable (stored : Fin (2 ^ width) → F128) : (Fin width → Fin 2) → F128 :=
  fun vertex => stored (finFunctionFinEquiv vertex)

/-- The cycle weight of a vector's index is ArkLib's equality weight of the vector. -/
theorem cubeWeight_eq_eqTilde (point : Fin width → F128) (vertex : Fin width → Fin 2) :
    cubeWeight point (finFunctionFinEquiv vertex).val = eqTilde (vertex : Fin width → F128) point := by
  unfold cubeWeight eqTilde
  rw [eqPolynomial_expanded]
  simp only [map_prod, map_add, map_mul, map_sub, map_one, eval_C, eval_X]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [testBit_finFunctionFinEquiv]
  generalize vertex k = bit
  fin_cases bit <;> simp

/-- **The direct read is the table's extension**: $D(q) = \tilde e(q)$. -/
theorem eval_digitTable (point : Fin width → F128) (stored : Fin (2 ^ width) → F128) :
    eval point (MLE (digitTable stored)) = storedRead (cubeWeight point) stored := by
  rw [MLE_eval, storedRead, ← finFunctionFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun vertex _ => ?_
  rw [cubeWeight_eq_eqTilde]
  rfl

/-- **The two spellings of a reflected value agree**: for $v < 2^w$, flipping the low $w$ bits
gives $2^w - 1 - v$. The binary pointer writes the mirror as `value ^^^ (2 ^ w - 1)`
(`DigitPointer.mirroredRead`), and the integer bridge writes it as `2 ^ w - 1 - j`
(`Integer.Bridge.PointerCertificateView.valueWeight`). -/
theorem xor_two_pow_sub_one {width value : ℕ} (h : value < 2 ^ width) :
    value ^^^ (2 ^ width - 1) = 2 ^ width - 1 - value := by
  have hNot := BitVec.toNat_not (x := BitVec.ofNat width value)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hNot
  rw [← hNot]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, BitVec.testBit_toNat,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  by_cases hk : k < width
  · simp [hk]
  · have hHigh : value.testBit k = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (not_lt.mp hk)))
    simp [hk, hHigh]

/-- Reflecting a value complements the point: $\mathrm{eq}(q, v \oplus (2^w - 1)) =
\mathrm{eq}(1 + q, v)$ in characteristic two. -/
theorem cubeWeight_xor_mask (point : Fin width → F128) (value : ℕ) :
    cubeWeight point (value ^^^ (2 ^ width - 1)) = cubeWeight (fun k => 1 + point k) value := by
  unfold cubeWeight
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true k.isLt]
  cases value.testBit k <;> simp [CharTwo.sub_eq_add, CharTwo.add_cancel_left]

/-- Evaluating after `flip` evaluates at the complemented point. -/
theorem eval_flip {n : ℕ} (point : Fin n → F128) (p : MvPolynomial (Fin n) F128) :
    eval point (OneHotMirror.flip p) = eval (fun k => 1 + point k) p := by
  have hComp : (aeval (R := F128) point).comp OneHotMirror.flip =
      aeval (fun k => 1 + point k) := by
    ext1 k
    simp [OneHotMirror.flip]
  exact DFunLike.congr_fun hComp p

/-- **The mirrored read is the flipped extension**: $\bar D(q) = \tilde e(1 + q)$. -/
theorem eval_flip_digitTable (point : Fin width → F128) (stored : Fin (2 ^ width) → F128) :
    eval point (OneHotMirror.flip (MLE (digitTable stored))) =
      storedRead (fun value => cubeWeight point (value ^^^ (2 ^ width - 1))) stored := by
  rw [eval_flip, eval_digitTable]
  simp only [storedRead, cubeWeight_xor_mask]

/-- **The mirror residual at a point** is $D(q)\,\bar D(q) - \prod_h q_h (1 + q_h)$. -/
theorem eval_mirrorResidual (point : Fin width → F128) (stored : Fin (2 ^ width) → F128) :
    eval point (OneHotMirror.mirrorResidual (digitTable stored)) =
      storedRead (cubeWeight point) stored *
          storedRead (fun value => cubeWeight point (value ^^^ (2 ^ width - 1))) stored -
        Protocol.mirrorTarget point := by
  rw [OneHotMirror.mirrorResidual, map_sub, map_mul, eval_digitTable, eval_flip_digitTable,
    Protocol.mirrorTarget_eq_eval_target]

/-- **Only a one-hot digit has a zero mirror residual.** If no value $v < 2^w$ makes the stored
indicators the indicator of $v$, the residual polynomial is nonzero. -/
theorem mirrorResidual_ne_zero (stored : Fin (2 ^ width) → F128)
    (hNot : ¬ ∃ value < 2 ^ width, ∀ entry, stored entry = if entry.val = value then 1 else 0) :
    OneHotMirror.mirrorResidual (digitTable stored) ≠ 0 := by
  intro hZero
  obtain ⟨vertex, hVertex⟩ :=
    (OneHotMirror.mirror_iff (digitTable stored)).mp (sub_eq_zero.mp hZero)
  refine hNot ⟨(finFunctionFinEquiv vertex).val, (finFunctionFinEquiv vertex).isLt, fun entry => ?_⟩
  have h := congrFun hVertex (finFunctionFinEquiv.symm entry)
  simp only [digitTable, Equiv.apply_symm_apply, OneHotMirror.indicator,
    Equiv.symm_apply_eq] at h
  rw [h]
  simp only [Fin.ext_iff]

/-- **A digit that is not one-hot rarely passes its mirror check.** Place the digit's $w$
coordinates at positions `coordinate` among $n$ coordinates. Then the check
$D \bar D = \prod_h q_h (1 + q_h)$ holds on at most $2w q^{n-1}$ of the $q^n$ points.

How to read it: the count is multiplied by $q$ to stay in the natural numbers. -/
theorem card_mirrorHolds_le {n : ℕ} (coordinate : Fin width → Fin n)
    (hInjective : Function.Injective coordinate) (stored : Fin (2 ^ width) → F128)
    (hNot : ¬ ∃ value < 2 ^ width, ∀ entry, stored entry = if entry.val = value then 1 else 0) :
    (Finset.univ.filter fun point : Fin n → F128 =>
      storedRead (cubeWeight (point ∘ coordinate)) stored *
          storedRead (fun value => cubeWeight (point ∘ coordinate) (value ^^^ (2 ^ width - 1)))
            stored =
        Protocol.mirrorTarget (point ∘ coordinate)).card * Fintype.card F128 ≤
      2 * width * Fintype.card F128 ^ n := by
  classical
  set p := rename coordinate (OneHotMirror.mirrorResidual (digitTable stored))
  have hp : p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective coordinate hInjective)).mpr (mirrorResidual_ne_zero stored hNot)
  have hResidual : (OneHotMirror.mirrorResidual (digitTable stored)).totalDegree ≤ 2 * width := by
    have h := totalDegree_le_card_mul_of_mem_restrictDegree _ 2
      ((mem_restrictDegree_iff_degreeOf_le _ _).mpr
        (OneHotMirror.degreeOf_mirrorResidual_le (digitTable stored)))
    rw [Fintype.card_fin] at h
    omega
  have hDegree : p.totalDegree ≤ 2 * width := (totalDegree_rename_le _ _).trans hResidual
  have bound := schwartz_zippel_counting p hp (fun _ => Finset.univ) (2 * width)
    (Fintype.card F128) hDegree (fun _ => le_rfl)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Finset.prod_const, Fintype.card_fin] at bound
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun point hPoint => ?_)) bound
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPoint ⊢
  change eval point (rename coordinate (OneHotMirror.mirrorResidual (digitTable stored))) = 0
  rw [eval_rename, eval_mirrorResidual, hPoint, sub_self]

end BinaryJoltQed.Piop.Binary
