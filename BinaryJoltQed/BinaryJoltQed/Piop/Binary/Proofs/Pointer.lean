import BinaryJoltQed.Piop.Binary.Defs.Pointer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# One-hot digits: the pointer factor and the certificate

This file proves what one-hot digits give the verifier.

* When the digits name a cycle $p$, a read of each digit picks the coefficient of the digit of
  $p$ (`storedRead_of_encodes`), and the product of the direct reads at $r$ is
  $\mathrm{eq}(r, p)$ (`digitProduct_of_encodes`).
* The certificate then holds at every point, provided every dead record names cycle zero
  (`certified_of_encodes`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)

variable {O : OracleBundle} {logT : ℕ}

/-- **A read of a one-hot digit is the coefficient of the digit**: if the stored indicator of
value $v$ is one exactly when $v$ is the digit, the read picks that digit's coefficient. -/
theorem storedRead_of_encodes {width digit : ℕ} (hDigit : digit < 2 ^ width)
    {stored : Fin (2 ^ width) → F128}
    (hStored : ∀ value, stored value = if value.val = digit then 1 else 0)
    (coefficient : ℕ → F128) :
    storedRead coefficient stored = coefficient digit := by
  simp only [storedRead, hStored, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨digit, hDigit⟩ : Fin (2 ^ width))
    (fun value _ hne => ite_eq_right fun h => hne (Fin.ext h))
    (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left rfl]

/-- **A digit and its reflection weigh to the mirror target**:
$\mathrm{eq}(q, v)\,\mathrm{eq}(q, v \oplus (2^w - 1)) = \prod_h q_h (1 + q_h)$ in
characteristic two. -/
theorem mirror_product {width : ℕ} (q : Fin width → F128) (digit : ℕ) :
    cubeWeight q digit * cubeWeight q (digit ^^^ (2 ^ width - 1)) = Protocol.mirrorTarget q := by
  unfold cubeWeight Protocol.mirrorTarget
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true k.isLt]
  cases digit.testBit k <;> simp [CharTwo.sub_eq_add, mul_comm]

namespace DigitLayout

variable (layout : DigitLayout logT)

/-- Flattening the digit chunks gives the cycle coordinates, low digit first. -/
def coordinates : (Σ digit, Fin (layout.width digit)) ≃ Fin logT :=
  finSigmaFinEquiv.trans (finCongr layout.covers)

/-- A digit starts at the sum of the earlier widths, as a sum over `Fin`. -/
theorem start_eq (digit : Fin layout.digitCount) :
    layout.start digit = ∑ j : Fin digit.val, layout.width (Fin.castLE digit.isLt.le j) := by
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE digit.isLt.le j)
    (fun j _ => Finset.mem_Iio.mpr j.isLt)
    (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val layout.digitCount) h)) ?_ (fun _ _ => rfl)
  exact fun i hi => ⟨⟨i, show i < digit from Finset.mem_Iio.mp hi⟩, Finset.mem_univ _, rfl⟩

/-- Coordinate $j$ of a digit is cycle bit $\mathrm{start} + j$. -/
theorem coordinate_val (digit : Fin layout.digitCount) (j : Fin (layout.width digit)) :
    (layout.coordinates ⟨digit, j⟩).val = layout.start digit + j.val := by
  simp [coordinates, finSigmaFinEquiv_apply, start_eq]

/-- The chunk point of a digit is the restriction of the point to the digit's coordinates. -/
theorem chunk_eq (point : Fin logT → F128) (digit : Fin layout.digitCount)
    (j : Fin (layout.width digit)) :
    layout.chunkPoint point digit j = point (layout.coordinates ⟨digit, j⟩) := by
  have h := (layout.coordinates ⟨digit, j⟩).isLt
  rw [coordinate_val] at h
  rw [chunkPoint, Integer.Records.subPoint, dite_eq_left h]
  exact congrArg point (Fin.ext (layout.coordinate_val _ _).symm)

/-- **The digit weights multiply to the cycle weight**:
$\prod_u \mathrm{eq}(r_u, p_u) = \mathrm{eq}(r, p)$ for the digits $p_u$ of $p$. -/
theorem prod_cubeWeight_digitOf (point : Fin logT → F128) (cycle : ℕ) :
    ∏ digit, cubeWeight (layout.chunkPoint point digit) (layout.digitOf cycle digit) =
      cubeWeight point cycle := by
  unfold cubeWeight
  rw [← layout.coordinates.prod_comp (fun k => if cycle.testBit k then point k else 1 - point k),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun digit _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [digitOf, coordinate_val, chunk_eq, Nat.testBit_mod_two_pow, decide_eq_true j.isLt,
    Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm j.val]

end DigitLayout

namespace DigitPointer

variable (pointer : DigitPointer O logT)

/-- **The pointer factor of encoded digits**: when the digits of a record name the cycle $p$,
the product of its direct reads at the point $r$ is $\mathrm{eq}(r, p)$. -/
theorem digitProduct_of_encodes (data : O.Data) (logRecords : ℕ) (cycle : ℕ → ℕ)
    (hEncodes : pointer.Encodes data logRecords cycle) (point : Fin logT → F128)
    (record : ℕ) (hRecord : record < 2 ^ logRecords) :
    pointer.digitProduct data point record = cubeWeight point (cycle record) := by
  obtain ⟨-, hStored⟩ := hEncodes record hRecord
  have hRead (digit : Fin pointer.layout.digitCount) :
      pointer.directRead data point digit record =
        cubeWeight (pointer.layout.chunkPoint point digit)
          (pointer.layout.digitOf (cycle record) digit) :=
    storedRead_of_encodes (Nat.mod_lt _ (Nat.two_pow_pos _)) (hStored digit) _
  simp only [digitProduct, hRead]
  exact pointer.layout.prod_cubeWeight_digitOf point (cycle record)

/-- **Encoded digits pass the certificate**: if the digits name cycles inside the trace, with
cycle zero on every dead record, the certificate residual vanishes at every point for every
draw. -/
theorem certified_of_encodes (data : O.Data) (logRecords live : ℕ) (cycle : ℕ → ℕ)
    (hEncodes : pointer.Encodes data logRecords cycle)
    (hDead : ∀ record, live ≤ record → cycle record = 0) (point : Fin logT → F128) :
    pointer.Certified data point logRecords live := by
  intro draws record
  obtain ⟨-, hStored⟩ := hEncodes record.val record.isLt
  have hMirror (digit : Fin pointer.layout.digitCount) :
      Protocol.mirrorTarget (pointer.layout.chunkPoint point digit) +
        pointer.directRead data point digit record *
          pointer.mirroredRead data point digit record = 0 := by
    have hDigit : pointer.layout.digitOf (cycle record) digit < 2 ^ pointer.layout.width digit :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [directRead, mirroredRead, storedRead_of_encodes hDigit (hStored digit)]
    rw [mirror_product, CharTwo.add_self_eq_zero]
  simp only [residual, hMirror, mul_zero, Finset.sum_const_zero, zero_add]
  by_cases hLive : record.val < live
  · rw [ite_eq_left hLive, CharTwo.add_self_eq_zero, zero_mul]
  · have hZero := hDead record.val (not_lt.mp hLive)
    have hPad : pointer.paddingRead data (pointer.layout.paddingOf draws) record = 0 := by
      simp [paddingRead, hStored, hZero, DigitLayout.digitOf, CharTwo.add_self_eq_zero]
    rw [hPad, mul_zero]

end DigitPointer

end BinaryJoltQed.Piop.Binary
