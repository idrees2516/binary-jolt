import BinaryJoltQed.Constraints.Run.Defs.Routes
import BinaryJoltQed.Protocol.Constraints.Bitness
import BinaryJoltQed.Protocol.Constraints.Encoding
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The packed lane equation clears the crossing control bit

Row 4 of the packed lane equation combines five lane rows with the weights $1, \theta, \ldots,
\theta^4$ over $\mathbb F_{2^{128}}$ with $\theta = X$. When every routed column is a bit, bit 4
of the packed value is the routed column of control bit 3 (`crossingColumn`), since every other
summand has degree below 4 in $X$. A vanishing residual therefore clears that column. Rust lays
out the lane blocks in `crates/binary-jolt-arith/src/words/lane.rs:11-19` and names the control
bit in `crates/binary-jolt-arith/src/decode.rs::CrossingControl`.

## Main statements

* `packedCrossing`: a vanishing row-4 lane residual of a bit-valued routed witness clears the
  crossing control column.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **Bit four of the packed lane equation is the crossing control column**: if every column of
the routed witness `Z` is a bit at cycle `j` and the lane residual of row 4 vanishes there, then
the column of control bit 3 (`crossingColumn`) is zero at `j`. Under Zicclsm that column is the
crossing bit plus both record counts, so this is the parity check of the crossing records. -/
theorem packedCrossing {T : ℕ} (Z : Fin 448 → Fin T → F128) (j : Fin T)
    (bits : ∀ c, Tables.IsBit (Z c j))
    (zero : Tables.laneResidual Encoding.theta Z 4 j = 0) :
    Z ⟨crossingColumn, by decide⟩ j = 0 := by
  let fourth := fun x : F128 => x.toBitVec.getLsbD 4
  have low (x : F128) (hx : Tables.IsBit x) : fourth x = false := by
    rcases hx with rfl | rfl <;> decide
  have coeff (k : Fin 5) (x : F128) (hx : Tables.IsBit x) :
      fourth (Encoding.theta ^ k.val * x) = (decide (k.val = 4) && decide (x = 1)) := by
    rw [← Encoding.ofBitVec_theta_pow]
    rcases hx with rfl | rfl
    · simp [low 0 (Or.inl rfl)]
    · rw [mul_one]
      fin_cases k <;> decide
  have prod : Tables.IsBit (Z 68 j * Z 132 j) := by
    rcases bits 68 with h | h <;> simp [h, Tables.IsBit]
    exact bits 132
  change Z 68 j * (Z 132 j + Encoding.theta ^ 4 * 0 * Z 12 j) +
    (Z 196 j + Encoding.theta * Z 260 j + Encoding.theta ^ 2 * Z 324 j +
      Encoding.theta ^ 3 * Z 388 j + Encoding.theta ^ 4 * Z 4 j) = 0 at zero
  rw [mul_zero, zero_mul, add_zero] at zero
  have component := congrArg fourth zero
  have add (x y : F128) : fourth (x + y) = (fourth x ^^ fourth y) := by
    simp [fourth, BF128Ghash.toBitVec_add]
  have weighted (k : ℕ) (hk : k < 5) (c : Fin 448) :
      fourth (Encoding.theta ^ k * Z c j) = (decide (k = 4) && decide (Z c j = 1)) :=
    coeff ⟨k, hk⟩ _ (bits c)
  have linear := weighted 1 (by decide) 260
  rw [pow_one] at linear
  rcases bits 4 with h | h
  · exact h
  · simp only [add, low _ prod, low _ (bits 196), linear, low 0 (Or.inl rfl)] at component
    rw [weighted 2 (by decide), weighted 3 (by decide), weighted 4 (by decide)] at component
    simp [h] at component

end BinaryJoltQed.Constraints.Run
