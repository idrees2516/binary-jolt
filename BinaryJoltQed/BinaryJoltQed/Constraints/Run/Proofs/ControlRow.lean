import BinaryJoltQed.Protocol.Constraints.Encoding
import BinaryJoltQed.Protocol.Constraints.Bitness

/-!
# A vanishing control row clears its control column

Lane row `i` for $1\le i\le 11$ adds the control column `i` of the routed witness with weight
$\theta^4$ to its `C` factor, and every other column it reads enters with weight $1$, $\theta$,
$\theta^2$ or $\theta^3$, or through the product $A\cdot B$. When every routed column at a cycle is
a bit, the field row $A\,B+C$ is a polynomial-basis word whose coefficient of $X^4$ is the control
bit. So a vanishing row forces the control column to zero, whatever the other columns hold.
Rust assigns these weights in `crates/binary-jolt-arith/src/rows/lane.rs:73-110`
(`lane_entry`, with `theta_power` at lines 39-46).

## Main statements

* `controlColumn_eq_zero_of_laneResidual`: a vanishing lane row `i` with $1\le i\le 11$ on a
  bit-valued routed witness clears control column `i`.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Encoding (theta ofBitVec_theta_pow)
open BinaryJoltQed.Protocol.Tables (bitHom)
open BF128Ghash (ConcreteBF128Ghash)

/-- The coefficient of $X^4$ of a field element in the polynomial basis. -/
private def coefficientFour (y : ConcreteBF128Ghash) : Bool := y.toBitVec.getLsbD 4

private theorem coefficientFour_add (y z : ConcreteBF128Ghash) :
    coefficientFour (y + z) = (coefficientFour y ^^ coefficientFour z) := by
  simp only [coefficientFour, BF128Ghash.toBitVec_add, BitVec.getLsbD_xor]

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem coefficientFour_zero : coefficientFour 0 = false := by
  simp only [coefficientFour, BF128Ghash.toBitVec_zero]
  rfl

private theorem coefficientFour_bitHom (x : ZMod 2) :
    coefficientFour (bitHom x : ConcreteBF128Ghash) = false := by
  rcases zmod_two_cases x with rfl | rfl
  · rw [map_zero, coefficientFour_zero]
  · rw [map_one, coefficientFour, BF128Ghash.toBitVec_one]
    rfl

private theorem coefficientFour_theta_pow (k : ℕ) (hk : k < 5) :
    coefficientFour (theta ^ k) = decide (k = 4) := by
  rw [← ofBitVec_theta_pow ⟨k, hk⟩, coefficientFour, BF128Ghash.toBitVec_ofBitVec]
  exact (by decide +kernel : ∀ i : Fin 5, (Lane.theta i.val).getLsbD 4 = decide (i.val = 4))
    ⟨k, hk⟩

private theorem coefficientFour_theta_pow_mul (k : ℕ) (hk : k < 4) (x : ZMod 2) :
    coefficientFour (theta ^ k * (bitHom x : ConcreteBF128Ghash)) = false := by
  rcases zmod_two_cases x with rfl | rfl
  · rw [map_zero, mul_zero, coefficientFour_zero]
  · rw [map_one, mul_one, coefficientFour_theta_pow k (by omega), decide_eq_false (by omega)]

private theorem coefficientFour_theta_four_mul (x : ZMod 2) :
    coefficientFour (theta ^ 4 * (bitHom x : ConcreteBF128Ghash)) = decide (x = 1) := by
  rcases zmod_two_cases x with rfl | rfl
  · rw [map_zero, mul_zero, coefficientFour_zero]
    rfl
  · rw [map_one, mul_one, coefficientFour_theta_pow 4 (by decide)]
    rfl

/-- **A vanishing control row clears its control column**: if every column of the routed witness
`Z` at cycle `j` is the image of a bit (`bitHom`) and lane row `i` with $1\le i\le 11$ vanishes
at `j`, then control column `i` of `Z` is zero at `j`. Only the coefficient of $X^4$ of the row is
read, so the other columns need not satisfy any relation. -/
theorem controlColumn_eq_zero_of_laneResidual {T : ℕ}
    (Z : Fin 448 → Fin T → ConcreteBF128Ghash)
    (z : Fin 448 → Fin T → ZMod 2) (j : Fin T) (bits : ∀ c, Z c j = bitHom (z c j))
    (i : Fin 64) (pos : i.val ≠ 0) (control : i.val < 12)
    (zero : Tables.laneResidual theta Z i j = 0) :
    Z ⟨i.val, by omega⟩ j = 0 := by
  have small : Tables.laneSmallC Z i j = Z ⟨i.val, by omega⟩ j :=
    ite_eq_left (show i.val < Lane.rightKeyBitColumn from control)
  have coefficient := congrArg coefficientFour zero
  have k1 := coefficientFour_theta_pow_mul 1 (by decide)
  rw [pow_one] at k1
  simp only [Tables.laneResidual, Tables.laneA, Tables.laneB, Tables.laneC, small,
    ite_eq_right pos, mul_zero, zero_mul, add_zero, bits, ← map_mul, coefficientFour_add,
    coefficientFour_bitHom, coefficientFour_zero, k1, coefficientFour_theta_pow_mul 2 (by decide),
    coefficientFour_theta_pow_mul 3 (by decide), coefficientFour_theta_four_mul,
    Bool.false_xor, decide_eq_false_iff_not] at coefficient
  rw [bits]
  rcases zmod_two_cases (z ⟨i.val, by omega⟩ j) with h | h
  · rw [h, map_zero]
  · exact absurd h coefficient
