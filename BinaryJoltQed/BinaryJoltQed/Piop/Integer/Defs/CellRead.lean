import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weights that read addressed cells

The verifier turns a claim on logical bits into a tensor claim on the committed table by moving
the weight of each bit onto the committed cell that stores it
(`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims`). Paired with the committed
cells, such a weight is the sum of the bits' weights times the cells at their addresses. This
file states that identity once, over any table of cells, so that the stage model and the
configured placement both read their advice claims through it.

## Main definitions

* `Integer.cellRead`: the cell at an address, zero when there is no address or it is off the table.
* `Integer.addressedWeight`: the cell weight that puts the weight of each index on its address.

## Main statements

* `Integer.sum_addressedWeight_mul`: pairing an addressed weight with the cells reads each index's
  cell with its weight.
-/

namespace BinaryJoltQed.Piop.Integer

variable {R : Type*} [CommSemiring R] {m n : ℕ}

/-- **The cell at an address** $(j, z)$ of the table `cells`: zero when the address is missing,
as for a rank without storage, or lies off the table. -/
def cellRead (cells : Fin m → Fin n → R) (address : Option (ℕ × ℕ)) : R :=
  ∑ j, ∑ z, if address = some (j.val, z.val) then cells j z else 0

/-- **The addressed cell weight** at cycle $j$ and column $z$: the sum of the weights of the
indices in `s` whose address is $(j, z)$. -/
def addressedWeight {ι : Type*} (s : Finset ι) (weight : ι → R) (address : ι → Option (ℕ × ℕ))
    (j : Fin m) (z : Fin n) : R :=
  ∑ i ∈ s, weight i * if address i = some (j.val, z.val) then 1 else 0

/-- **An addressed weight reads the addressed cells**:
$\sum_{j,z} \hat\omega(j, z)\,\mathrm{cells}(j, z) = \sum_{i \in s} w_i\,\mathrm{cells}(a_i)$. -/
theorem sum_addressedWeight_mul {ι : Type*} (s : Finset ι) (weight : ι → R)
    (address : ι → Option (ℕ × ℕ)) (cells : Fin m → Fin n → R) :
    ∑ j, ∑ z, addressedWeight s weight address j z * cells j z =
      ∑ i ∈ s, weight i * cellRead cells (address i) := by
  simp only [addressedWeight, cellRead, Finset.sum_mul, Finset.mul_sum, mul_assoc, ite_mul,
    one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end BinaryJoltQed.Piop.Integer
