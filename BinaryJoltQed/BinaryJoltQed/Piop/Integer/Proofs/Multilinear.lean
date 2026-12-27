import BinaryJoltQed.Piop.Integer.Defs.Multilinear

/-!
# The equality weights of the Boolean cube sum to one

`cubeWeight point i` is the equality weight $\mathrm{eq}(\rho, i)$ of a point $\rho$ and a
Boolean index $i$. This file proves that these weights, over the whole cube, sum to one. It
imports only the definition, so a module that needs this one fact stays light.

## Main results

* `sum_prod_testBit`: a sum over the cube of a product of bit factors factors per coordinate.
* `sum_cubeWeight_eq_one`: the equality weights of the whole cube sum to one.
-/

namespace BinaryJoltQed.Piop.Integer

variable {R : Type} [CommRing R] {n : ℕ}

/-- **A sum of bit products over the cube factors per coordinate.** Let `f j b` be a factor for
coordinate `j` and bit `b`. Summing the product of the factors over all `2 ^ n` indices gives
the product, over the coordinates, of `f j true + f j false`.

How to read it: `i.testBit j` is bit `j` of the index `i`, in little-endian order. -/
theorem sum_prod_testBit (f : Fin n → Bool → R) :
    (∑ i ∈ Finset.range (2 ^ n), ∏ j : Fin n, f j (i.testBit j)) =
      ∏ j, (f j true + f j false) := by
  rw [Finset.sum_range, ← Equiv.sum_comp (finFunctionFinEquiv (m := 2) (n := n))]
  let g := fun (j : Fin n) (b : Fin 2) => f j (decide (b.val = 1))
  calc
    _ = ∑ v : Fin n → Fin 2, ∏ j, g j (v j) := by
      refine Finset.sum_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
      have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv v) j
      rw [Equiv.symm_apply_apply] at h
      rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
    _ = _ := by rw [← Fintype.prod_sum g]; simp [g, Fin.sum_univ_two, add_comm]

/-- **The equality weights of the whole cube sum to one.** For every point `p` with `n`
coordinates, the weights `cubeWeight p i` over the indices `i < 2 ^ n` sum to one.

How to read it: each coordinate contributes `p j + (1 - p j) = 1` to the product of
`sum_prod_testBit`. -/
theorem sum_cubeWeight_eq_one (p : Fin n → R) :
    (∑ i ∈ Finset.range (2 ^ n), cubeWeight p i) = 1 := by
  simpa [cubeWeight] using (sum_prod_testBit fun j (b : Bool) => if b then p j else 1 - p j)

end BinaryJoltQed.Piop.Integer
