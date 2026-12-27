import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Layer.Member
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Summand

/-!
# The equality weight of a BitZ layer is Rust's `eq`

A BitZ layer inside a shared tick weighs its summand by `eqWeight`, whose factors are
`(1 - x) · (1 - r) + x · r`. Rust's `eq` multiplies the factors `1 + x + r` instead. In
characteristic two the two factors are equal, so the two products agree (`eqWeight_charTwo`).
The Keccak layers use the same fact for their own equality product (`Keccak.eqPoints_charTwo`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.LayerProof

open BF128Ghash

local notation "F" => ConcreteBF128Ghash

/-- **The equality weight is Rust's `eq`.** Over the GHASH field, which has characteristic two,
each factor `(1 - x k) · (1 - r k) + x k · r k` equals `1 + x k + r k`. So `eqWeight x r` is
the product Rust's `eq` computes from the points `x` and `r`. The proof reorders each factor and
reuses `Keccak.eqPoints_charTwo`.
`crates/binary-jolt-verifier/src/points.rs:85` (`eq`) -/
theorem eqWeight_charTwo {n : ℕ} (x r : Fin n → F) :
    eqWeight x r = ∏ k, (1 + x k + r k) := by
  rw [← Keccak.eqPoints_charTwo]
  exact Finset.prod_congr rfl fun k _ => by ring

end BinaryJoltQed.Piop.Integer.LayerProof
