import Mathlib.Algebra.BigOperators.Fin

/-!
# The carry relations of the checked sums

The SHA-256 netlist checks every modular sum instead of computing it
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`): a two-addend sum `s = x + y mod
2^32` is checked by the linear carry vector `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0`
and the per-bit relation `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`, one AND per
bit, and a `k`-addend sum reduces to two with `k − 2` carry-save adders
`x + y + z = u + 2v`. This module holds the bit-vector machinery those relations
share; the soundness statements themselves live in
`BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`.

## Main definitions

* `bitValue`: the natural number a little-endian bit vector over `n` bits
  represents.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The natural number a little-endian bit vector over `n` bits represents: bit
`i` weighs `2 ^ i`. -/
def bitValue {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (if v i then 1 else 0) * 2 ^ (i : ℕ)

end BinaryJoltQed.Piop.Sha256
