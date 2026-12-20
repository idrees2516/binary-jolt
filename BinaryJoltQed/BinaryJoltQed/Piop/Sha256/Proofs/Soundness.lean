import BinaryJoltQed.Piop.Sha256.Defs.Carry
import BinaryJoltQed.Piop.Sha256.Defs.Netlist

/-!
# The soundness of the checked sums

The README of `crates/binary-jolt-sha256-gkr` records the soundness argument; this
module starts its Lean form with the argument's arithmetic core. The carry
relations make each checked vector the true carry vector by induction from
`c_0 = 0`, so each committed word equals its sum of addends; the carry-save adders
compose the same way, `x + y + z = u + 2v`.

The owed composition, in the README's order, composes these statements with the
netlist model of `BinaryJoltQed/Piop/Sha256/Defs/Netlist.lean`: the schedule words
satisfy the expansion, so `W` is the true schedule; the round words then satisfy
the true recurrence, so `a_1..a_64` and `e_1..e_64` are the honest registers by
induction on rounds; and the feedforward checks fix the outputs. The full lemma —
an assignment passing every check equals the honest compression, in the form of the
Keccak development's — follows.

## Main statements

* `carryChain_twoAddend`: the carry relations of a two-addend sum force the sum.
* `carrySave_threeAddend`: the carry-save relations force `x + y + z = u + 2v`.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The carry relations of a two-addend sum `s = x + y mod 2 ^ n` force the sum:
`c_0 = 0`, `c_i = s_i ⊕ x_i ⊕ y_i` and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`
for every bit below the top, one AND per bit, imply `s = x + y` in the word. The
induction goes from `c_0 = 0` up: each relation makes `c_{i+1}` the true carry-out
of bit `i`, so `c` is the true carry vector and `s` the true sum
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carryChain_twoAddend {n : ℕ} (hn : 0 < n) (x y s c : Fin n → Bool)
    (hc0 : c ⟨0, hn⟩ = false)
    (hsum : ∀ i : Fin n, c i = ((s i).xor (x i)).xor (y i))
    (hcarry : ∀ i : ℕ, ∀ h : i + 1 < n,
      (((s ⟨i, by omega⟩).xor (y ⟨i, by omega⟩)) &&
        ((s ⟨i, by omega⟩).xor (x ⟨i, by omega⟩)))
        = ((c ⟨i, by omega⟩).xor (c ⟨i + 1, h⟩)))
    : bitValue s = (bitValue x + bitValue y) % 2 ^ n := by
  sorry

/-- The carry-save adder: `u = x ⊕ y ⊕ z` and `v = z ⊕ (x ⊕ z)(y ⊕ z)` force
`x + y + z = u + 2v` as natural numbers, the reduction a `k`-addend sum takes
(`k − 2` of these leave two addends for the two-addend check above). The `2v` is
the shifted carry word; the trimmed netlist drops its top bit's AND, which this
identity keeps on the right (`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carrySave_threeAddend {n : ℕ} (x y z u v : Fin n → Bool)
    (hu : ∀ i : Fin n, u i = ((x i).xor (y i)).xor (z i))
    (hv : ∀ i : Fin n, v i = (z i).xor ((x i).xor (z i) && (y i).xor (z i)))
    : bitValue u + 2 * bitValue v = bitValue x + bitValue y + bitValue z := by
  sorry

end BinaryJoltQed.Piop.Sha256
