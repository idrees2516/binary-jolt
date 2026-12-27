import BinaryJoltQed.Piop.Integer.Records.Defs.Record
import BinaryJoltQed.Protocol.Tables.Layout
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Pointer digits and the opcode catalog

A packed M record is addressed by a pointer index. The layout splits the index into balanced
chunks of bits, its digits. This module proves that the balanced chunk widths add up to the
index width, and that equal digits mean equal indices. It also proves that the opcode catalog
lists every M opcode.

## Main results

* `MOpcode.mem_all` says that every M opcode occurs in the catalog.
* `Protocol.Layout.balancedWidths_sum` says that balanced chunks cover all the bits.
* `eq_of_mixedRadixDigits_eq` says that equal digits determine the number.
-/

namespace BinaryJoltQed.Piop.Integer.Records

/-- **Every M opcode occurs in the catalog.** The catalog `MOpcode.all` lists the thirteen
RV64M opcodes in program-digest order. Sums over the catalog therefore count every opcode.
`crates/binary-jolt-arith/src/integer/rv64m.rs:262`, `MOpcode::ALL` -/
theorem MOpcode.mem_all (op : MOpcode) : op ∈ MOpcode.all := by
  rcases op with op | op <;> cases op <;> decide

/-- **Equal digits determine the number.** Read a number below `2 ^ widths.sum` in mixed radix.
Digit `i` has `widths[i]` bits and starts after the bits of the earlier digits. Two numbers in
that range with the same digits are equal. The bounds `hx` and `hy` are needed because digits
ignore the bits above the top digit. -/
theorem eq_of_mixedRadixDigits_eq (widths : List ℕ) {x y : ℕ}
    (hx : x < 2 ^ widths.sum) (hy : y < 2 ^ widths.sum)
    (digits : ∀ i : Fin widths.length,
      x / 2 ^ (widths.take i.val).sum % 2 ^ widths[i] =
      y / 2 ^ (widths.take i.val).sum % 2 ^ widths[i]) : x = y := by
  induction widths generalizing x y with
  | nil => simp at hx hy; omega
  | cons w ws ih =>
    simp only [List.sum_cons, pow_add] at hx hy
    have low : x % 2 ^ w = y % 2 ^ w := by simpa using digits ⟨0, by simp⟩
    have high : x / 2 ^ w = y / 2 ^ w := by
      apply ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
      intro i
      simpa [pow_add, Nat.div_div_eq_div_mul] using digits ⟨i.val + 1, by simp⟩
    rw [← Nat.mod_add_div x (2 ^ w), low, high, Nat.mod_add_div]

end BinaryJoltQed.Piop.Integer.Records

namespace BinaryJoltQed.Protocol.Layout

/-- **Balanced chunks cover all the bits.** Split an index of `bits` bits into `chunks` balanced
chunks. The chunk widths add up to `bits`. The premise `0 < chunks` is needed because zero
chunks cover no bits. Rust's `balanced_widths` rejects zero chunks.
`crates/binary-jolt-arith/src/layout.rs:62`, `balanced_widths` -/
theorem balancedWidths_sum (bits chunks : ℕ) (h : 0 < chunks) :
    (balancedWidths bits chunks).sum = bits := by
  have partialSum (n : ℕ) :
      ((List.range n).map fun i => bits / chunks + if i < bits % chunks then 1 else 0).sum =
        n * (bits / chunks) + min n (bits % chunks) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.sum_range_succ, ih, Nat.succ_mul]
      split <;> omega
  rw [balancedWidths, partialSum, min_eq_right (Nat.mod_lt _ h).le, Nat.div_add_mod]

end BinaryJoltQed.Protocol.Layout
