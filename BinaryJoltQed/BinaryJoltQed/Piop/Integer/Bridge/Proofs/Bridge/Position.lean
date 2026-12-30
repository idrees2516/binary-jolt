import BinaryJoltQed.Piop.Integer.Bridge.Defs.Sources
import BinaryJoltQed.Piop.Integer.Defs.Multilinear
import BinaryJoltQed.Protocol.Tables.Committed

/-!
# The position words of the bridge at the word-bit point

A position chunk `Pos_d` stores a 3-bit digit as seven indicator columns `I_1, …, I_7`; the
indicator of digit zero is not stored and equals `1 + ∑_v I_v` over a binary field. The bridge
reads the digit as a 64-bit word in two encodings: the binary word, whose bit `b` is bit `b` of
the digit, and the one-hot word, whose bit `v` is the indicator of digit `v`. At the word-bit
point `p`, both words are affine in the seven stored columns, with the weights that the verifier
uses (`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs:354-405`).

## Main statements

* `posTable_succ`, `posTable_zero`: the restored digit table in terms of the stored columns.
* `binaryPosition_eq`: the binary word at `p` is `∑_v I_v ∑_{b<3, v_b = 1} eq(p, b)`.
* `oneHotPosition_eq`: the one-hot word at `p` is
  `eq(p, 0) + ∑_v I_v (eq(p, v) + eq(p, 0))`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open Verifier.Transcript (F128)
open Protocol

variable {n : ℕ} (bits : Fin n → Fin 256 → F128) (chunk : Fin 2) (cycle : Fin n)

/-- Digit `v + 1` of a position chunk reads its stored indicator column. -/
theorem posTable_succ (entry : Fin 7) :
    Tables.posTable bits chunk entry.succ cycle =
      Tables.column bits cycle (Layout.posColumn chunk entry) := by
  simp [Tables.posTable, Tables.restoredEntry, Layout.posColumn, Layout.posChunkStart,
    ← Nat.add_assoc]

/-- The restored indicator of digit zero is one plus the seven stored indicators. -/
theorem posTable_zero :
    Tables.posTable bits chunk 0 cycle =
      1 + ∑ entry : Fin 7, Tables.column bits cycle (Layout.posColumn chunk entry) := by
  simp only [Tables.posTable, Tables.restoredEntry, Fin.val_zero, ite_true,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range]
  congr 1

variable (p : Fin wordBits → F128)

/-- **The binary position word at the word-bit point**: bit `b` of the word is
`∑_{v : v_b = 1} Pos_d[v]`, so only the three low bits carry weight and the word is
`∑_v I_v ∑_{b<3, v_b = 1} eq(p, b)`. Digit zero has no set bit and adds no term
(`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs:354-384`). -/
theorem binaryPosition_eq :
    (∑ bit : Fin (2 ^ wordBits), cubeWeight p bit * ∑ digit : Fin 8,
      if digit.val.testBit bit then Tables.posTable bits chunk digit cycle else 0) =
    ∑ entry : Fin 7, Tables.column bits cycle (Layout.posColumn chunk entry) *
      ∑ bit : Fin 3, if (entry.val + 1).testBit bit then cubeWeight p bit else 0 := by
  rw [show (2 : ℕ) ^ wordBits = 3 + 61 from rfl, Fin.sum_trunc (a := 3) (b := 61)]
  · simp only [Fin.sum_univ_succ (n := 7), Fin.val_zero, Nat.zero_testBit, Bool.false_eq_true,
      ite_false, zero_add, posTable_succ, Fin.val_succ, Fin.val_castAdd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun entry _ => Finset.sum_congr rfl fun bit _ => ?_
    split <;> simp [mul_comm]
  · intro bit
    suffices h : ∀ digit : Fin 8, digit.val.testBit (3 + bit.val) = false by simp [h]
    intro digit
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (show digit.val < 2 ^ 3 from digit.isLt)
      (Nat.pow_le_pow_right (by decide) (by simp))

/-- **The one-hot position word at the word-bit point**: bit `v < 8` of the word is
`Pos_d[v]`, and the restored indicator of digit zero gives
`eq(p, 0) + ∑_v I_v (eq(p, v) + eq(p, 0))`
(`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs:387-405`). -/
theorem oneHotPosition_eq :
    (∑ bit : Fin (2 ^ wordBits), cubeWeight p bit *
      if h : bit.val < 8 then Tables.posTable bits chunk ⟨bit.val, h⟩ cycle else 0) =
    cubeWeight p 0 + ∑ entry : Fin 7, Tables.column bits cycle (Layout.posColumn chunk entry) *
      (cubeWeight p (entry.val + 1) + cubeWeight p 0) := by
  rw [show (2 : ℕ) ^ wordBits = 8 + 56 from rfl, Fin.sum_trunc (a := 8) (b := 56)]
  · simp only [Fin.val_castAdd, Fin.isLt, dite_true, Fin.eta]
    rw [Fin.sum_univ_succ (n := 7)]
    simp only [posTable_zero, posTable_succ, Fin.val_zero, Fin.val_succ, mul_add, mul_one,
      Finset.mul_sum, Finset.sum_add_distrib]
    simp only [mul_comm (cubeWeight p _) _, add_assoc, add_comm]
  · intro bit
    simp

end BinaryJoltQed.Piop.Integer.Bridge
