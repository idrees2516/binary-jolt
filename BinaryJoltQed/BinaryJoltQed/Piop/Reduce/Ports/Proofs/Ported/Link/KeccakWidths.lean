import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.KeccakLayouts
import BinaryJoltQed.Spec.Full.Defs.Placement

/-!
# The two cycle digit widths of a Keccak partition agree

Two modules give the digit widths of the Keccak cycle pointer. The specification's
`Full.keccakCycleWidths` is an `Option`: it is `none` where Rust's `Pointer::balanced` fails. The
ported link's `keccakCycleWidths` is a plain list, the balanced widths. This file proves that the
specification's value is `some` of the ported list exactly when $0 < \log T \le 31$, and `none`
otherwise.

## What Rust does

`KeccakPortShape::for_height` builds the cycle pointer with `Pointer::balanced(log_t,
⌈log_t / 5⌉)` (`keccak_port/shape.rs::KeccakPortShape::for_height`).
`Pointer::balanced` rejects $\log T$ above `LOG_T_MAX` and a chunk count that
`balanced_widths` refuses (`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::balanced`).
With $\lceil \log T / 5 \rceil$ chunks, every digit has at most six bits, below the chunk limit of
twelve. So only $\log T = 0$ and $\log T > 31$ fail.

## Main statements

* `keccakCycleWidths_le_six`: every cycle digit has at most six bits.
* `full_keccakCycleWidths_eq`: the specification's widths are `some` of the ported widths exactly
  when $0 < \log T \le 31$.
* `full_keccakCycleWidths_eq_none_iff`: the specification's widths are `none` exactly when
  $\log T = 0$ or $\log T > 31$.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

/-- **Every cycle digit has at most six bits.** The $\lceil \log T / 5 \rceil$ balanced digits
have at most $\lfloor \log T / \lceil \log T / 5 \rceil \rfloor \le 5$ bits, plus one for the
low digits that take the remainder. -/
theorem keccakCycleWidths_le_six (logT : ℕ) : ∀ w ∈ keccakCycleWidths logT, w ≤ 6 := by
  intro w mem
  simp only [keccakCycleWidths, Protocol.Layout.balancedWidths, List.mem_map, List.mem_range]
    at mem
  obtain ⟨c, _, rfl⟩ := mem
  have quotient : logT / ((logT + 4) / 5) ≤ 5 := Nat.div_le_of_le_mul (by omega)
  split <;> omega

/-- **The specification's cycle widths agree with the ported ones.** They are `some` of
`keccakCycleWidths logT` when $0 < \log T \le 31$, and `none` otherwise.

How to read it. `Full.keccakCycleWidths` is the specification's `Option`, `none` where Rust's
`Pointer::balanced` fails. `Full.logTMax` is 31, Rust's `LOG_T_MAX`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::for_height`,
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::balanced` -/
theorem full_keccakCycleWidths_eq (logT : ℕ) :
    _root_.BinaryJoltQed.Full.keccakCycleWidths logT =
      if 0 < logT ∧ logT ≤ _root_.BinaryJoltQed.Full.logTMax then some (keccakCycleWidths logT)
      else none := by
  have small : (keccakCycleWidths logT).all
      (· ≤ _root_.BinaryJoltQed.Full.maxPointerChunkBits) = true :=
    List.all_eq_true.2 fun w mem => by
      have := keccakCycleWidths_le_six logT w mem
      exact decide_eq_true (by simp only [_root_.BinaryJoltQed.Full.maxPointerChunkBits]; omega)
  unfold _root_.BinaryJoltQed.Full.keccakCycleWidths _root_.BinaryJoltQed.Full.balancedPointer
  rw [show Protocol.Layout.balancedWidths logT ((logT + 4) / 5) = keccakCycleWidths logT from rfl]
  dsimp only
  rw [small, Bool.and_true]
  by_cases admitted : 0 < logT ∧ logT ≤ _root_.BinaryJoltQed.Full.logTMax
  · have passes : (((logT ≤ _root_.BinaryJoltQed.Full.logTMax) && 0 < (logT + 4) / 5) &&
        (logT + 4) / 5 ≤ logT) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [passes]
    simp only [admitted, and_self, ↓reduceIte]
  · have fails : (((logT ≤ _root_.BinaryJoltQed.Full.logTMax) && 0 < (logT + 4) / 5) &&
        (logT + 4) / 5 ≤ logT) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [fails]
    simp only [admitted, Bool.false_eq_true, ↓reduceIte]

/-- **The specification's cycle widths are `none` exactly when $\log T = 0$ or $\log T > 31$.** -/
theorem full_keccakCycleWidths_eq_none_iff (logT : ℕ) :
    _root_.BinaryJoltQed.Full.keccakCycleWidths logT = none ↔
      logT = 0 ∨ _root_.BinaryJoltQed.Full.logTMax < logT := by
  rw [full_keccakCycleWidths_eq]
  split_ifs with admitted
  · simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

end BinaryJoltQed.Piop.Reduce.Ports.Ported
