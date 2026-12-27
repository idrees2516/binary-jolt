import BinaryJoltQed.Piop.Composition.Full.Defs.ReadHistory
import BinaryJoltQed.Spec.Full.Epoch1.Instance

/-!
# The RAM bound of the read batch's public data over an admitted frame

`frameReadConfig` takes one premise: the frame's RAM widths sum to at least five. It holds at
every full instance. The instance fixes the frame's RAM exponent to the shape's, and shape
admission bounds that exponent below by `Full.minLogRam`, which is five.

## Main definitions

* `instanceReadConfig`: the read batch's public data over an instance's frame, with the RAM
  bound discharged.

## Main statements

* `frame_ramBound_of_instance`: an instance's frame has at least five RAM address bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Piop.Memory.Read (ReadConfig)
open Spec.Full.Epoch1 (Frame Shape Instance CommittedOracle)

/-- **An instance's frame has at least five RAM address bits.** The RAM widths of the frame sum
to at least five. This is the premise `ramBound` of `frameReadConfig`.

Why it holds: the instance fixes the frame's RAM exponent to the shape's (`ramExponent`). Shape
admission bounds the shape's RAM exponent below by `Full.minLogRam` (`Shape.Admitted.layout`).
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem frame_ramBound_of_instance {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape}
    (inst : Instance I oracle s) : 5 ≤ Protocol.Tables.logKRam inst.frame.widths := by
  have low := inst.admitted.layout.1
  have exponent := inst.ramExponent
  simp only [_root_.BinaryJoltQed.Full.minLogRam] at low
  change Protocol.Tables.logKRam inst.frame.widths = s.logKRam.toNat at exponent
  omega

/-- **The read batch's public data over an instance's frame.** It is `frameReadConfig` at the
shape's trace exponent, with the RAM bound from admission (`frame_ramBound_of_instance`).
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` -/
def instanceReadConfig {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape}
    (inst : Instance I oracle s) (rows : Verifier.BytecodeRows) (memory : ℕ → BitVec 64) :
    ReadConfig :=
  frameReadConfig s.logT inst.frame rows memory (frame_ramBound_of_instance inst)

/-- **The read batch over an instance has the shape's trace exponent.** This is the premise
`sameT` of the run's inventory, `committedInventory`. -/
theorem instanceReadConfig_logT {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape}
    (inst : Instance I oracle s) (rows : Verifier.BytecodeRows) (memory : ℕ → BitVec 64) :
    (instanceReadConfig inst rows memory).logT = s.logT :=
  rfl

end BinaryJoltQed.Piop.Composition.Full
