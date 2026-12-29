import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.BytecodeRows

/-!
# The column point of the bytecode batch

With a committed program the verifier holds the program's key, not its rows. After the host
batch of `memory.bytecode` it draws the column point of the static opening on the bytecode face,
eight coordinates, which later binds the batch's 256 column claims to the committed table. With a
public program it draws nothing there.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` (after the batch
absorbs its output values: `static_columns(evidence.transcript(), Face::Bytecode)` when the
program has a key, `verify.rs:1145-1147`); the streaming verifier calls this one entry
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:207`).

The host batch alone (`Hosted.hostProtocolSpec`) and the port batch (`Schedule.portBatchSpec`)
stop at the terminal messages. The column draw `bytecodeColumnSpec` follows them, as the image
reduction draws its own after its host batch (`Memory.Image.imageProtocolSpec`); the scheduled
port batch ends with it (`Schedule.scheduledPortBatchSpec`). This file prices the stage's wire for
both kinds of program: the ledger's batch rows price it exactly, for public and committed programs
alike.

## Main definitions

* `bytecodeBatchSpec`: the host batch, then the column draw.

## Main results

* `FullShape.memoryBytecode_exactlyPricedBy_columns`: the batch rows price the host batch and the
  column draw exactly.
* `portBatch_exactlyPricedBy_columns`: the rows of the port parameters and the batch price the
  port batch and the column draw exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Ledger.Full (FullShape)

/-- **The wire of the bytecode batch**: the host batch, then the column draw of a committed
program (`committed`).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify_batch`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1145-1147` (`static_columns`) -/
abbrev bytecodeBatchSpec (committed : Bool) (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) : OracleProtocolSpec :=
  FreeM.append (Hosted.hostProtocolSpec shape shapes) fun _ => bytecodeColumnSpec committed

/-- The column draw takes one node for a committed program and none for a public one. -/
theorem bytecodeColumnSpec_pricedByNodeCount (committed : Bool) :
    PricedByNodeCount (if committed then 1 else 0) (bytecodeColumnSpec committed) := by
  cases committed
  · exact PricedByNodeCount.done
  · have h := pricedByNodeCount_vector 8
    rw [ite_eq_right (by decide : ¬ (8 : ℕ) = 0)] at h
    exact h

namespace FullShape

variable (full : FullShape)

/-- **The batch rows price the bytecode batch exactly, for both kinds of program.** The native
part is the one bytecode claim over the bytecode address (`claims`, `rounds`), and the members
have the ledger's degree lists in host order (`members`). The batching draw, the rounds and the
terminal messages take the ledger's batching node and one node per round. For a committed program
the column draw takes the ledger's static column node.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify_batch`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1145-1147` (`static_columns`) -/
theorem memoryBytecode_exactlyPricedBy_columns (shape : Hosted.NativeShape)
    (shapes : List Hosted.MemberShape) (claims : shape.claimCount = 1)
    (rounds : shape.rounds = full.base.logKBytecode)
    (members : shapes.map (fun m => List.ofFn m.degrees) = full.bytecodeMembers) :
    ExactlyPricedBy (stageRows full .memoryBytecode)
      (bytecodeBatchSpec full.base.committed shape shapes) := by
  refine PricedByNodeCount.append (hostProtocolSpec_pricedByNodeCount shape shapes (by omega))
    (fun _ => bytecodeColumnSpec_pricedByNodeCount full.base.committed) _ ?_
  rw [length_ledgerNodes_memoryBytecode, hostRounds_eq_length_hostedDegrees shape shapes 2,
    rounds, members]

end FullShape

section PortBatch

variable {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
  (d : Schedule.PortBatchStage I B σ)

/-- **The rows of the port parameters and the batch price the port batch and the column draw
exactly, for both kinds of program.** The port batch draws the port parameters and runs the host
batch; the column draw of a committed program follows.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1145-1147` (`static_columns`) -/
theorem portBatch_exactlyPricedBy_columns (h : PortBatchHasShape full d) :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
        FullShape.stageRows full .memoryBytecode)
      (FreeM.append (Schedule.portBatchSpec d.addons d.contracts d.ids (shape := d.shape))
        fun _ => bytecodeColumnSpec full.base.committed) := by
  refine PricedByNodeCount.append (portBatchSpec_pricedByNodeCount full d h)
    (fun _ => bytecodeColumnSpec_pricedByNodeCount full.base.committed) _ ?_
  rw [ledgerNodes_append, List.length_append, FullShape.length_ledgerNodes_portParameters,
    FullShape.length_ledgerNodes_memoryBytecode]
  simp only [Nat.add_assoc]

end PortBatch

end BinaryJoltQed.Piop.Composition.Full
