import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Blocks

/-!
# The native certificate of the reserved reader

The five integer certificates of `Sound/Reserved/Proofs/Blocks.lean` give the integer clause
of `SheetExtraction.identitiesRelation`. The native certificate gives the other conjuncts on
the same wire. `ReservedExtraction.identities_of_blocks` takes these six certificates, together
with a chunk certificate and a reading of every sheet. The proof assembles the five group
blocks of `Sound/Reserved/Native/` with `ReservedNative.nativeBlock_of_blocks`.

## Main results

* `native_block` gives the native certificate at the public defaults.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Spec.Epoch1 (Shape)

variable {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)

-- CHECK: crates/binary-jolt-verifier/src/verifier.rs::verify_body
-- runs the outer batch, registration, the routers, memory, cycle reduction and the opening
-- after the BitZ front, with the M records in the joint batches.
/-- **The native batches of the reserved reader test the other identities.** Take a shape with
an M reservation. Use any lane cursor of the prime phase, and the zero record pointer and the
zero crossing route of `PublicVerifier.defaultRun`. The reserved reader rejects sheets that
satisfy the integer clause but break a native identity, unless a bad challenge occurs.

Read `NativeBlock` as a round-by-round soundness tree for every instance and sheet datum. Its
initial test says that the integer clause implies the whole relation. Each conditional error is
at most its row of `reservedRate on`. The premise `on` selects the reserved branch, where the
reader is defined.

The proof applies `ReservedNative.nativeBlock_of_blocks` to five group certificates. They cover
the outer lanes (`outerBlock`), the reduction (`reductionBlock`) and bytecode (`bytecodeBlock`).
They also cover the slots and cycles as one group (`slotCycleBlock`) and memory (`memoryBlock`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem native_block : NativeBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute :=
  ReservedNative.nativeBlock_of_blocks (ReservedNative.outerBlock on)
    (ReservedNative.reductionBlock on) (ReservedNative.bytecodeBlock on)
    (ReservedNative.slotCycleBlock on) (ReservedNative.memoryBlock on)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
