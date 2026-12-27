import BinaryJoltQed.Piop.Composition.Full.Spine.Exports
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# The Xbigint values that the full host exposes

Xbigint adds three kinds of value to the host's records after `spartan.outer`.

* After `router.cycles`: its decoded cycle values, the pushed weights, the increment read and one
  coverage count per class (`Router.Cycles.Join.Registered.BigintCycle`).
* At `memory.bytecode`: its lane claims. Rust no longer sends them. Its decoder fixes the lane
  value and the tag at zero, and the record preparation rejects any other value.
* At `reduce`: one endpoint per Xbigint record reduction of `memory.bytecode`. The prover sends
  the reduction's reads, and the batch gives the point.

## Main definitions

* `bigintLaneClaims`: the lane claims that `memory.bytecode` reads, from the cycle values.
* `BigintBytecodeEndpoint`: one record reduction's reads and endpoint point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Verifier.Transcript (F128)
open Router.Cycles.Join.Registered (BigintCycle)

/-- **The Xbigint lane claims that `memory.bytecode` reads**: lane value zero and tag zero.

Why constants: the decoder of the cycle values sets the lane value and the tag to zero. They are
not on the wire. The record preparation then rejects any other value. So the claims do not
depend on the cycle values. The argument records that the cycle values are their source.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::BigintCycleValues::lane_claims`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::BigintCycleValues::from_fields`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` (the zero check)
-/
def bigintLaneClaims (_cycle : BigintCycle) : BigintLaneClaims :=
  ⟨0, some 0⟩

/-- **The lane claims always carry a tag.** `memory.bytecode` rejects Xbigint lane claims
without one.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:188-190` (`tag_from_bigint`) -/
theorem bigintLaneClaims_ownedTag (cycle : BigintCycle) :
    (bigintLaneClaims cycle).ownedTag = some 0 :=
  rfl

/-- **One Xbigint record reduction at the end of `memory.bytecode`**: the reads that the prover
sends for it, then the point of its endpoint. Rust turns the two into the record's tensor claims
for `reduce`.

How to read the dimensions: the read count and the point length come from the record class.
The full shape does not give the classes, so both are lists.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::BigintRecordReduction::width`
(`read_count`, the reads) and
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:234-235`
(`verifier_claims`) -/
structure BigintBytecodeEndpoint : Type where
  /-- The reads that the prover sends for the reduction. -/
  reads : List F128
  /-- The point of the reduction's endpoint. -/
  point : List F128

end BinaryJoltQed.Piop.Composition.Full.Spine
