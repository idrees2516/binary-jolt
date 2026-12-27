import BinaryJoltQed.Piop.Integer.Exponent.Chains.Joint
import BinaryJoltQed.Piop.Keccak.Chains.Widen
import BinaryJoltQed.Piop.Keccak.Concrete.ProductSampler
import BinaryJoltQed.Piop.Keccak.Concrete.Rmfe
import BinaryJoltQed.Piop.Keccak.Link.Routing

/-!
# The full configuration's Keccak stream

The full configuration runs the Keccak GKR chain as a stream of layer sum-checks. This file
fixes that stream: the Keccak layers at the routed shape, with Rust's parameters. They run on the
joint oracles of the BitZ and Keccak chain (`Integer.jointOracles`), since the chain reads one
bundle. The chain's error bound is in `Piop/Ledger/Proofs/Full/KeccakChain.lean`.

## Main definitions

* `fullKeccakStream`: the Keccak GKR layers at shape `gkrShape keccak`, with `ghashParams`, on
  the joint oracles.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Chains (LayerStream)
open BinaryJoltQed.Piop.Keccak (widenedKeccakStream)
open BinaryJoltQed.Piop.Keccak.Concrete (ghashParams packing_correct)
open BinaryJoltQed.Piop.Keccak.Link (gkrShape)

/-- **The full configuration's Keccak stream**: the Keccak GKR layers at shape `gkrShape keccak`,
with Rust's parameters `ghashParams`. They run on the joint oracles `Integer.jointOracles s a`,
beside the BitZ layers of the sources `s` and the schedule `a`. They read the Keccak tables
through `Integer.keccakRoute`. Each layer draws its product point uniformly outside the subfield
(`uniformProductPoint`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::work_shape` -/
def fullKeccakStream (s : Integer.LeafSources) (a : Integer.ExponentSchedule s.system.logBits)
    (keccak : KeccakShape) :
    LayerStream (Integer.jointOracles s a (gkrShape keccak))
      (BinaryJoltQed.Piop.Keccak.LayerState (gkrShape keccak) F128) :=
  widenedKeccakStream ghashParams packing_correct (Integer.keccakRoute s a (gkrShape keccak))

end BinaryJoltQed.Piop.Ledger.Full
