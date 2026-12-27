import BinaryJoltQed.Piop.Ledger.Defs.Full.KeccakStream
import BinaryJoltQed.Piop.Keccak.Chains.WidenSplit

/-!
# The full configuration's Keccak stream with split openings

The chain with merged ticks runs the Keccak GKR stream with each opening split at its product
point (`Chains.SplitStream`). This file fixes that stream for the full configuration. It has the
layers of `fullKeccakStream`, with their split openings, on the joint oracles. The chain's error
bound is in `Piop/Ledger/Proofs/Full/MergedKeccakChain.lean`.

## Main definitions

* `fullKeccakSplitStream`: the Keccak GKR split layers at shape `gkrShape keccak`, with
  `ghashParams`, on the joint oracles.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Chains (SplitStream)
open BinaryJoltQed.Piop.Keccak (widenedKeccakSplitStream)
open BinaryJoltQed.Piop.Keccak.Concrete (ghashParams packing_correct)
open BinaryJoltQed.Piop.Keccak.Link (gkrShape)

/-- **The full configuration's Keccak stream with split openings**: the Keccak GKR split layers
at shape `gkrShape keccak`, with Rust's parameters `ghashParams`. They run on the joint oracles
`Integer.jointOracles s a` and read the Keccak tables through `Integer.keccakRoute`, as
`fullKeccakStream` does. Each opening is split at its product point, which the merged tick draws.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::work_shape` -/
def fullKeccakSplitStream (s : Integer.LeafSources)
    (a : Integer.ExponentSchedule s.system.logBits) (keccak : KeccakShape) :
    SplitStream (Integer.jointOracles s a (gkrShape keccak))
      (BinaryJoltQed.Piop.Keccak.LayerState (gkrShape keccak) F128) :=
  widenedKeccakSplitStream ghashParams packing_correct (Integer.keccakRoute s a (gkrShape keccak))

end BinaryJoltQed.Piop.Ledger.Full
