import BinaryJoltQed.Piop.Chains.Defs
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Paired
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.SplitOpening

/-!
# The Keccak stream with split openings

The chain with merged ticks (`Chains.mergedChains`) takes its second stream with a split opening
for each layer (`Chains.SplitStream`). This file gives the Keccak stream in that form. Layer `k`
is `chainLayer params k` with the split opening `layerSplitOpening params k`.

## Main definitions

* `keccakSplitLayer`: layer `k` with its split opening.
* `keccakSplitStream`: the Keccak stream with split openings.

## Main statements

* `keccakSplitLayer_sound`: each split layer is sound.
* `keccakSplitStream_layers`, `keccakSplitStream_toStream_layers`, `keccakSplitStream_length`:
  the layers of the stream, with and without their split openings.
* `mergedChains_keccak_complete`, `mergedChains_keccak_round_by_round_sound`: the chain with
  merged ticks of any first stream and the Keccak split stream is complete and round-by-round
  sound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct)

/-- **Layer `k` of the Keccak GKR with its split opening.** The layer is `chainLayer params k`.
The split opening is `layerSplitOpening params k`: the product message, then the product point.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122` (`layer_prologue`) -/
def keccakSplitLayer (k : Fin shape.depth) :
    SplitLayer (keccakTables shape F128) (LayerState shape F128) :=
  ⟨chainLayer params k, layerSplitOpening params k⟩

include hcorrect in
/-- **Each Keccak split layer is sound** from the claim at level `k` to the claim at level
`k + 1`. The layer is sound by `chainLayer_sound`. The split opening is sound through the honest
product (`layerSplitOpening_sound`). The premise `hcorrect` says the packing is correct. -/
theorem keccakSplitLayer_sound (k : Fin shape.depth) :
    (keccakSplitLayer params k).Sound (streamLanguage shape k)
      (streamLanguage shape (k.val + 1)) :=
  ⟨chainLayer_sound params hcorrect k, _, layerSplitOpening_sound params k hcorrect⟩

/-- **The Keccak stream with split openings.** Its layers are `keccakSplitLayer params k` for
`k < depth`, in protocol order. Its languages are those of `keccakStream`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`verify_layer`) -/
def keccakSplitStream : SplitStream (keccakTables shape F128) (LayerState shape F128) where
  layers := List.ofFn (keccakSplitLayer params)
  language := streamLanguage shape
  sound i hi := by
    have hk : i < shape.depth := by simpa using hi
    simpa using keccakSplitLayer_sound params hcorrect ⟨i, hk⟩

/-- The layers of the Keccak stream with split openings. -/
theorem keccakSplitStream_layers :
    (keccakSplitStream params hcorrect (shape := shape)).layers =
      List.ofFn (keccakSplitLayer params) :=
  rfl

/-- **Without the split openings, the layers are those of `keccakStream`.** -/
theorem keccakSplitStream_toStream_layers :
    (keccakSplitStream params hcorrect (shape := shape)).toStream.layers =
      (keccakStream params hcorrect).layers := by
  show (List.ofFn (keccakSplitLayer params)).map SplitLayer.layer = _
  rw [List.map_ofFn]
  rfl

/-- The Keccak stream with split openings has `depth` layers. -/
theorem keccakSplitStream_length :
    (keccakSplitStream params hcorrect (shape := shape)).layers.length = shape.depth := by
  rw [keccakSplitStream_layers, List.length_ofFn]

variable {X : Type} (first : LayerStream (keccakTables shape F128) X)

/-- The output language of the chain with merged ticks, with the Keccak claim after its last
layer: at level `depth`, the start of each segment. -/
theorem chainsOutput_keccakSplit :
    chainsOutput (some first)
        ((some (keccakSplitStream params hcorrect)).map SplitStream.toStream) =
      pairLanguage (first.language first.layers.length) (streamLanguage shape shape.depth) := by
  show pairLanguage _ ((keccakSplitStream params hcorrect).toStream.language
    (keccakSplitStream params hcorrect).toStream.layers.length) = _
  rw [keccakSplitStream_toStream_layers, keccakStream_length]
  rfl

/-- **The chain with merged ticks of a first stream and the Keccak stream is perfectly
complete.** Suppose the first stream's claim holds before its first layer, and the Keccak claim
holds at level `0`. Then the honest prover makes the verifier accept. The first stream's claim
holds after its last layer, and the Keccak claim holds at level `depth`.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem mergedChains_keccak_complete :
    Choreo.PerfectlyComplete (mergedChains (some first) (some (keccakSplitStream params hcorrect)))
      {x | x.1 ∈ pairLanguage (first.language 0) (streamLanguage shape 0)}
      {y | y.1 ∈ pairLanguage (first.language first.layers.length)
        (streamLanguage shape shape.depth)} := by
  rw [← chainsOutput_keccakSplit params hcorrect first]
  exact mergedChains_complete (some first) (some (keccakSplitStream params hcorrect))

/-- **The chain with merged ticks of a first stream and the Keccak stream is round-by-round
sound.** Start from a pair of claims that is false: the first stream's claim before its first
layer, or the Keccak claim at level `0`. Then each challenge makes the pair true with
probability at most its error. The pair after the last layers is the first stream's last claim
and the Keccak claim at level `depth`.

The error is `mergedChainsError`. With both streams present it is `mergedAlignedErrorRev` of the
two reversed layer lists. Each merged tick charges the product point and the two coefficients on
one node.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`),
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`) -/
theorem mergedChains_keccak_round_by_round_sound :
    (Choreo.oracleVerifier
        (mergedChains (some first) (some (keccakSplitStream params hcorrect)))).rbrSoundnessUsing
      (pairLanguage (first.language 0) (streamLanguage shape 0))
      (pairLanguage (first.language first.layers.length) (streamLanguage shape shape.depth))
      ⟨Choreo.uniformDraw _⟩
      (mergedAlignedErrorRev first.layers.reverse
        (List.ofFn (keccakSplitLayer params)).reverse) := by
  rw [← chainsOutput_keccakSplit params hcorrect first]
  exact mergedChains_round_by_round_sound (some first) (some (keccakSplitStream params hcorrect))

end BinaryJoltQed.Piop.Keccak
