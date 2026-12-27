import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Member

/-!
# The Keccak GKR stream

Every Keccak GKR layer meets `Layer.Sound` between the claims at levels `k` and `k + 1`. So the
layers form a `LayerStream` that the chain combinator can run next to the BitZ forest.

## Main statements

* `chainLayer_sound`: layer `k` meets `Layer.Sound`.
* `keccakStream`: the stream of the `depth` layers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128)
  [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)

include hcorrect in
/-- **Every Keccak GKR layer meets `Layer.Sound`** from the claim at level `k` to the claim at
level `k + 1`. The packing must be correct (`params.rmfe.Correct`) for the product check to bind
the layer claim. -/
theorem chainLayer_sound (k : Fin shape.depth) :
    (chainLayer params k).Sound (streamLanguage shape k) (streamLanguage shape (k.val + 1)) where
  alone extra := ⟨fun _ => layerAlone_complete params k hcorrect extra,
    layerAlone_sound params k hcorrect extra⟩
  opening extra := layerOpening_secure params k hcorrect extra
  degrees_pos _ := Nat.succ_le_succ (Nat.zero_le 2)
  degreeOf_summand_le _ _ j := degreeOf_layerSummand_le _ j
  report_term opened point tables := layerReport_term params k opened point tables
  closing extra := layerClosing_secure params k extra

include hcorrect in
/-- **The Keccak GKR stream** of a shape: its `depth` layers in protocol order, with the claim at
level `i` before layer `i`.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
def keccakStream : LayerStream (keccakTables shape F128) (LayerState shape F128) where
  layers := List.ofFn (chainLayer params)
  language := streamLanguage shape
  sound i hi := by
    have hk : i < shape.depth := by simpa using hi
    simpa using chainLayer_sound params hcorrect ⟨i, hk⟩


end BinaryJoltQed.Piop.Keccak
