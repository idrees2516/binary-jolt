import BinaryJoltQed.Piop.Chains.Defs.SplitWiden
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Keeps
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.SplitStream

/-!
# The Keccak stream with split openings on a larger oracle bundle

The chain with merged ticks runs the Keccak stream with split openings (`keccakSplitStream`)
beside the BitZ stream, so both read one larger bundle. This file moves the split stream to a
larger bundle `J` through a map `route` to the Keccak tables, as `widenedKeccakStream` moves the
plain stream. Every step of a Keccak split layer returns its input data, so the move keeps each
layer's soundness.

## Main definitions

* `widenedKeccakSplitStream`: the Keccak stream with split openings on a larger bundle.

## Main statements

* `keeps_layerBody`, `keccakSplitLayer_keepsData`: every step of a split layer returns its input
  data.
* `widenedKeccakSplitStream_layers`, `widenedKeccakSplitStream_length`: its layers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction
open BinaryJoltQed.Piop.Chains (SplitLayer SplitStream)
open BinaryJoltQed.Piop.Integer.StageProof (Keeps)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct) {J : OracleBundle}
  (route : OracleMap J (keccakTables shape F128))

omit [SampleableType params.productPoints] in
/-- **The body of a Keccak opening returns its input data** on every transcript. It sends the
product coefficients and checks them, and leaves the tables alone. -/
theorem keeps_layerBody (k : Fin shape.depth) (x : LayerState shape F128) :
    Keeps (layerBody params k x) :=
  fun _ _ => rfl

/-- **Every step of Keccak split layer `k` returns its input data**: the steps of the layer and
the body of its split opening. -/
theorem keccakSplitLayer_keepsData (k : Fin shape.depth) :
    (keccakSplitLayer params k).KeepsData :=
  ⟨chainLayer_keepsData params k, keeps_layerBody params k⟩

/-- **The Keccak stream with split openings on a larger bundle** `J`. Each layer reads the
Keccak tables through `route`. Its messages, challenges, checks and errors are those of
`keccakSplitStream`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`verify_layer`) -/
def widenedKeccakSplitStream : SplitStream J (LayerState shape F128) :=
  (keccakSplitStream params hcorrect).widen route fun v hv => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact keccakSplitLayer_keepsData params k

/-- **The layers of the moved Keccak split stream** are the moved split layers
`keccakSplitLayer params k`, for `k < depth`, in protocol order. -/
theorem widenedKeccakSplitStream_layers :
    (widenedKeccakSplitStream params hcorrect route).layers =
      List.ofFn fun k => (keccakSplitLayer params k).widen route := by
  rw [widenedKeccakSplitStream, SplitStream.widen_layers, keccakSplitStream_layers, List.map_ofFn]
  rfl

/-- The moved Keccak split stream has `depth` layers. -/
theorem widenedKeccakSplitStream_length :
    (widenedKeccakSplitStream params hcorrect route).layers.length = shape.depth := by
  rw [widenedKeccakSplitStream_layers, List.length_ofFn]

end BinaryJoltQed.Piop.Keccak
