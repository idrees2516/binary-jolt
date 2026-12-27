import BinaryJoltQed.Piop.Chains.Defs.Widen
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Keeps
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Stream

/-!
# The Keccak stream on a larger oracle bundle

The chain runs the Keccak stream beside the BitZ stream, so both read one larger bundle. This
file moves the Keccak stream to a larger bundle `J` through a map `route` to the Keccak tables.
Every step of a Keccak layer returns its input data (`chainLayer_keepsData`), so the move keeps
each layer's soundness. Lemmas about the moved stream are in
`Piop/Keccak/Chains/Proofs/Widen.lean`.

## Main definitions

* `widenedKeccakStream`: the Keccak stream on a larger bundle.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction
open BinaryJoltQed.Piop.Chains (LayerStream)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct) {J : OracleBundle}
  (route : OracleMap J (keccakTables shape F128))

/-- **The Keccak stream on a larger bundle** `J`. Each layer reads the Keccak tables through
`route`. Its messages, challenges, checks and errors are those of `keccakStream`.

The premise of `LayerStream.widen` holds since every step of a Keccak layer returns its input
data (`chainLayer_keepsData`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`verify_layer`) -/
def widenedKeccakStream : LayerStream J (LayerState shape F128) :=
  (keccakStream params hcorrect).widen route fun u hu => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
    exact chainLayer_keepsData params k

end BinaryJoltQed.Piop.Keccak
