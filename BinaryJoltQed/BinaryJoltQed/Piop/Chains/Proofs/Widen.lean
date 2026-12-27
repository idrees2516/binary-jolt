import BinaryJoltQed.Piop.Chains.Defs.Widen

/-!
# The layers of a layer stream on a larger oracle bundle

A stream moves to a larger bundle through `LayerStream.widen`. This file states what its layers
are: the layers of the original stream, each moved along the same oracle map.

## Main statements

* `LayerStream.widen_layers`: the layers of the moved stream are the moved layers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open Interactive Interaction

variable {O J : OracleBundle} {X : Type}

/-- **The layers of a stream on a larger bundle are the moved layers.** Moving the stream `a`
along `route` moves each of its layers along `route`, in the same order. -/
@[simp] theorem LayerStream.widen_layers (a : LayerStream O X) (route : OracleMap J O)
    (keeps : ∀ u ∈ a.layers, u.KeepsData) :
    (a.widen route keeps).layers = a.layers.map fun u => u.widen route :=
  rfl

end BinaryJoltQed.Piop.Chains
