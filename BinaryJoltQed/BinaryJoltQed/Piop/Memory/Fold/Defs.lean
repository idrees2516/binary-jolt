import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The fold of 256 column values into 128 partials

A committed table has 256 columns. A claim about the table at a row point lists the 256 column
values there. The verifier draws a column point of 8 coordinates. It folds the values in the
top column bit with the last coordinate $h$. This leaves 128 partial claims, one for each pair of
columns $i$ and $128 + i$. The commitment opening then checks these 128 partials.

Two memory batches end with this fold: the committed-image batch and the advice batch.
`Memory.Fold.Proofs` proves the soundness bound of the fold once for both.

## Main definitions

* `columnPartials`: the 128 partials of 256 column values at the last column coordinate.
-/

namespace BinaryJoltQed.Piop.Memory.Fold

open BinaryJoltQed.Verifier.Transcript

/-- **The 128 partials** of 256 column values $v$ at the last column coordinate $h$.
Partial $i$ is $v_i + h (v_i + v_{128+i})$. This is the extension in the top column bit at $h$.
Over $\mathbb{F}_{2^{128}}$ it equals $(1 + h) v_i + h v_{128+i}$.

In Lean, `Fin.castAdd 128 i` is column $i$ and `Fin.natAdd 128 i` is column $128 + i$.

The image batch folds in `crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims`.
The advice batch folds in `crates/binary-jolt-verifier/src/advice/reduction.rs::finish`. -/
def columnPartials (values : Fin 256 → F128) (h : F128) : Fin 128 → F128 :=
  fun i => values (Fin.castAdd 128 i) + h * (values (Fin.castAdd 128 i) + values (Fin.natAdd 128 i))

end BinaryJoltQed.Piop.Memory.Fold
