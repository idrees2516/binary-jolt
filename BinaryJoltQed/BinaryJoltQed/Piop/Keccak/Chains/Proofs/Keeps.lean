import BinaryJoltQed.Piop.Keccak.Chains.Stream
import BinaryJoltQed.Piop.Chains.Defs.Widen

/-!
# Every step of a Keccak layer returns its input data

The chain runs the Keccak stream beside the BitZ stream, so both read one larger bundle. A step
can move to a larger bundle when it returns its input data on every transcript
(`StageProof.Keeps`). This file proves that for every step of a Keccak layer. The Keccak stream
on a larger bundle (`widenedKeccakStream`) takes `chainLayer_keepsData` as its premise.

## Main statements

* `keeps_sumcheckRounds`: the Sum-check rounds return their input data.
* `keeps_layerAlone`, `keeps_layerOpening`, `keeps_layerClosing`: so do the lone form, the
  opening and the closing of every Keccak layer.
* `chainLayer_keepsData`: every step of a Keccak layer returns its input data.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Chains (Layer)
open BinaryJoltQed.Piop.Integer.StageProof (Keeps keeps_loop)

variable {shape : Shape} (params : Params F128)

/-! ### Every step returns its input data -/

/-- **The Sum-check rounds return their input data** on every transcript. Each round sends a
message and draws a challenge, and leaves the tables alone. -/
theorem keeps_sumcheckRounds {M : Type} (B : OracleBundle) (n : ℕ)
    (step : Fin n → M → F128 → F128 → F128) (honest : B.Data → Fin n → (Fin n → F128) → M)
    (start : F128) : Keeps (sumcheckRounds B n step honest start) := by
  unfold sumcheckRounds
  exact keeps_loop (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) _

/-- **The lone form of a Keccak layer returns its input data** on every transcript. -/
theorem keeps_layerAlone (k : Fin shape.depth) (x : LayerState shape F128) :
    Keeps (layerAlone params k x) := by
  unfold layerAlone keccakLayerWith
  exact Integer.StageProof.Keeps.bind (fun _ _ => rfl) fun _ =>
    Integer.StageProof.Keeps.bind (keeps_sumcheckRounds _ _ _ _ _) fun _ =>
    Integer.StageProof.Keeps.bind (keeps_sumcheckRounds _ _ _ _ _) fun _ _ _ => rfl

/-- **The opening of a Keccak layer returns its input data** on every transcript. -/
theorem keeps_layerOpening (k : Fin shape.depth) (x : LayerState shape F128) :
    Keeps (layerOpening params k x) :=
  fun _ _ => rfl

/-- **The closing of a Keccak layer returns its input data** on every transcript. -/
theorem keeps_layerClosing (k : Fin shape.depth)
    (x : OpenedLayer shape × (Fin (shape.yVars + localVars) → F128) × (Fin 3 → F128)) :
    Keeps (layerClosing params k x) :=
  fun _ _ => rfl

/-! ### A whole Keccak layer -/

variable [SampleableType params.productPoints]

/-- **Every step of Keccak layer `k` returns its input data**: the lone form, the opening and the
closing. -/
theorem chainLayer_keepsData (k : Fin shape.depth) : (chainLayer params k).KeepsData where
  alone := keeps_layerAlone params k
  opening := keeps_layerOpening params k
  closing := keeps_layerClosing params k

end BinaryJoltQed.Piop.Keccak
