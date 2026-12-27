import BinaryJoltQed.Piop.Chains.Defs.MergedTick
import BinaryJoltQed.Piop.Keccak.Chains.Stream

/-!
# The opening of a Keccak GKR layer, split at its product point

Rust's Keccak opening reads the product coefficients, checks their projection and then draws the
product point `s`. The merged tick draws `s` together with the two batching coefficients. So it
needs the opening without its last draw. This file states the opening of layer `k` as a
`Chains.SplitOpening`.

* The body (`layerBody`) sends the product coefficients and checks their projection.
* The point is `s`, drawn from `productPoints`.
* The finish (`layerFinish`) forms the claim `OpenedLayer`: the product polynomial at `s`.

The body costs nothing, since it has no challenge. The point costs the opening's error
`(productBits - 1) / |S|`. The proofs are in
`BinaryJoltQed.Piop.Keccak.Chains.Proofs.SplitOpening`.

## Main definitions

* `layerBodySpec`, `layerBody`: the product message and its check.
* `layerFinish`: the claim from the body's output and the product point.
* `layerSplitOpening`: the opening of layer `k` as a split opening.
* `honestProductLanguage`: the body's output carries the honest product coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript

variable {shape : Shape}

/-- The messages and challenges of the body: the product coefficients, and nothing after them. -/
abbrev layerBodySpec (params : Params F128) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin params.rmfe.productBits → F128) fun _ =>
    OracleProtocolSpec.done

/-- **The body of the opening of layer `k`.** The prover sends the product coefficients. The
verifier checks their projection against the claim. The output is the layer state and the
coefficients. There is no challenge.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122` (`layer_prologue`) -/
def layerBody (params : Params F128) (k : Fin shape.depth) :
    Step (keccakTables shape F128) (LayerState shape F128)
      (LayerState shape F128 × (Fin params.rmfe.productBits → F128)) (layerBodySpec params) :=
  protocol
    input state, oracles tables
    prover sends product : Fin params.rmfe.productBits → F128 :=
      stepProduct params k state.claim tables
    verifier checks "product" : checkProduct params.rmfe k state.claim product
    output (state, product), oracles tables

/-- **The claim after the product point.** It is the layer state, the point `s` and the product
polynomial at `s`, as in `layerOpening`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:149-152` (`layer_prologue`, `evaluate`) -/
def layerFinish (params : Params F128)
    (m : LayerState shape F128 × (Fin params.rmfe.productBits → F128))
    (s : params.productPoints) : OpenedLayer shape :=
  ⟨m.1, s, polyEval m.2 s⟩

/-- **The opening of layer `k` as a split opening.** The body is `layerBody`. The point is the
product point `s` from `productPoints`. The finish is `layerFinish`. The body's error is zero,
since it draws nothing. The point's error is the opening's error in `chainLayer`.

The premise `SampleableType params.productPoints` lets the verifier draw `s` uniformly.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122` (`layer_prologue`) -/
def layerSplitOpening (params : Params F128) [SampleableType params.productPoints]
    (k : Fin shape.depth) :
    Chains.SplitOpening (keccakTables shape F128) (LayerState shape F128) (OpenedLayer shape) where
  Mid := LayerState shape F128 × (Fin params.rmfe.productBits → F128)
  bodySpec := layerBodySpec params
  body := layerBody params k
  bodyError := fun _ => 0
  Point := params.productPoints
  finish := layerFinish params
  pointError := ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞)

/-- **The body's output carries the honest product.** The coefficients are the honest product
coefficients `stepProduct` of the state's claim on the tables. This is the language between the
body and the point. A dishonest product agrees with the honest one at few product points. -/
def honestProductLanguage (params : Params F128) (k : Fin shape.depth) :
    Set ((LayerState shape F128 × (Fin params.rmfe.productBits → F128)) ×
      (keccakTables shape F128).Data) :=
  {x | x.1.2 = stepProduct params k x.1.1.claim x.2}

end BinaryJoltQed.Piop.Keccak
