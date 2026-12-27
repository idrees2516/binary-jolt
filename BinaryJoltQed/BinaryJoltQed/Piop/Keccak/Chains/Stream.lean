import BinaryJoltQed.Piop.Chains.Defs
import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction
import BinaryJoltQed.Piop.Keccak.Chains.Summand
import BinaryJoltQed.Piop.Keccak.Proofs.PackedProduct

/-!
# The Keccak GKR layers as a stream of the chain combinator

Each of the `depth` layers of the Keccak GKR becomes a `Chains.Layer` over the committed tables.
The statement between layers is `LayerState`: the challenges so far and the current claim.

* The *lone form* (`layerAlone`) is the layer of `keccakGkr`. Both are instances of
  `keccakLayerWith`, so they have the same messages, challenges and checks. Only the honest
  prover differs: here it is chosen from the claim of this layer alone (`stepProver`), not from
  the whole reduction.
* The *member form* splits the layer as a shared tick of Rust does. The opening (`layerOpening`)
  sends the product coefficients, checks their projection and draws the product point `s`. Its
  Sum-check claim is the product polynomial at `s`. The tick runs `yVars + 11` rounds of degree
  three on `layerSummand`. The report is the three terminal values. The closing (`layerClosing`)
  draws `β` and forms the next claim.

The language before layer `k` (`streamLanguage`) says that the claim holds on the states at
level `k`. The stream itself needs the soundness of every layer, so it is built in
`BinaryJoltQed.Piop.Keccak.Chains.Proofs.Stream`.

## Main definitions

* `stepProver`, `stepProduct`: the honest messages of one layer.
* `layerAlone`: the lone form.
* `OpenedLayer`, `layerOpening`, `layerReport`, `layerTick`, `layerClosing`: the member form.
* `chainLayer`: layer `k` as a `Chains.Layer`.
* `streamLanguage`: the claim before each layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript

variable {shape : Shape}

/-! ### Honest messages -/

/-- **The honest prover of layer `k` from its claim alone.** It is `honestLayerProver` on the
states at level `k + 1`, the states before the round. When the claim holds at level `k`, its
messages make the layer verifier accept for every challenge, with a next claim that holds at
level `k + 1` (`stepProver_spec`).
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
def stepProver (params : Params F128) (k : Fin shape.depth) (claim : Claim shape F128)
    (tables : KeccakTables) : LayerProver shape F128 params.rmfe.productBits :=
  honestLayerProver params claim (levelStates shape tables.start (k.val + 1))

/-- The relations inside layer `k` for the claim `claim`, the tables and the product point `s`.
They read the states at level `k + 1`. -/
def stepFrame (params : Params F128) (k : ℕ) (claim : Claim shape F128) (tables : KeccakTables)
    (s : F128) : LayerFrame shape F128 :=
  ⟨params.rmfe, levelStates shape tables.start (k + 1), s, claim.point, claim.weights⟩

/-- **The honest product coefficients of layer `k`.** They are the coefficients of the packed
product polynomial (`packedProduct`) of the claim on the states at level `k + 1`. This is an
explicit term with no choice. It is defined for every claim, true or false.

`stepProduct_spec` states one direction only, under two premises. Suppose the packing is correct
and the claim holds at level `k`. Then these coefficients pass the product check. At every
product point they also give the first pack relation. Nothing is claimed for a false claim.
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
def stepProduct (params : Params F128) (k : Fin shape.depth) (claim : Claim shape F128)
    (tables : KeccakTables) : Fin params.rmfe.productBits → F128 :=
  packedProduct params.rmfe claim (levelStates shape tables.start (k.val + 1))

/-! ### The lone form -/

/-- **The lone form of layer `k`.** It is `keccakLayerWith` with the honest prover `stepProver`,
which reads the claim of this layer alone. So it has the verifier of `keccakLayer`
(`oracleVerifier_keccakLayerWith`); only the honest messages differ.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383` (`advance_layer`) -/
def layerAlone (params : Params F128) (k : Fin shape.depth) :
    Step (keccakTables shape F128) (LayerState shape F128) (LayerState shape F128)
      (layerProtocolSpec params shape) :=
  keccakLayerWith params k fun state tables => stepProver params k state.claim tables

/-! ### The member form -/

/-- **The statement after the opening of a layer in a shared tick**: the layer state, the
product point `s` and the claimed sum, the product polynomial at `s`. -/
structure OpenedLayer (shape : Shape) where
  /-- The layer state before the layer. -/
  state : LayerState shape F128
  /-- The product point `s`. -/
  productPoint : F128
  /-- The claimed sum of the layer's summand: the product polynomial at `s`. -/
  sum : F128

/-- **The opening of layer `k` in a shared tick.** The prover sends the product coefficients.
The verifier checks their projection against the claim and draws `s` from `productPoints`. The
Sum-check claim is the product polynomial at `s`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:508` (`VerificationClaim::layer_prologue`) -/
def layerOpening (params : Params F128) (k : Fin shape.depth) :
    Step (keccakTables shape F128) (LayerState shape F128) (OpenedLayer shape)
      (openLayerProtocolSpec params) :=
  fun state => (openLayer params k state.claim
      (fun tables => stepProduct params k state.claim tables) state).mapStmt
    fun opened => ⟨state, opened.2, polyEval opened.1 opened.2⟩

/-- **The honest report of layer `k`**: the three linear parts of the round at the pack and
position coordinates of the point.
`crates/binary-jolt-keccak-gkr/src/verify.rs:524` (`VerificationClaim::layer_terminals`) -/
def layerReport (params : Params F128) (k : ℕ) (opened : OpenedLayer shape)
    (point : Fin (shape.yVars + localVars) → F128) (tables : KeccakTables) : Fin 3 → F128 :=
  (stepFrame params k opened.state.claim tables opened.productPoint).values (tickPack point)
    (tickLocal point)

/-- **The term of a report in a shared tick**: the equality polynomial of the claim's pack and
segment point with the tick's pack coordinates, times the terminal expression `layerTerm`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:433-437,440-442`
(`Tick::verify`, `keccak_term`) -/
def layerTick (params : Params F128) (opened : OpenedLayer shape)
    (point : Fin (shape.yVars + localVars) → F128) (terminals : Fin 3 → F128) : F128 :=
  eqPoints opened.state.claim.point (tickPack point) *
    layerTerm opened.state.claim.weights
      (∑ i, instanceWeights params.rmfe opened.productPoint i) terminals (tickLocal point)

/-- **The closing of layer `k` in a shared tick.** The verifier draws `β`. The next claim combines
the reported terminal values with `β` at the tick's pack coordinates. The layer records its
challenges `(s, pack, local, β)`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:422` (`set_pack_segment_point`),
`crates/binary-jolt-keccak-gkr/src/verify.rs:557` (`VerificationClaim::layer_draw`) -/
def layerClosing (params : Params F128) (k : Fin shape.depth) :
    Step (keccakTables shape F128)
      (OpenedLayer shape × (Fin (shape.yVars + localVars) → F128) × (Fin 3 → F128))
      (LayerState shape F128) (drawProtocolSpec F128) :=
  protocol
    input ending, oracles tables
    verifier sends challenge beta : F128
    output ⟨Function.update ending.1.state.layers k
          (ending.1.productPoint, tickPack ending.2.1, tickLocal ending.2.1, beta),
        nextClaim (instanceWeights params.rmfe ending.1.productPoint) (tickPack ending.2.1)
          (tickLocal ending.2.1) beta ending.2.2⟩,
      oracles tables

/-! ### The layer and the languages -/

/-- **Layer `k` of the Keccak GKR as a layer of the chain combinator.** The lone form is
`layerAlone` with the errors `layerRoundError`. The member form has `yVars + 11` rounds of degree
three on `layerSummand`. The opening costs `(productBits - 1) / |S|` for `s`, the closing
`2 / |F|` for `β`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`verify_layer`) -/
def chainLayer (params : Params F128) [SampleableType params.productPoints]
    (k : Fin shape.depth) : Chains.Layer (keccakTables shape F128) (LayerState shape F128) where
  aloneSpec := layerProtocolSpec params shape
  alone := layerAlone params k
  aloneError := layerRoundError params shape
  Claim := OpenedLayer shape
  openSpec := openLayerProtocolSpec params
  opening := layerOpening params k
  openError := fun _ =>
    ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞)
  claimedSum := OpenedLayer.sum
  rounds := shape.yVars + localVars
  degrees := fun _ => 3
  summand := fun opened tables =>
    layerSummand (stepFrame params k opened.state.claim tables opened.productPoint)
  Report := Fin 3 → F128
  report := layerReport params k
  term := layerTick params
  closeSpec := drawProtocolSpec F128
  closing := layerClosing params k
  closeError := fun _ => fieldShare F128 2

/-- **The claim before layer `i`**: the layer claim holds on the states at level `i`. Level `0`
is the end of each segment, and level `depth` its start. -/
def streamLanguage (shape : Shape) (i : ℕ) :
    Set (LayerState shape F128 × (keccakTables shape F128).Data) :=
  {x | x.1.claim.Holds (levelStates shape x.2.start i)}

end BinaryJoltQed.Piop.Keccak
