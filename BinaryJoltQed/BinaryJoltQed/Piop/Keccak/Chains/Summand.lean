import BinaryJoltQed.Piop.Keccak.Defs.Rounds
import BinaryJoltQed.Piop.Hosted.Defs.Summand

/-!
# The summand of a Keccak GKR layer as a polynomial

Inside a shared tick, a Keccak GKR layer runs its rounds as a plain Sum-check. The summand has
one variable per round: first the `yVars` pack and segment variables, then the eleven position
variables. At a point `(y, x)` it is

  `eq(point, y) · W(x) · (κ · u0(y, x) + (κ + u1(y, x)) · u2(y, x))`,

where `point` is the pack and segment point of the claim, `W` the position weights, `κ` the sum
of the instance weights and `u0`, `u1`, `u2` the three linear parts of the round. This is the
equality factor times the layer polynomial `LayerFrame.poly`. Each factor is multilinear, so the
summand has degree at most three in every variable.

The lone form folds the equality factor into the pack rounds instead (`eqRound`). Both forms sum
the same function over the Boolean cube.

## Main definitions

* `tickPack`, `tickLocal`: the pack and position coordinates of a point of the tick.
* `eqPoints`: the equality polynomial of two points.
* `bitPolynomial`, `pointPolynomial`: the equality polynomial at a Boolean index and at a point.
* `linearPolynomial`, `weightsPolynomial`: the linear parts and the position weights.
* `layerSummand`: the summand of a layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open MvPolynomial

variable {F : Type} [Field F] {shape : Shape}

/-- The pack and segment coordinates of a point of a layer's rounds: the first `yVars`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:426` (`Tick::verify`) -/
def tickPack (z : Fin (shape.yVars + localVars) → F) : Fin shape.yVars → F :=
  fun j => z (Fin.castAdd localVars j)

/-- The position coordinates of a point of a layer's rounds: the last eleven.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:426` (`Tick::verify`) -/
def tickLocal (z : Fin (shape.yVars + localVars) → F) : Fin localVars → F :=
  fun j => z (Fin.natAdd shape.yVars j)

/-- **The equality polynomial of two points**: the product over coordinates of
`a i · b i + (1 - a i) · (1 - b i)`. On Boolean points it is one when they agree and zero
otherwise. `crates/binary-jolt-verifier/src/points.rs:85` (`eq`) -/
def eqPoints {n : ℕ} (a b : Fin n → F) : F :=
  ∏ i, (a i * b i + (1 - a i) * (1 - b i))

/-- The equality polynomial at the Boolean index `b`, least significant bit first. Its value at
a point `r` is `eqAt r b`. -/
def bitPolynomial (n b : ℕ) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, if b.testBit i.val then X i else 1 - X i

/-- The equality polynomial at the point `a`. Its value at a point `r` is `eqPoints a r`. -/
def pointPolynomial {n : ℕ} (a : Fin n → F) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, (C (a i) * X i + C (1 - a i) * (1 - X i))

/-- A polynomial in the pack and segment variables, read in the variables of a layer. -/
def onPack (p : MvPolynomial (Fin shape.yVars) F) : MvPolynomial (Fin (shape.yVars + localVars)) F :=
  rename (Fin.castAdd localVars) p

/-- A polynomial in the position variables, read in the variables of a layer. -/
def onLocal (p : MvPolynomial (Fin localVars) F) : MvPolynomial (Fin (shape.yVars + localVars)) F :=
  rename (Fin.natAdd shape.yVars) p

/-- **The linear part `shift` of a layer as a polynomial**: the multilinear extension of
`frame.linearTable shift` in the pack and position variables. Its value is `frame.linearAt`.
`crates/binary-jolt-keccak-gkr/src/round_state.rs:17` (`pre_chi`) -/
def linearPolynomial (frame : LayerFrame shape F) (shift : ℕ) :
    MvPolynomial (Fin (shape.yVars + localVars)) F :=
  ∑ b : Fin (2 ^ shape.yVars), ∑ j : Fin (2 ^ localVars),
    onPack (bitPolynomial shape.yVars b.val) * onLocal (bitPolynomial localVars j.val) *
      C (frame.linearTable shift b.val j.val)

/-- **The position weights of a layer as a polynomial** in the position variables. Its value is
`weightsAt frame.weights`.
`crates/binary-jolt-keccak-gkr/src/verify/weights.rs:34` (`Weights::at_point`) -/
def weightsPolynomial (frame : LayerFrame shape F) :
    MvPolynomial (Fin (shape.yVars + localVars)) F :=
  ∑ j : Fin 1600, onLocal (bitPolynomial localVars j.val) * C (frame.weights j)

/-- **The summand of a layer in a shared tick.** It is the equality polynomial at the claim's
pack and segment point, times the layer polynomial: the weights times
`κ · u0 + (κ + u1) · u2`. Here `κ` is the sum of the instance weights at the product point.
The tick checks its value at the final point against the reported terminal values.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:430` (`Tick::verify`),
`crates/binary-jolt-keccak-gkr/src/verify.rs:188` (`layer_term`) -/
def layerSummand (frame : LayerFrame shape F) : MvPolynomial (Fin (shape.yVars + localVars)) F :=
  let kappa := ∑ i, instanceWeights frame.rmfe frame.productPoint i
  onPack (pointPolynomial frame.point) *
    (weightsPolynomial frame *
      (C kappa * linearPolynomial frame 0 +
        (C kappa + linearPolynomial frame 1) * linearPolynomial frame 2))

end BinaryJoltQed.Piop.Keccak
