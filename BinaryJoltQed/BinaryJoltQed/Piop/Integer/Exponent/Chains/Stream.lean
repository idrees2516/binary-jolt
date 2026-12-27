import BinaryJoltQed.Piop.Chains.Defs.Layer
import BinaryJoltQed.Piop.Integer.Exponent.Defs.ProtocolSpec

/-!
# The BitZ layers as a stream of the chain combinator

The BitZ forest and the Keccak GKR run as one chain of ticks. This file makes the BitZ layers a
`Chains.LayerStream` with Rust's messages and draws.

Each layer has the integer protocol's messages and errors.
* Its lone form has the messages of `layerProtocolSpec`, the integer protocol's layer, and its
  error `layerRoundError`.
* Its opening in a shared tick binds the input claim and draws nothing.
* It has `parentVars` rounds of degree `5`, Rust's `ARITY + 1`. Its report is the four children.
* Its closing draws the two-coordinate child selector, at error `2 / 2 ^ 128`.

The verifier and prover steps of a layer are inputs (`BitzLayerSteps`). The stream also takes the
soundness of each layer as an input. The integer protocol's layer (`exponentLayer`) runs over
its own oracle bundle, while the chain runs both streams over one bundle. So it cannot be used
here as it stands.

## Main definitions

* `BitzLayerSteps`: the steps of one BitZ layer, with Rust's messages and draws.
* `bitzLayer`: one BitZ layer as a `Chains.Layer`.
* `bitzStream`: the BitZ layers as a `Chains.LayerStream`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open scoped ENNReal
open Interactive Interaction BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Chains (Layer LayerStream)

/-- **The degree of a BitZ round in a shared tick**: `5`, Rust's `ARITY + 1`. The round
polynomial is an equality factor times the product of four children.
`crates/binary-jolt-verifier/src/chains.rs:141` (`Tick::shared_degrees`) -/
def bitzTickDegree : ℕ := 5

/-- **The steps of BitZ layer `layer`**, over the oracles `O` with statements `X`.

The message and challenge types are Rust's. Only the verifier logic and honest values are left
open.
* `alone` runs the layer alone. It has the messages of the integer protocol's layer.
* `opening` binds the input claim. It sends and draws nothing.
* `claimedSum`, `summand` give the Sum-check claim of the layer's `parentVars` rounds.
* `report` gives the four honest children at a point. `term` is what the verifier computes.
* `closing` draws the two-coordinate child selector and forms the next claim.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`) -/
structure BitzLayerSteps (O : OracleBundle) (X : Type) {bits : ℕ}
    (schedule : ExponentSchedule bits) (layer : ℕ) where
  /-- The layer run alone, with the integer protocol's messages. -/
  alone : Step O X X (layerProtocolSpec schedule layer)
  /-- What the verifier knows after the opening. -/
  Claim : Type
  /-- The opening: it binds the input claim and draws nothing. -/
  opening : Step O X Claim OracleProtocolSpec.done
  /-- The claimed sum of the summand. -/
  claimedSum : Claim → F128
  /-- The summand in the layer's `parentVars` variables. -/
  summand : Claim → O.Data → MvPolynomial (Fin (schedule.parentVars layer)) F128
  /-- The four honest children at a point. -/
  report : Claim → (Fin (schedule.parentVars layer) → F128) → O.Data → Fin 4 → F128
  /-- The term the verifier computes from four children at a point. -/
  term : Claim → (Fin (schedule.parentVars layer) → F128) → (Fin 4 → F128) → F128
  /-- The closing: it draws the child selector and forms the next claim. -/
  closing : Step O (Claim × (Fin (schedule.parentVars layer) → F128) × (Fin 4 → F128)) X
    selectorProtocolSpec

variable {O : OracleBundle} {X : Type} {bits : ℕ} (schedule : ExponentSchedule bits)

/-- **BitZ layer `layer` as a layer of the chain combinator.**

The lone form has the integer protocol's messages and errors: `4 / 2 ^ 128` per round and
`2 / 2 ^ 128` for the selector. The opening draws nothing and costs nothing. The member form
has `parentVars layer` rounds of degree `5`. The report is the four children. The closing
draws the selector and costs `2 / 2 ^ 128`.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:383` (`Tick::verify`, the opening),
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:453` (`Tick::verify`, the closing),
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:261` (`verify_layer`) -/
def bitzLayer {layer : ℕ} (steps : BitzLayerSteps O X schedule layer) : Layer O X where
  aloneSpec := layerProtocolSpec schedule layer
  alone := steps.alone
  aloneError := layerRoundError schedule layer
  Claim := steps.Claim
  openSpec := OracleProtocolSpec.done
  opening := steps.opening
  openError := fun _ => 0
  claimedSum := steps.claimedSum
  rounds := schedule.parentVars layer
  degrees := fun _ => bitzTickDegree
  summand := steps.summand
  Report := Fin 4 → F128
  report := steps.report
  term := steps.term
  closeSpec := selectorProtocolSpec
  closing := steps.closing
  closeError := fun _ => 2 * fieldAtom

/-- **The BitZ layers as a stream**: layer `i` is `bitzLayer (steps i)`, for each of the
schedule's `layerCount` layers.

Read the premises as follows.
* `steps i` gives the steps of layer `i`.
* `language i` is the claim before layer `i`.
* `sound` says each layer is sound between the claims before and after it. A stream must carry
  this fact; this file does not prove it.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:290` (`verify_chains`) -/
def bitzStream (steps : ∀ layer, BitzLayerSteps O X schedule layer)
    (language : ℕ → Set (X × O.Data))
    (sound : ∀ i, i < schedule.layerCount →
      (bitzLayer schedule (steps i)).Sound (language i) (language (i + 1))) :
    LayerStream O X where
  layers := List.ofFn fun i : Fin schedule.layerCount => bitzLayer schedule (steps i)
  language := language
  sound i h := by
    rw [List.getElem_ofFn]
    exact sound i (by simpa using h)

variable {schedule}

/-- The BitZ stream has the schedule's `layerCount` layers. -/
@[simp] theorem bitzStream_length (steps : ∀ layer, BitzLayerSteps O X schedule layer)
    (language : ℕ → Set (X × O.Data)) (sound) :
    (bitzStream schedule steps language sound).layers.length = schedule.layerCount := by
  simp [bitzStream]

/-- The layer at position `i` of the BitZ stream is `bitzLayer (steps i)`. -/
theorem eq_bitzLayer_of_mem_zipIdx {steps : ∀ layer, BitzLayerSteps O X schedule layer}
    {language : ℕ → Set (X × O.Data)} {sound} {u : Layer O X} {i : ℕ}
    (h : (u, i) ∈ (bitzStream schedule steps language sound).layers.zipIdx) :
    u = bitzLayer schedule (steps i) := by
  have hu := (List.mem_zipIdx h).2.2
  simp only [bitzStream, List.getElem_ofFn] at hu
  exact hu

/-- Every layer of the BitZ stream is `bitzLayer (steps i)` for some `i`. -/
theorem exists_eq_bitzLayer_of_mem {steps : ∀ layer, BitzLayerSteps O X schedule layer}
    {language : ℕ → Set (X × O.Data)} {sound} {u : Layer O X}
    (h : u ∈ (bitzStream schedule steps language sound).layers) :
    ∃ i, u = bitzLayer schedule (steps i) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i, rfl⟩

end BinaryJoltQed.Piop.Integer
