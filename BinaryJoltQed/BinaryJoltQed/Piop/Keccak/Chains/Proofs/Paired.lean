import BinaryJoltQed.Piop.Chains.Proofs
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Stream

/-!
# The Keccak stream next to another stream

The chain combinator runs two streams of layer sum-checks side by side. In Rust the first stream
is the integer exponent forest and the second is the Keccak GKR. This file puts the Keccak stream
in the second slot, next to any first stream over the same committed tables. It specializes the
completeness and soundness of the chain to this pair.

The error of the chain charges each challenge to a layer run alone or to a shared tick. A Keccak
layer contributes these terms (`chainLayer_errors`):
* run alone, the errors `layerRoundError` of the merged reduction;
* in a tick, `(productBits - 1) / |S|` for the product point `s` at the opening;
* in a tick, `yVars + 11` rounds of degree three, each charged `d / |F|` with `d` the tick's degree
  bound in that round;
* in a tick, `2 / |F|` for `β` at the closing.

## Main statements

* `keccakStream_layers`, `keccakStream_length`: the layers of the Keccak stream.
* `chainLayer_errors`: the Keccak terms of the chain's error.
* `chains_keccak_complete`, `chains_keccak_round_by_round_sound`: the chain of any first stream
  and the Keccak stream is complete and round-by-round sound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct)

/-- **The layers of the Keccak stream** are `chainLayer params k` for `k < depth`, in protocol
order. -/
theorem keccakStream_layers :
    (keccakStream params hcorrect (shape := shape)).layers = List.ofFn (chainLayer params) :=
  rfl

/-- The Keccak stream has `depth` layers. -/
theorem keccakStream_length :
    (keccakStream params hcorrect (shape := shape)).layers.length = shape.depth := by
  rw [keccakStream_layers, List.length_ofFn]

/-- **The Keccak terms of the chain's error.** Layer `k` of the Keccak stream is charged:
* run alone, the errors `layerRoundError` of the merged reduction at its challenges;
* at its opening, `(productBits - 1) / |S|` for the product point `s`, with `S` the product
  points;
* in a tick, `yVars + 11` Sum-check rounds of degree three;
* at its closing, `2 / |F|` for `β`.

These are the fields of `chainLayer` that `chainsError` reads.
`crates/binary-jolt-keccak/src/schedule.rs:67` (`challenge_policy`) -/
theorem chainLayer_errors (k : Fin shape.depth) :
    (chainLayer params k).aloneError = layerRoundError params shape ∧
      (chainLayer params k).openError = (fun _ =>
        ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞)) ∧
      (chainLayer params k).rounds = shape.yVars + localVars ∧
      (chainLayer params k).degrees = (fun _ => 3) ∧
      (chainLayer params k).closeError = fun _ => fieldShare F128 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {X : Type} (first : LayerStream (keccakTables shape F128) X)

/-- The output language of the chain, with the Keccak claim after its last layer: at level
`depth`, the start of each segment. -/
theorem chainsOutput_keccak :
    chainsOutput (some first) (some (keccakStream params hcorrect)) =
      pairLanguage (first.language first.layers.length) (streamLanguage shape shape.depth) := by
  show pairLanguage _ ((keccakStream params hcorrect).language
    (keccakStream params hcorrect).layers.length) = _
  rw [keccakStream_length]
  rfl

/-- **The chain of a first stream and the Keccak stream is perfectly complete.** Suppose the first
stream's claim holds before its first layer, and the Keccak claim holds at level `0`. Then the
honest prover makes the verifier accept. The first stream's claim holds after its last layer, and
the Keccak claim holds at level `depth`.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem chains_keccak_complete :
    Choreo.PerfectlyComplete (chains (some first) (some (keccakStream params hcorrect)))
      {x | x.1 ∈ pairLanguage (first.language 0) (streamLanguage shape 0)}
      {y | y.1 ∈ pairLanguage (first.language first.layers.length)
        (streamLanguage shape shape.depth)} := by
  rw [← chainsOutput_keccak params hcorrect first]
  exact chains_complete (some first) (some (keccakStream params hcorrect))

/-- **The chain of a first stream and the Keccak stream is round-by-round sound.** Start from a
pair of claims that is false: the first stream's claim before its first layer, or the Keccak
claim at level `0`. Then each challenge makes the pair true with probability at most its error.
The pair after the last layers is the first stream's last claim and the Keccak claim at level
`depth`.

The error is `chainsError`. With both streams present it is `alignedErrorRev` of the two
reversed layer lists, and the Keccak terms are those of `chainLayer_errors`.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem chains_keccak_round_by_round_sound :
    (Choreo.oracleVerifier
        (chains (some first) (some (keccakStream params hcorrect)))).rbrSoundnessUsing
      (pairLanguage (first.language 0) (streamLanguage shape 0))
      (pairLanguage (first.language first.layers.length) (streamLanguage shape shape.depth))
      ⟨Choreo.uniformDraw _⟩
      (alignedErrorRev first.layers.reverse (List.ofFn (chainLayer params)).reverse) := by
  rw [← chainsOutput_keccak params hcorrect first]
  exact chains_round_by_round_sound (some first) (some (keccakStream params hcorrect))

end BinaryJoltQed.Piop.Keccak
