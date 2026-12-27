import BinaryJoltQed.Piop.Chains.Proofs.Widen
import BinaryJoltQed.Piop.Keccak.Chains.Widen
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Paired
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.TickPrice

/-!
# The Keccak layers on a larger oracle bundle

The chain runs the Keccak stream on a larger bundle (`widenedKeccakStream`). This file states
its layers, and prices a shared tick with a moved Keccak layer. That price is the price of a
tick with the Keccak layer itself (`widenedTick_pathError_le_rounds`).

## Main statements

* `widenedKeccakStream_layers`, `widenedKeccakStream_length`: the layers of the moved stream.
* `widenedTick_pathError_le_rounds`: the price of a tick with a moved Keccak layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak.Concrete

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct) {J : OracleBundle}
  (route : OracleMap J (keccakTables shape F128))

/-- **The layers of the Keccak stream on a larger bundle** are the moved layers `chainLayer
params k`, for `k < depth`, in protocol order. -/
theorem widenedKeccakStream_layers :
    (widenedKeccakStream params hcorrect route).layers =
      List.ofFn fun k => (chainLayer params k).widen route := by
  rw [widenedKeccakStream, LayerStream.widen_layers, keccakStream_layers, List.map_ofFn]
  rfl

/-- The Keccak stream on a larger bundle has `depth` layers. -/
theorem widenedKeccakStream_length :
    (widenedKeccakStream params hcorrect route).layers.length = shape.depth := by
  rw [widenedKeccakStream_layers, List.length_ofFn]

/-! ### The price of a shared tick with a moved Keccak layer -/

/-- **The cost of one shared tick with a moved Keccak layer, with Rust's parameters.** It is the
price of `keccakTick_pathError_le_rounds`, for the Keccak layer `k` moved along `route`. The
partner layer `u` on `J` has opening and closing costs at most `opening` and `closing`, at most
`R` rounds and degrees at most `D`. Then the tick costs at most `pairedTickRoundsBound`. Both
follow from `tick_pathError_le_pairedTickRoundsBound`, since moving a layer keeps its costs.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem widenedTick_pathError_le_rounds (hparams : params = ghashParams) {X : Type}
    (u : Layer J X) {opening closing : ℝ≥0∞} {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (tickSpec u ((chainLayer params k).widen route))) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u ((chainLayer params k).widen route)) path,
      tickError u ((chainLayer params k).widen route) node ≤
        pairedTickRoundsBound shape.layerRounds opening closing R D := by
  subst hparams
  exact tick_pathError_le_pairedTickRoundsBound u ((chainLayer ghashParams k).widen route) hopen
    hclose hrounds hdegrees
    (fun path => (messageDraw_pathError _ _ _ path).le.trans ghash_productError_le)
    (fun path => (draw_pathError _ _ path).le) le_rfl (fun _ => le_rfl) path

end BinaryJoltQed.Piop.Keccak
