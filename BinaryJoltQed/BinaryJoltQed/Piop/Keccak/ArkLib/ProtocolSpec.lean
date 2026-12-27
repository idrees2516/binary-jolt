import ArkLib.Interactive.Choreo.CheckedSteps
import ArkLib.Interactive.Choreo.Soundness
import BinaryJoltQed.Piop.Keccak.Defs.Chain

/-!
# Message and challenge types of the Keccak GKR

The Keccak GKR verifier reads the proof in this order
(`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify`):
1. the head: the verifier draws the segment point and the lane point;
2. the committed scalar, sent only when there is more than one segment;
3. `depth` layers. Each layer sends the product coefficients, draws the product point `s`, runs
   the pack and segment rounds and the eleven position rounds, sends the three terminal values
   and draws `β`;
4. the tail. For more than one segment it runs the middle slot rounds and sends the middle word.
   It then runs the four low instance rounds and the input slot rounds, sends the 64 bit slices
   and draws the slice point `ρ`.

Each sum-check round is one message and then one challenge. An empty vector makes no move.

## Main definitions

* `roundProtocolSpec`, `roundsProtocolSpec`, `valuesProtocolSpec`: the shared building blocks.
* `headProtocolSpec`, `layerProtocolSpec`, `tailProtocolSpec`: the three phases.
* `keccakGkrProtocolSpec`: the whole reduction.
* `layerRoundError`, `tailRoundError`, `keccakGkrRoundError`: the soundness error charged to each
  challenge. Along every execution they sum to `reductionError`.

## Main results

This file states no theorems. The instances say that every challenge is drawn uniformly.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction PFunctor FreeM

/-! ### Building blocks -/

/-- One sum-check round: the prover sends the round coefficients `M`, then the verifier draws a
field element. Read `OracleProtocolSpec.message X rest` as "the prover sends `X`, then `rest`".
`crates/binary-jolt-keccak-gkr/src/transcript.rs:249`, `Transcript::sumcheck_round` -/
abbrev roundProtocolSpec (M F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message M fun _ => OracleProtocolSpec.challenge F OracleProtocolSpec.done

/-- `n` sum-check rounds of the same form, one after the other.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
abbrev roundsProtocolSpec (M F : Type) (n : ℕ) : OracleProtocolSpec :=
  Choreo.repeatProtocolSpec (fun _ => roundProtocolSpec M F) n OracleProtocolSpec.done

/-- The prover sends a vector of `count` field elements. A vector of length zero makes no move,
as Rust reads no scalar then.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
def valuesProtocolSpec (F : Type) : ℕ → OracleProtocolSpec
  | 0 => OracleProtocolSpec.done
  | count + 1 => OracleProtocolSpec.message (Fin (count + 1) → F) fun _ => OracleProtocolSpec.done

/-- The verifier draws one challenge of type `C` and nothing else happens.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point` -/
abbrev drawProtocolSpec (C : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge C OracleProtocolSpec.done

/-! ### The phases -/

variable {F : Type} [Field F]

/-- The head: one draw of the segment point and the lane point. Rust draws them in two calls
with no message between them, so they form one challenge here.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
abbrev headProtocolSpec (shape : Shape) (F : Type) : OracleProtocolSpec :=
  drawProtocolSpec (HeadChallenges shape F)

/-- The first part of a layer: the product coefficients, then the product point `s` from
`productPoints`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122`, `layer_prologue` -/
abbrev openLayerProtocolSpec (params : Params F) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin params.rmfe.productBits → F) fun _ =>
    drawProtocolSpec params.productPoints

/-- The last part of a layer: the three terminal values, then `β`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
abbrev closeLayerProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin 3 → F) fun _ => drawProtocolSpec F

/-- **One layer**: the opening part, then `yVars` pack and segment rounds of two coefficients.
Eleven position rounds of three coefficients follow, then the closing part.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
abbrev layerProtocolSpec (params : Params F) (shape : Shape) : OracleProtocolSpec :=
  FreeM.append (openLayerProtocolSpec params) fun _ =>
    FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.yVars) fun _ =>
      FreeM.append (roundsProtocolSpec (Fin 3 → F) F localVars) fun _ =>
        closeLayerProtocolSpec F

/-- The middle word, sent only for more than one segment, after which the verifier checks it.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
abbrev middleWordProtocolSpec (shape : Shape) (F : Type) : OracleProtocolSpec :=
  FreeM.append (valuesProtocolSpec F shape.middleCount) fun _ => OracleProtocolSpec.done

/-- The last part of the tail: the 64 bit slices, then the slice point `ρ`.
`crates/binary-jolt-keccak-gkr/src/claims.rs:91`, `slice_claim` -/
abbrev closeTailProtocolSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin 64 → F) fun _ => drawProtocolSpec (Fin 6 → F)

/-- **The tail**: the middle slot rounds and the middle word, both empty for one segment. Four
low instance rounds follow, then `slotLog` input slot rounds and the closing part. Every round
has two coefficients.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
abbrev tailProtocolSpec (shape : Shape) (F : Type) : OracleProtocolSpec :=
  FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount) fun _ =>
    FreeM.append (middleWordProtocolSpec shape F) fun _ =>
      FreeM.append (roundsProtocolSpec (Fin 2 → F) F 4) fun _ =>
        FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) fun _ =>
          closeTailProtocolSpec F

/-- The layers: `depth` copies of `layerProtocolSpec`, then the tail. Read
`Choreo.repeatProtocolSpec p n q` as "`p 0`, ..., `p (n - 1)`, then `q`".
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
abbrev layersProtocolSpec (params : Params F) (shape : Shape) : OracleProtocolSpec :=
  Choreo.repeatProtocolSpec (fun _ => layerProtocolSpec params shape) shape.depth
    (tailProtocolSpec shape F)

/-- **The whole Keccak GKR reduction**: the head, the committed scalar, the layers and the tail.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
abbrev keccakGkrProtocolSpec (params : Params F) (shape : Shape) : OracleProtocolSpec :=
  FreeM.append (headProtocolSpec shape F) fun _ =>
    FreeM.append (valuesProtocolSpec F shape.middleCount) fun _ =>
      layersProtocolSpec params shape

/-! ### Uniform challenges -/

section Uniform

variable [SampleableType F]

/-- Neither branch of a vector message has a challenge. -/
instance valuesUniformChallenges (count : ℕ) :
    Choreo.HasUniformChallenges (valuesProtocolSpec F count) :=
  match count with
  | 0 => Choreo.HasUniformChallenges.done
  | count + 1 => Choreo.HasUniformChallenges.message (Fin (count + 1) → F)
      (fun _ => OracleProtocolSpec.done)

/-- Every challenge of a run of rounds is uniform on `F`. -/
noncomputable instance roundsUniformChallenges (M : Type) (n : ℕ) :
    Choreo.HasUniformChallenges (roundsProtocolSpec M F n) :=
  @Choreo.HasUniformChallenges.repeatProtocolSpec _ _ _ (fun _ => inferInstance) inferInstance

/-- Every challenge of a layer is uniform: `s` on `productPoints`, the others on `F`. The
premise is a uniform sampler of `productPoints`. -/
noncomputable instance layerUniformChallenges (params : Params F) (shape : Shape)
    [SampleableType params.productPoints] :
    Choreo.HasUniformChallenges (layerProtocolSpec params shape) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- Every challenge of the tail is uniform on `F` or a power of `F`. -/
noncomputable instance tailUniformChallenges (shape : Shape) :
    Choreo.HasUniformChallenges (tailProtocolSpec shape F) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _
      (@Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance) fun _ =>
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
        @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- Every challenge of the whole reduction is uniform. The premise is a uniform sampler of
`productPoints`. -/
noncomputable instance keccakGkrUniformChallenges (params : Params F) (shape : Shape)
    [SampleableType params.productPoints] :
    Choreo.HasUniformChallenges (keccakGkrProtocolSpec params shape) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
      @Choreo.HasUniformChallenges.repeatProtocolSpec _ _ _
        (fun _ => layerUniformChallenges params shape) (tailUniformChallenges shape)

end Uniform

/-! ### Errors -/

section Errors

variable [Fintype F]

/-- The chance `count / |F|` that `count` given values contain a uniform field element. -/
noncomputable def fieldShare (F : Type) [Fintype F] (count : ℕ) : ℝ≥0∞ :=
  (count : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)

/-- **The error of each challenge of a layer.** The product point `s` costs
`(productBits - 1) / |S|`, for a product polynomial of that degree. Each pack, segment and
position round costs `3 / |F|`, for round polynomials of degree three. `β` costs `2 / |F|`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
noncomputable def layerRoundError (params : Params F) (shape : Shape) :
    ChallengeNode oracleRoles (layerProtocolSpec params shape) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (openLayerProtocolSpec params)
    (fun _ => FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.yVars) fun _ =>
      FreeM.append (roundsProtocolSpec (Fin 3 → F) F localVars) fun _ =>
        closeLayerProtocolSpec F)
    (fun _ => ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞))
    fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (roundsProtocolSpec (Fin 2 → F) F shape.yVars)
    (fun _ => FreeM.append (roundsProtocolSpec (Fin 3 → F) F localVars) fun _ =>
      closeLayerProtocolSpec F)
    (fun _ => fieldShare F 3) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (roundsProtocolSpec (Fin 3 → F) F localVars)
    (fun _ => closeLayerProtocolSpec F) (fun _ => fieldShare F 3) fun _ _ => fieldShare F 2

/-- **The error of each challenge of the tail.** Every middle, low and input slot round costs
`2 / |F|`, for round polynomials of degree two. `ρ` costs `6 / |F|`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
noncomputable def tailRoundError (shape : Shape) :
    ChallengeNode oracleRoles (tailProtocolSpec shape F) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount)
    (fun _ => FreeM.append (middleWordProtocolSpec shape F) fun _ =>
      FreeM.append (roundsProtocolSpec (Fin 2 → F) F 4) fun _ =>
        FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) fun _ =>
          closeTailProtocolSpec F)
    (fun _ => fieldShare F 2) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (middleWordProtocolSpec shape F)
    (fun _ => FreeM.append (roundsProtocolSpec (Fin 2 → F) F 4) fun _ =>
      FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) fun _ =>
        closeTailProtocolSpec F)
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (roundsProtocolSpec (Fin 2 → F) F 4)
    (fun _ => FreeM.append (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) fun _ =>
      closeTailProtocolSpec F)
    (fun _ => fieldShare F 2) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (roundsProtocolSpec (Fin 2 → F) F shape.slotLog)
    (fun _ => closeTailProtocolSpec F) (fun _ => fieldShare F 2) fun _ _ => fieldShare F 6

/-- **The error of each challenge of the whole reduction.** The head costs
`(segLog + 10) / |F|`, the committed scalar draws nothing, then each layer and the tail add
theirs. Along every execution these errors sum to `reductionError`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
noncomputable def keccakGkrRoundError (params : Params F) (shape : Shape) :
    ChallengeNode oracleRoles (keccakGkrProtocolSpec params shape) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocolSpec shape F)
    (fun _ => FreeM.append (valuesProtocolSpec F shape.middleCount) fun _ =>
      layersProtocolSpec params shape)
    (fun _ => fieldShare F (shape.segLog + 10)) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (valuesProtocolSpec F shape.middleCount)
    (fun _ => layersProtocolSpec params shape) (fun _ => 0) fun _ =>
  Choreo.repeatNodes (M := fun _ => ℝ≥0∞) (roles := oracleRoles)
    (p := fun _ => layerProtocolSpec params shape) shape.depth (tailProtocolSpec shape F)
    (fun _ => layerRoundError params shape) (tailRoundError shape)

end Errors

end BinaryJoltQed.Piop.Keccak
