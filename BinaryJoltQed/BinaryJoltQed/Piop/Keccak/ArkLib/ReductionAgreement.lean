import BinaryJoltQed.Piop.Keccak.ArkLib.TailAgreement

/-!
# The Keccak GKR oracle reduction accepts as `verifyReduction`

This module joins the head, the loop of layers and the tail. A transcript of the oracle reduction
`keccakGkr` decodes into messages and challenges of `verifyReduction`, and those encode back into
a transcript. On every transcript the reduction accepts exactly as `verifyReduction` does on the
decoded run. `KeccakGkrVerifierMatches` states this agreement and holds for every shape.

## Main definitions

* `gkrMessages`, `gkrChallenges`: the decoded run of a reduction transcript.
* `encodeLayer`, `encodeReduction`: the transcript of a layer run and of a whole run.
* `KeccakGkrVerifierMatches`: the script accepts each transcript as `verifyReduction` accepts its
  decoded run, and the decoder inverts the encoder.

## Main statements

* `acceptedOutput_keccakGkr`: the reduction accepts as `verifyReduction` on the decoded run.
* `verifyReduction_decoded_of_eval`: an accepting transcript gives an accepting run with its own
  head, layer and tail challenges.
* `keccakGkrVerifierMatches`: the named agreement `KeccakGkrVerifierMatches`.
* `exists_reduction_of_eval`: an accepting transcript gives an accepting run of
  `verifyReduction` with the same openings.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-! ### Decoding and encoding a whole run -/

/-- **The messages of a reduction transcript**: the committed scalar, the messages of every
layer and the messages of the tail.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def gkrMessages (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    ReductionMessages shape F params.rmfe.productBits where
  committed := valuesOf shape.middleCount (gkrParts params tr).2.1
  layers := chainMessages params (gkrParts params tr).2.2
  tail := tailMessages (loopRounds (layerProtocolSpec params shape) shape.depth
    (tailProtocolSpec shape F) (gkrParts params tr).2.2).2

/-- **The challenges of a reduction transcript**: the head challenges, the challenges of every
layer and the challenges of the tail.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def gkrChallenges (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    ReductionChallenges shape F :=
  ((gkrParts params tr).1.1, chainChallenges params (gkrParts params tr).2.2,
    tailChallenges (loopRounds (layerProtocolSpec params shape) shape.depth
      (tailProtocolSpec shape F) (gkrParts params tr).2.2).2)

/-- **The transcript of one layer run.** The product point must lie in `params.productPoints`,
the only points that the script draws.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def encodeLayer (messages : LayerMessages shape F params.rmfe.productBits)
    (challenges : LayerChallenges shape F) (drawn : challenges.1 ∈ params.productPoints) :
    OracleTranscript (layerProtocolSpec params shape) :=
  layerTranscript params ⟨messages.product, ⟨challenges.1, drawn⟩, ⟨⟩⟩
    (roundsTranscript messages.packRounds challenges.2.1)
    (roundsTranscript messages.positionRounds challenges.2.2.1)
    ⟨messages.terminals, challenges.2.2.2, ⟨⟩⟩

omit [Field F] [DecidableEq F] in
/-- The messages of `encodeLayer messages challenges drawn` are `messages`. -/
@[simp]
theorem layerMessages_encodeLayer (messages : LayerMessages shape F params.rmfe.productBits)
    (challenges : LayerChallenges shape F) (drawn : challenges.1 ∈ params.productPoints) :
    layerMessages params (encodeLayer params messages challenges drawn) = messages := by
  cases messages
  simp only [layerMessages, encodeLayer, layerParts_layerTranscript,
    roundMessages_roundsTranscript]

omit [Field F] [DecidableEq F] in
/-- The challenges of `encodeLayer messages challenges drawn` are `challenges`. -/
@[simp]
theorem layerChallenges_encodeLayer (messages : LayerMessages shape F params.rmfe.productBits)
    (challenges : LayerChallenges shape F) (drawn : challenges.1 ∈ params.productPoints) :
    layerChallenges params (encodeLayer params messages challenges drawn) = challenges := by
  obtain ⟨s, pack, localPoint, beta⟩ := challenges
  simp only [layerChallenges, encodeLayer, layerParts_layerTranscript,
    roundChallenges_roundsTranscript]

/-- **The transcript of a whole run.** Every product point must lie in `params.productPoints`.
It inverts `gkrMessages` and `gkrChallenges`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def encodeReduction (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) (drawn : ProductPointsDrawn params challenges) :
    OracleTranscript (keccakGkrProtocolSpec params shape) :=
  gkrTranscript params ⟨challenges.1, ⟨⟩⟩ (valuesTranscript shape.middleCount messages.committed)
    (loopTranscript (layerProtocolSpec params shape) shape.depth (tailProtocolSpec shape F)
      (fun k => encodeLayer params (messages.layers k) (challenges.2.1 k) (drawn k))
      (encodeTail messages.tail challenges.2.2))

omit [Field F] [DecidableEq F] in
/-- The messages of `encodeReduction messages challenges drawn` are `messages`. -/
@[simp]
theorem gkrMessages_encodeReduction (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) (drawn : ProductPointsDrawn params challenges) :
    gkrMessages params (encodeReduction params messages challenges drawn) = messages := by
  cases messages
  simp only [gkrMessages, encodeReduction, gkrParts_gkrTranscript, valuesOf_valuesTranscript,
    loopRounds_loopTranscript, tailMessages_encodeTail]
  congr 1
  funext k
  simp only [chainMessages, loopRounds_loopTranscript, layerMessages_encodeLayer]

omit [Field F] [DecidableEq F] in
/-- The challenges of `encodeReduction messages challenges drawn` are `challenges`. -/
@[simp]
theorem gkrChallenges_encodeReduction
    (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) (drawn : ProductPointsDrawn params challenges) :
    gkrChallenges params (encodeReduction params messages challenges drawn) = challenges := by
  obtain ⟨head, layers, tail⟩ := challenges
  simp only [gkrChallenges, encodeReduction, gkrParts_gkrTranscript, loopRounds_loopTranscript,
    tailChallenges_encodeTail]
  refine congrArg (fun layers' => (head, layers', tail)) (funext fun k => ?_)
  simp only [chainChallenges, loopRounds_loopTranscript, layerChallenges_encodeLayer]

/-! ### Agreement -/

/-- **The reduction accepts as `verifyReduction` on the decoded run.** On every transcript the
oracle reduction `keccakGkr` accepts exactly when `verifyReduction` accepts the decoded messages
and challenges. Both output the same openings.

Read the proof as the three parts in a row. The head gives the first layer state
(`acceptedOutput_keccakGkr_of_layers`). The layers run as `verifyChain`
(`acceptedOutput_keccakLayers`). The tail runs as `verifyTail` (`acceptedOutput_keccakTail`),
whose premise holds because the committed scalar is zero for one segment.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
theorem acceptedOutput_keccakGkr (output : OutputClaim shape F) (d)
    (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    acceptedOutput ((keccakGkr params shape output).eval d tr) =
      verifyReduction params output (gkrMessages params tr) (gkrChallenges params tr) := by
  rw [acceptedOutput_keccakGkr_of_layers params output
    (fun head committed t =>
      verifyChain params (firstClaim params output committed head) (chainMessages params t)
          (chainChallenges params t) >>= fun claim =>
        verifyTail params output head committed claim
          (tailMessages (loopRounds (layerProtocolSpec params shape) shape.depth
            (tailProtocolSpec shape F) t).2)
          (tailChallenges (loopRounds (layerProtocolSpec params shape) shape.depth
            (tailProtocolSpec shape F) t).2))
    (fun head committed d t => acceptedOutput_keccakLayers params
      (fun k state tables => layerProver params output head tables state.layers k)
      (keccakTail params output head (committedScalar shape committed))
      (fun claim t => verifyTail params output head (committedScalar shape committed) claim
        (tailMessages t) (tailChallenges t))
      (fun x d t => acceptedOutput_keccakTail params output head _
        (fun h => committedScalar_eq_zero h committed) x d t)
      _ d t) d tr]
  simp only [verifyReduction, gkrMessages, gkrChallenges]
  cases verifyChain params
      (firstClaim params output (committedScalar shape (valuesOf shape.middleCount
        (gkrParts params tr).2.1)) (gkrParts params tr).1.1)
      (chainMessages params (gkrParts params tr).2.2)
      (chainChallenges params (gkrParts params tr).2.2) <;> rfl

/-- **A transcript accepts alike with its decoded run.** The script and `verifyReduction` accept
`tr` and its decoded messages and challenges with the same openings. -/
theorem acceptsAlike_decoded (output : OutputClaim shape F) (tables : KeccakTables)
    (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    AcceptsAlike params output tables tr (gkrMessages params tr) (gkrChallenges params tr) :=
  fun claims => by rw [← acceptedOutput_eq_some_iff, acceptedOutput_keccakGkr]

/-- **An accepting transcript gives an accepting run with the transcript's own challenges.**
Suppose the script accepts transcript `tr` with openings `claims`. Then `verifyReduction` returns
`claims` on the decoded messages and challenges. The head challenges are those of `tr`, so the
native tail (`NativeTail.ofReduction`) reads the run that the script drew.

This is the per-transcript agreement `KeccakGkrVerifierMatches` applied to one accepting
transcript. -/
theorem verifyReduction_decoded_of_eval (output : OutputClaim shape F) (tables : KeccakTables)
    (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) (claims : Claims shape F)
    (checks : ∀ chk ∈ ((keccakGkr params shape output).eval tables tr).1, chk.holds = true)
    (out : ((keccakGkr params shape output).eval tables tr).2.1 = claims) :
    ProductPointsDrawn params (gkrChallenges params tr) ∧
      (gkrChallenges params tr).1 = (gkrParts params tr).1.1 ∧
      verifyReduction params output (gkrMessages params tr) (gkrChallenges params tr) =
        some claims :=
  ⟨fun _ => layerChallenges_mem params _, rfl,
    (acceptsAlike_decoded params output tables tr claims).1 ⟨checks, out⟩⟩

/-- **The ArkLib verifier of the Keccak GKR is `verifyReduction`, transcript by transcript.**
Two facts hold for every output claim and tables. First, every transcript `tr` of `keccakGkr`
accepts alike with its own decoded run (`gkrMessages`, `gkrChallenges`). The product points of
that run lie in `params.productPoints`. Second, every run with such product points is the
decoding of its encoded transcript (`encodeReduction`).

The first fact ties acceptance to the messages and challenges that `tr` carries, in order. The
second says that every run with drawn product points arises this way. The product point premise
is there because the script draws `s` from `params.productPoints` only.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def KeccakGkrVerifierMatches (shape : Shape) : Prop :=
  (∀ (output : OutputClaim shape F) (tables : KeccakTables)
      (tr : OracleTranscript (keccakGkrProtocolSpec params shape)),
      ProductPointsDrawn params (gkrChallenges params tr) ∧
        AcceptsAlike params output tables tr (gkrMessages params tr) (gkrChallenges params tr)) ∧
    ∀ (messages : ReductionMessages shape F params.rmfe.productBits)
      (challenges : ReductionChallenges shape F) (drawn : ProductPointsDrawn params challenges),
      gkrMessages params (encodeReduction params messages challenges drawn) = messages ∧
        gkrChallenges params (encodeReduction params messages challenges drawn) = challenges

/-- **The ArkLib verifier of the Keccak GKR is `verifyReduction`.** Every transcript accepts
alike with its decoded run, whose product points the script drew from `params.productPoints`.
Every run with such product points is the decoding of its encoded transcript.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
theorem keccakGkrVerifierMatches : KeccakGkrVerifierMatches params shape :=
  ⟨fun output tables tr =>
      ⟨fun _ => layerChallenges_mem params _, acceptsAlike_decoded params output tables tr⟩,
    fun messages challenges drawn =>
      ⟨gkrMessages_encodeReduction params messages challenges drawn,
        gkrChallenges_encodeReduction params messages challenges drawn⟩⟩

/-- **An accepting transcript of the script gives an accepting run of `verifyReduction`.**
Suppose the script accepts transcript `tr` with openings `claims`. Then some messages and
challenges, with drawn product points, make `verifyReduction` return the same `claims`. So
`NativeTail.ofReduction` applies to that run. The run is the decoding of `tr`
(`verifyReduction_decoded_of_eval`); the proof reads it from `keccakGkrVerifierMatches`. -/
theorem exists_reduction_of_eval (output : OutputClaim shape F) (tables : KeccakTables)
    (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) (claims : Claims shape F)
    (checks : ∀ chk ∈ ((keccakGkr params shape output).eval tables tr).1, chk.holds = true)
    (out : ((keccakGkr params shape output).eval tables tr).2.1 = claims) :
    ∃ (messages : ReductionMessages shape F params.rmfe.productBits)
      (challenges : ReductionChallenges shape F),
      ProductPointsDrawn params challenges ∧
        verifyReduction params output messages challenges = some claims :=
  have agree := (keccakGkrVerifierMatches params (shape := shape)).1 output tables tr
  ⟨gkrMessages params tr, gkrChallenges params tr, agree.1, (agree.2 claims).1 ⟨checks, out⟩⟩

end BinaryJoltQed.Piop.Keccak
