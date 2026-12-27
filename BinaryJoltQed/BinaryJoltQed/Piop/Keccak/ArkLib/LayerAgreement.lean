import BinaryJoltQed.Piop.Keccak.ArkLib.AcceptedOutput

/-!
# One Keccak GKR layer of the oracle reduction against `verifyLayer`

A transcript of one layer (`layerProtocolSpec`) has four parts: the opening, the pack and segment
rounds, the position rounds and the close. This module decodes the parts into the layer's
messages and challenges and encodes them back. It proves that the layer of the oracle reduction
accepts exactly as `verifyLayer` does on the decoded run, with the same next claim.

## Main definitions

* `layerParts`, `layerTranscript`: split and join a layer transcript.
* `layerMessages`, `layerChallenges`: the decoded messages and challenges of a layer.

## Main statements

* `layerParts_layerTranscript`: splitting a joined layer transcript gives back its parts.
* `acceptedOutput_openLayer`, `acceptedOutput_closeLayer`: the opening and the close.
* `acceptedOutput_keccakLayerWith`: a layer accepts as `verifyLayer` on the decoded run.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-! ### Decoding a layer transcript -/

/-- **The four parts of a layer transcript**: the opening, the pack and segment rounds, the
position rounds and the close, in the order the proof sends them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def layerParts (tr : OracleTranscript (layerProtocolSpec params shape)) :
    OracleTranscript (openLayerProtocolSpec params) ×
      OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.yVars) ×
      OracleTranscript (roundsProtocolSpec (Fin 3 → F) F localVars) ×
      OracleTranscript (closeLayerProtocolSpec F) :=
  let t₁ := Generic.Transcript.split (openLayerProtocolSpec params) _ tr
  let t₂ := Generic.Transcript.split (roundsProtocolSpec (Fin 2 → F) F shape.yVars) _ t₁.2
  let t₃ := Generic.Transcript.split (roundsProtocolSpec (Fin 3 → F) F localVars) _ t₂.2
  (t₁.1, t₂.1, t₃.1, t₃.2)

/-- **A layer transcript from its four parts.** It inverts `layerParts`
(`layerParts_layerTranscript`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def layerTranscript (opening : OracleTranscript (openLayerProtocolSpec params))
    (packs : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.yVars))
    (positions : OracleTranscript (roundsProtocolSpec (Fin 3 → F) F localVars))
    (close : OracleTranscript (closeLayerProtocolSpec F)) :
    OracleTranscript (layerProtocolSpec params shape) :=
  Generic.Transcript.append (openLayerProtocolSpec params) _ opening
    (Generic.Transcript.append (roundsProtocolSpec (Fin 2 → F) F shape.yVars) _ packs
      (Generic.Transcript.append (roundsProtocolSpec (Fin 3 → F) F localVars)
        (fun _ => closeLayerProtocolSpec F) positions close))

omit [Field F] [DecidableEq F] in
/-- **Splitting a joined layer transcript gives back its parts.** -/
theorem layerParts_layerTranscript (opening : OracleTranscript (openLayerProtocolSpec params))
    (packs : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.yVars))
    (positions : OracleTranscript (roundsProtocolSpec (Fin 3 → F) F localVars))
    (close : OracleTranscript (closeLayerProtocolSpec F)) :
    layerParts params (layerTranscript params opening packs positions close) =
      (opening, packs, positions, close) := by
  simp only [layerParts, layerTranscript, Generic.Transcript.split_append]

omit [Field F] [DecidableEq F] in
/-- **Joining the parts of a layer transcript gives it back.** -/
theorem layerTranscript_layerParts (tr : OracleTranscript (layerProtocolSpec params shape)) :
    layerTranscript params (layerParts params tr).1 (layerParts params tr).2.1
      (layerParts params tr).2.2.1 (layerParts params tr).2.2.2 = tr := by
  simp only [layerParts, layerTranscript, Generic.Transcript.append_split]

/-- **The messages of a layer transcript**: the product coefficients, the round coefficients and
the three terminal values.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def layerMessages (tr : OracleTranscript (layerProtocolSpec params shape)) :
    LayerMessages shape F params.rmfe.productBits where
  product := (layerParts params tr).1.1
  packRounds := roundMessages (layerParts params tr).2.1
  positionRounds := roundMessages (layerParts params tr).2.2.1
  terminals := (layerParts params tr).2.2.2.1

/-- **The challenges of a layer transcript**: the product point `s`, the pack and segment point,
the local point and `β`. The product point is drawn from `params.productPoints`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def layerChallenges (tr : OracleTranscript (layerProtocolSpec params shape)) :
    LayerChallenges shape F :=
  ((layerParts params tr).1.2.1.val, roundChallenges (layerParts params tr).2.1,
    roundChallenges (layerParts params tr).2.2.1, (layerParts params tr).2.2.2.2.1)

omit [Field F] [DecidableEq F] in
/-- The product point of a layer transcript lies in `params.productPoints`. -/
theorem layerChallenges_mem (tr : OracleTranscript (layerProtocolSpec params shape)) :
    (layerChallenges params tr).1 ∈ params.productPoints :=
  (layerParts params tr).1.2.1.2

/-! ### The opening and the close -/

/-- **The opening accepts iff the product check holds.** It outputs the product coefficients and
the product point of the transcript.
`crates/binary-jolt-keccak-gkr/src/verify.rs:122`, `layer_prologue` -/
theorem acceptedOutput_openLayer {S : Type} (k : Fin shape.depth) (claim : Claim shape F)
    (honest : (keccakTables shape F).Data → Fin params.rmfe.productBits → F) (x : S) (d)
    (t : OracleTranscript (openLayerProtocolSpec params)) :
    acceptedOutput ((openLayer params k claim honest x).eval d t) =
      if checkProduct params.rmfe k claim t.1 then some (t.1, t.2.1) else none := by
  obtain ⟨product, s, ⟨⟩⟩ := t
  exact (acceptedOutput_cons _ _ _ _ _).trans (if_congr decide_eq_true_iff rfl rfl)

/-- **The close accepts iff the terminal check holds.** It outputs the layer state with the
challenges of layer `k` recorded and the next claim.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem acceptedOutput_closeLayer {S : Type} (state : LayerState shape F) (k : Fin shape.depth)
    (s : F) (pack : Fin shape.yVars → F) (localPoint : Fin localVars → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 3 → F) (x : S) (d)
    (t : OracleTranscript (closeLayerProtocolSpec F)) :
    acceptedOutput ((closeLayer params state k s pack localPoint value honest x).eval d t) =
      if layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i) t.1 localPoint =
          value then
        some ⟨Function.update state.layers k (s, pack, localPoint, t.2.1),
          nextClaim (instanceWeights params.rmfe s) pack localPoint t.2.1 t.1⟩
      else none := by
  obtain ⟨terminals, beta, ⟨⟩⟩ := t
  refine (acceptedOutput_cons _ _ _ _ _).trans ?_
  by_cases e : layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i) terminals
      localPoint = value
  · simp [e, acceptedOutput_nil]
  · simp [e]

/-! ### One layer -/

/-- **A layer accepts as `verifyLayer` on the decoded run.** On every transcript, layer `k` of
the oracle reduction accepts exactly when `verifyLayer` accepts the decoded messages and
challenges from the claim of `state`. Its output records the decoded challenges at `k` and
carries the next claim of `verifyLayer`.

Read `Option.map` as: `none` stays `none`, and a next claim becomes the next layer state. The
honest prover `honest` changes only the prover's messages, so it does not enter.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem acceptedOutput_keccakLayerWith (k : Fin shape.depth)
    (honest : LayerState shape F → KeccakTables → LayerProver shape F params.rmfe.productBits)
    (state : LayerState shape F) (d) (tr : OracleTranscript (layerProtocolSpec params shape)) :
    acceptedOutput ((keccakLayerWith params k honest state).eval d tr) =
      (verifyLayer params k state.claim (layerMessages params tr)
          (layerChallenges params tr)).map fun claim =>
        ⟨Function.update state.layers k (layerChallenges params tr), claim⟩ := by
  rw [← layerTranscript_layerParts params tr]
  generalize layerParts params tr = parts
  obtain ⟨⟨product, s, ⟨⟩⟩, packs, positions, ⟨terminals, beta, ⟨⟩⟩⟩ := parts
  unfold keccakLayerWith
  dsimp only [withInputOracles]
  refine (acceptedOutput_bind _ _ _ _
    (fun d t => acceptedOutput_openLayer params k state.claim _ state d t)
    (fun opened d t => acceptedOutput_bind _ _ _ _
      (fun d t => acceptedOutput_sumcheckRounds _ _ _ _ d t)
      (fun pack d t => acceptedOutput_bind _ _ _ _
        (fun d t => acceptedOutput_sumcheckRounds _ _ _ _ d t)
        (fun positions d t =>
          acceptedOutput_closeLayer params state k _ _ _ _ _ positions d t) d t) d t)
    d _).trans ?_
  simp only [layerMessages, layerChallenges, layerParts_layerTranscript]
  simp only [layerTranscript, Generic.Transcript.split_append, verifyLayer]
  by_cases hp : checkProduct params.rmfe k state.claim product
  · simp only [Option.bind_eq_bind, Option.bind_some]
    split_ifs <;> simp_all
  · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, Option.map_none]

end BinaryJoltQed.Piop.Keccak
