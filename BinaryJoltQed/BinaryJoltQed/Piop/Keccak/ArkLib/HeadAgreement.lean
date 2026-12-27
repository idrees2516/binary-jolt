import BinaryJoltQed.Piop.Keccak.ArkLib.ChainAgreement

/-!
# The head of the Keccak GKR oracle reduction

The oracle reduction `keccakGkr` starts with two steps before its layers. The verifier draws the
head challenges: the segment point and the lane point. The prover then sends the committed
scalar, a vector of `middleCount` field elements, which is empty for one segment. This module
decodes those two steps from a transcript and proves that the reduction's accepted output is
that of its layers. The layers start from the state that `verifyReduction` builds before its
first layer: no recorded challenges and the claim `firstClaim`.

## Main definitions

* `valuesOf`, `valuesTranscript`: decode and encode a vector that the prover sends.
* `gkrParts`, `gkrTranscript`: split and join a transcript of the whole reduction.

## Main statements

* `acceptedOutput_drawChallenge`, `acceptedOutput_sendValues`: the two head steps accept.
* `gkrParts_gkrTranscript`: splitting a joined transcript gives back its parts.
* `acceptedOutput_keccakGkr_of_layers`: the reduction accepts as its layers do from the first
  layer state.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

/-! ### Vectors that the prover sends -/

section Values

variable {F : Type}

/-- **The vector of a values transcript.** For a positive length it is the message; for length
zero it is the empty vector, as no move happens.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
def valuesOf : (count : ℕ) → OracleTranscript (valuesProtocolSpec F count) → Fin count → F
  | 0, _ => Fin.elim0
  | _ + 1, t => t.1

/-- **The values transcript of a vector.** It inverts `valuesOf` (`valuesOf_valuesTranscript`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
def valuesTranscript : (count : ℕ) → (Fin count → F) →
    OracleTranscript (valuesProtocolSpec F count)
  | 0, _ => ⟨⟩
  | _ + 1, values => ⟨values, ⟨⟩⟩

/-- The vector of `valuesTranscript count values` is `values`. -/
@[simp]
theorem valuesOf_valuesTranscript (count : ℕ) (values : Fin count → F) :
    valuesOf count (valuesTranscript count values) = values := by
  cases count with
  | zero => funext i; exact i.elim0
  | succ count => rfl

variable {S : Type} (B : OracleBundle)

/-- **Sending a vector accepts with that vector.** The step makes no check. -/
theorem acceptedOutput_sendValues (count : ℕ) (honest : B.Data → Fin count → F) (x : S) (d)
    (t : OracleTranscript (valuesProtocolSpec F count)) :
    acceptedOutput ((sendValues B F count honest x).eval d t) = some (valuesOf count t) := by
  cases count with
  | zero => rfl
  | succ count =>
    obtain ⟨values, ⟨⟩⟩ := t
    rfl

/-- **Drawing a challenge accepts with that challenge.** The step makes no check. -/
theorem acceptedOutput_drawChallenge (C : Type) (x : S) (d)
    (t : OracleTranscript (drawProtocolSpec C)) :
    acceptedOutput ((drawChallenge B C x).eval d t) = some t.1 := by
  obtain ⟨c, ⟨⟩⟩ := t
  rfl

end Values

/-! ### The transcript of the whole reduction -/

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-- **The three parts of a reduction transcript**: the head draw, the committed scalar and the
layers with the tail, in the order the proof sends them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def gkrParts (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    OracleTranscript (headProtocolSpec shape F) ×
      OracleTranscript (valuesProtocolSpec F shape.middleCount) ×
      OracleTranscript (layersProtocolSpec params shape) :=
  let t₁ := Generic.Transcript.split (headProtocolSpec shape F) _ tr
  let t₂ := Generic.Transcript.split (valuesProtocolSpec F shape.middleCount) _ t₁.2
  (t₁.1, t₂.1, t₂.2)

/-- **A reduction transcript from its three parts.** It inverts `gkrParts`
(`gkrParts_gkrTranscript`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def gkrTranscript (head : OracleTranscript (headProtocolSpec shape F))
    (committed : OracleTranscript (valuesProtocolSpec F shape.middleCount))
    (layers : OracleTranscript (layersProtocolSpec params shape)) :
    OracleTranscript (keccakGkrProtocolSpec params shape) :=
  Generic.Transcript.append (headProtocolSpec shape F) _ head
    (Generic.Transcript.append (valuesProtocolSpec F shape.middleCount)
      (fun _ => layersProtocolSpec params shape) committed layers)

omit [Field F] [DecidableEq F] in
/-- **Splitting a joined reduction transcript gives back its parts.** -/
theorem gkrParts_gkrTranscript (head : OracleTranscript (headProtocolSpec shape F))
    (committed : OracleTranscript (valuesProtocolSpec F shape.middleCount))
    (layers : OracleTranscript (layersProtocolSpec params shape)) :
    gkrParts params (gkrTranscript params head committed layers) = (head, committed, layers) := by
  simp only [gkrParts, gkrTranscript, Generic.Transcript.split_append]

/-- **The reduction accepts as its layers do.** Suppose the layers and the tail, run from the
first layer state, accept as `layers` says on the head challenges and the committed scalar. Then
the whole reduction accepts as `layers` on the decoded head challenges, the decoded committed
scalar and the rest of the transcript.

Read the first layer state as `verifyReduction` builds it: no challenges recorded yet and the
claim `firstClaim`. The premise quantifies over the oracle data because the head steps pass the
tables on unchanged, and the layers run on them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:317`, `start` -/
theorem acceptedOutput_keccakGkr_of_layers (output : OutputClaim shape F)
    (layers : HeadChallenges shape F → F → OracleTranscript (layersProtocolSpec params shape) →
      Option (Claims shape F))
    (hlayers : ∀ (head : HeadChallenges shape F) (committed : Fin shape.middleCount → F) d t,
      acceptedOutput ((repeatUp (T := fun _ => LayerState shape F)
          (B := fun _ => keccakTables shape F) (W := fun _ => Unit)
          (p := fun _ => layerProtocolSpec params shape) shape.depth
          (fun k => keccakLayer params output head k)
          (keccakTail params output head (committedScalar shape committed))
          (⟨0, firstClaim params output (committedScalar shape committed) head⟩ :
            LayerState shape F)).eval d t) =
        layers head (committedScalar shape committed) t)
    (d) (tr : OracleTranscript (keccakGkrProtocolSpec params shape)) :
    acceptedOutput ((keccakGkr params shape output).eval d tr) =
      layers (gkrParts params tr).1.1
        (committedScalar shape (valuesOf shape.middleCount (gkrParts params tr).2.1))
        (gkrParts params tr).2.2 := by
  unfold keccakGkr
  dsimp only [withInputOracles]
  exact (acceptedOutput_bind _ _ _ _
    (fun d t => acceptedOutput_drawChallenge _ _ _ d t)
    (fun head d t => acceptedOutput_bind _ _ _ _
      (fun d t => acceptedOutput_sendValues _ _ _ _ d t)
      (fun committed d t => hlayers head committed d t) d t) d tr)

end BinaryJoltQed.Piop.Keccak
