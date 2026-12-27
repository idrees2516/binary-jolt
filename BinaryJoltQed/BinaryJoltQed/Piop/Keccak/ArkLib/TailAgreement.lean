import BinaryJoltQed.Piop.Keccak.ArkLib.HeadAgreement
import BinaryJoltQed.Piop.Keccak.ArkLib.VerifierAgreement

/-!
# The tail of the Keccak GKR oracle reduction against `verifyTail`

A tail transcript (`tailProtocolSpec`) has five parts: the middle slot rounds, the middle word,
the low instance rounds, the input slot rounds and the close. This module decodes the parts into
the tail's messages and challenges and encodes them back. It proves that the tail of the oracle
reduction accepts exactly as `verifyTail` does on the decoded run.

## One premise on the committed scalar

For one segment there are no middle rounds and no middle word. The script still makes its middle
check, which then compares zero with the committed scalar. `verifyTail` makes no middle check for
one segment. So the two agree only when the committed scalar is zero for one segment. The whole
reduction passes `committedScalar`, which is zero then (`committedScalar_eq_zero`).

## Main definitions

* `tailParts`, `tailTranscript`: split and join a tail transcript.
* `tailMessages`, `tailChallenges`: the decoded messages and challenges of a tail.

## Main statements

* `acceptedOutput_keccakTail`: the tail accepts as `verifyTail` on the decoded run.
* `tailAcceptsAlike_decoded`, `tailAcceptsAlike_encoded`: the two directions of agreement.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-! ### Decoding a tail transcript -/

section Decode

omit [DecidableEq F]

/-- **The five parts of a tail transcript**: the middle slot rounds, the middle word, the low
instance rounds, the input slot rounds and the close, in the order the proof sends them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def tailParts (tr : OracleTranscript (tailProtocolSpec shape F)) :
    OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount) ×
      OracleTranscript (middleWordProtocolSpec shape F) ×
      OracleTranscript (roundsProtocolSpec (Fin 2 → F) F 4) ×
      OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) ×
      OracleTranscript (closeTailProtocolSpec F) :=
  let t₁ := Generic.Transcript.split
    (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount) _ tr
  let t₂ := Generic.Transcript.split (middleWordProtocolSpec shape F) _ t₁.2
  let t₃ := Generic.Transcript.split (roundsProtocolSpec (Fin 2 → F) F 4) _ t₂.2
  let t₄ := Generic.Transcript.split (roundsProtocolSpec (Fin 2 → F) F shape.slotLog) _ t₃.2
  (t₁.1, t₂.1, t₃.1, t₄.1, t₄.2)

/-- **A tail transcript from its five parts.** It inverts `tailParts`
(`tailParts_tailTranscript`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def tailTranscript
    (middle : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount))
    (word : OracleTranscript (middleWordProtocolSpec shape F))
    (low : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F 4))
    (slot : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.slotLog))
    (close : OracleTranscript (closeTailProtocolSpec F)) :
    OracleTranscript (tailProtocolSpec shape F) :=
  Generic.Transcript.append (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount) _ middle
    (Generic.Transcript.append (middleWordProtocolSpec shape F) _ word
      (Generic.Transcript.append (roundsProtocolSpec (Fin 2 → F) F 4) _ low
        (Generic.Transcript.append (roundsProtocolSpec (Fin 2 → F) F shape.slotLog)
          (fun _ => closeTailProtocolSpec F) slot close)))

omit [Field F] in
/-- **Splitting a joined tail transcript gives back its parts.** -/
theorem tailParts_tailTranscript
    (middle : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.middleRoundCount))
    (word : OracleTranscript (middleWordProtocolSpec shape F))
    (low : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F 4))
    (slot : OracleTranscript (roundsProtocolSpec (Fin 2 → F) F shape.slotLog))
    (close : OracleTranscript (closeTailProtocolSpec F)) :
    tailParts (tailTranscript middle word low slot close) = (middle, word, low, slot, close) := by
  simp only [tailParts, tailTranscript, Generic.Transcript.split_append]

omit [Field F] in
/-- **Joining the parts of a tail transcript gives it back.** -/
theorem tailTranscript_tailParts (tr : OracleTranscript (tailProtocolSpec shape F)) :
    tailTranscript (tailParts tr).1 (tailParts tr).2.1 (tailParts tr).2.2.1 (tailParts tr).2.2.2.1
      (tailParts tr).2.2.2.2 = tr := by
  simp only [tailParts, tailTranscript, Generic.Transcript.append_split]

/-- **The middle word of its transcript**, empty for one segment.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
def middleWordOf (t : OracleTranscript (middleWordProtocolSpec shape F)) :
    Fin shape.middleCount → F :=
  valuesOf shape.middleCount
    (Generic.Transcript.split (valuesProtocolSpec F shape.middleCount)
      (fun _ => OracleProtocolSpec.done) t).1

/-- **The transcript of a middle word.** It inverts `middleWordOf`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:465-473`, `verify_tail_inner` -/
def middleWordTranscript (words : Fin shape.middleCount → F) :
    OracleTranscript (middleWordProtocolSpec shape F) :=
  Generic.Transcript.append (valuesProtocolSpec F shape.middleCount)
    (fun _ => OracleProtocolSpec.done) (valuesTranscript shape.middleCount words) ⟨⟩

omit [Field F] in
/-- The middle word of `middleWordTranscript words` is `words`. -/
@[simp]
theorem middleWordOf_middleWordTranscript (words : Fin shape.middleCount → F) :
    middleWordOf (middleWordTranscript words) = words := by
  simp only [middleWordOf, middleWordTranscript, Generic.Transcript.split_append,
    valuesOf_valuesTranscript]

/-- **The messages of a tail transcript**: the middle round coefficients, the middle word, the
low and input slot round coefficients and the 64 bit slices.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def tailMessages (tr : OracleTranscript (tailProtocolSpec shape F)) : TailMessages shape F where
  middleRounds := roundMessages (tailParts tr).1
  middleWord := middleWordOf (tailParts tr).2.1
  lowRounds := roundMessages (tailParts tr).2.2.1
  slotRounds := roundMessages (tailParts tr).2.2.2.1
  slices := (tailParts tr).2.2.2.2.1

/-- **The challenges of a tail transcript**: the middle slot point, the low instance point, the
input slot point and `ρ`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def tailChallenges (tr : OracleTranscript (tailProtocolSpec shape F)) : TailChallenges shape F :=
  (roundChallenges (tailParts tr).1, roundChallenges (tailParts tr).2.2.1,
    roundChallenges (tailParts tr).2.2.2.1, (tailParts tr).2.2.2.2.2.1)

/-- **The tail transcript of given messages and challenges.** It inverts `tailMessages` and
`tailChallenges` (`tailMessages_encodeTail`, `tailChallenges_encodeTail`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def encodeTail (messages : TailMessages shape F) (challenges : TailChallenges shape F) :
    OracleTranscript (tailProtocolSpec shape F) :=
  tailTranscript (roundsTranscript messages.middleRounds challenges.1)
    (middleWordTranscript messages.middleWord)
    (roundsTranscript messages.lowRounds challenges.2.1)
    (roundsTranscript messages.slotRounds challenges.2.2.1)
    ⟨messages.slices, challenges.2.2.2, ⟨⟩⟩

omit [Field F] in
/-- The messages of `encodeTail messages challenges` are `messages`. -/
@[simp]
theorem tailMessages_encodeTail (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) :
    tailMessages (encodeTail messages challenges) = messages := by
  cases messages
  simp only [tailMessages, encodeTail, tailParts_tailTranscript, roundMessages_roundsTranscript,
    middleWordOf_middleWordTranscript]

omit [Field F] in
/-- The challenges of `encodeTail messages challenges` are `challenges`. -/
@[simp]
theorem tailChallenges_encodeTail (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) :
    tailChallenges (encodeTail messages challenges) = challenges := by
  obtain ⟨middle, low, slot, rho⟩ := challenges
  simp only [tailChallenges, encodeTail, tailParts_tailTranscript,
    roundChallenges_roundsTranscript]

end Decode

/-! ### The steps of the tail -/

omit [Field F] [DecidableEq F] in
/-- **No rounds leave the value unchanged.** A fold over zero rounds returns its start. -/
theorem foldRounds_of_eq_zero {n : ℕ} (hn : n = 0) (step : Fin n → F → F) (value : F) :
    foldRounds step value = value := by
  subst hn
  simp [foldRounds]

omit [DecidableEq F] in
/-- **The committed scalar is zero for one segment.** No scalar is sent then. -/
theorem committedScalar_eq_zero (h : ¬ 1 < shape.segments) (words : Fin shape.middleCount → F) :
    committedScalar shape words = 0 := by
  simp [committedScalar, h]

/-- **The middle word accepts iff the middle check holds.** It outputs the decoded word. -/
theorem acceptedOutput_sendMiddleWord {S : Type} (head : HeadChallenges shape F)
    (middleSlot : Fin shape.middleRoundCount → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin shape.middleCount → F) (x : S) (d)
    (t : OracleTranscript (middleWordProtocolSpec shape F)) :
    acceptedOutput ((sendMiddleWord head middleSlot value honest x).eval d t) =
      if middleExpected head middleSlot (middleWordOf t) = value then some (middleWordOf t)
      else none := by
  unfold sendMiddleWord
  exact acceptedOutput_bind _ _ (fun t => some (valuesOf shape.middleCount t))
    (fun words _ => if middleExpected head middleSlot words = value then some words else none)
    (fun d t => acceptedOutput_sendValues _ _ _ _ d t)
    (fun words d t => (acceptedOutput_cons _ _ _ _ _).trans (if_congr decide_eq_true_iff rfl rfl))
    d t

/-- **The close of the tail accepts iff the input check holds.** It outputs the openings, with
the slice value at `ρ` from the transcript.
`crates/binary-jolt-keccak-gkr/src/verify.rs:486`, `verify_tail_inner` -/
theorem acceptedOutput_closeTail {S : Type} (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6))) (low : Fin 4 → F)
    (slot : Fin shape.slotLog → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 64 → F) (x : S) (d)
    (t : OracleTranscript (closeTailProtocolSpec F)) :
    acceptedOutput ((closeTail params output head claim middle low slot value honest x).eval d t) =
      if muAt claim.mu low * slotSegment (segmentPoint claim.point) slot 0 shape.segments *
          atSlices claim.weights (slotLane slot) t.1 = value then
        some
          { middle := middle
            inputs :=
              { point :=
                  Fin.append (Fin.append (joinInstance low (packPoint claim.point)) slot) t.2.1
                value := ∑ z : Fin 64, eqAt t.2.1 z.val * t.1 z }
            output :=
              wordClaim params.wordBasis (Fin.append output.point head.2)
                (∑ lane : Fin 25, eqAt head.2 lane.val * output.lanes lane) }
      else none := by
  obtain ⟨slices, rho, ⟨⟩⟩ := t
  exact (acceptedOutput_cons _ _ _ _ _).trans (if_congr decide_eq_true_iff rfl rfl)

/-- **The middle check of the script is `verifyMiddle`.** For more than one segment both check
the middle word against the middle rounds and open it. For one segment the script compares zero
with the committed scalar, so the premise `hc` makes that check pass, as `verifyMiddle` does. -/
theorem middleCheck_eq_verifyMiddle (output : OutputClaim shape F)
    (head : HeadChallenges shape F) (committed : F) (hc : ¬ 1 < shape.segments → committed = 0)
    (messages : TailMessages shape F) (middleSlot : Fin shape.middleRoundCount → F) :
    (if middleExpected head middleSlot messages.middleWord =
        foldRounds (fun k value => quadRound (messages.middleRounds k) (middleSlot k) value)
          committed then
      some (middleOpening params output middleSlot messages.middleWord) else none) =
      verifyMiddle params output head committed messages middleSlot := by
  unfold verifyMiddle middleExpected middleOpening
  by_cases h : 1 < shape.segments
  · have point : middleSlotPoint middleSlot =
        fun i => middleSlot ⟨i.val, by simp [Shape.middleRoundCount, h]⟩ :=
      funext fun _ => by simp [middleSlotPoint, h]
    simp only [h, ↓reduceIte, ↓reduceDIte, committedScalar, point]
  · have zero : shape.middleRoundCount = 0 := by simp [Shape.middleRoundCount, h]
    rw [foldRounds_of_eq_zero zero _ committed, hc h]
    simp [h]

/-! ### The whole tail -/

/-- **The tail accepts as `verifyTail` on the decoded run.** On every transcript the tail of the
oracle reduction accepts exactly when `verifyTail` accepts the decoded messages and challenges.
Both start from the claim of `state` and output the same openings.

The premise `hc` is there because for one segment the script checks the committed scalar against
zero, and `verifyTail` does not. The honest prover changes only the prover's messages.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
theorem acceptedOutput_keccakTail (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (hc : ¬ 1 < shape.segments → committed = 0) (state : LayerState shape F) (d)
    (tr : OracleTranscript (tailProtocolSpec shape F)) :
    acceptedOutput ((keccakTail params output head committed state).eval d tr) =
      verifyTail params output head committed state.claim (tailMessages tr)
        (tailChallenges tr) := by
  rw [← tailTranscript_tailParts tr]
  generalize tailParts tr = parts
  obtain ⟨middle, word, low, slot, ⟨slices, rho, ⟨⟩⟩⟩ := parts
  unfold keccakTail
  refine (acceptedOutput_bind _ _ _ _
    (fun d t => acceptedOutput_sumcheckRounds _ _ _ _ d t)
    (fun mid d t => acceptedOutput_bind _ _ _ _
      (fun d t => acceptedOutput_sendMiddleWord head _ _ _ _ d t)
      (fun words d t => acceptedOutput_bind _ _ _ _
        (fun d t => acceptedOutput_sumcheckRounds _ _ _ _ d t)
        (fun lowOut d t => acceptedOutput_bind _ _ _ _
          (fun d t => acceptedOutput_sumcheckRounds _ _ _ _ d t)
          (fun slotOut d t => acceptedOutput_closeTail params output head state.claim _ _ _ _ _ _
            d t) d t) d t) d t) d _).trans ?_
  simp only [tailMessages, tailChallenges, tailParts_tailTranscript, verifyTail]
  simp only [tailTranscript, Generic.Transcript.split_append]
  rw [← middleCheck_eq_verifyMiddle params output head committed hc]
  by_cases hm : middleExpected head (roundChallenges middle) (middleWordOf word) =
      foldRounds (fun k value => quadRound (roundMessages middle k) (roundChallenges middle k)
        value) committed
  · simp only [hm, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  · simp only [Option.bind_eq_bind, Option.bind, hm, ↓reduceIte]

/-! ### Accepting alike -/

/-- **A tail transcript accepts alike with its decoded run.** Under the premise `hc` on the
committed scalar, the tail script and `verifyTail` accept `tr` and its decoded messages and
challenges with the same openings. -/
theorem tailAcceptsAlike_decoded (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (hc : ¬ 1 < shape.segments → committed = 0) (state : LayerState shape F)
    (tables : KeccakTables) (tr : OracleTranscript (tailProtocolSpec shape F)) :
    TailAcceptsAlike params output head committed state tables tr (tailMessages tr)
      (tailChallenges tr) := fun claims => by
  rw [← acceptedOutput_eq_some_iff, acceptedOutput_keccakTail params output head committed hc]

/-- **Messages and challenges accept alike with their encoded transcript.** Under the premise
`hc` on the committed scalar, `encodeTail` gives a tail transcript that accepts as `verifyTail`
does on `messages` and `challenges`. -/
theorem tailAcceptsAlike_encoded (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (hc : ¬ 1 < shape.segments → committed = 0) (state : LayerState shape F)
    (tables : KeccakTables) (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) :
    TailAcceptsAlike params output head committed state tables (encodeTail messages challenges)
      messages challenges := by
  have h := tailAcceptsAlike_decoded params output head committed hc state tables
    (encodeTail messages challenges)
  rwa [tailMessages_encodeTail, tailChallenges_encodeTail] at h

end BinaryJoltQed.Piop.Keccak
