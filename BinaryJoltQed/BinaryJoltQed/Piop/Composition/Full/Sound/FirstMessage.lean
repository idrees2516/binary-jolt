import BinaryJoltQed.Piop.Composition.Defs.Epoch1.SheetOracle
import BinaryJoltQed.Piop.Composition.Full.Sound.Transport

/-!
# Knowledge soundness across a larger first message

The epoch-1 verifier and the full verifier differ before their first challenge, so the transport
lemmas of `Full/Sound/Transport.lean`, which keep the protocol fixed, do not reach from one to the
other. This file adds the missing step: round-by-round knowledge soundness moves to a protocol whose
first message carries more, when the verifier after the message does not read the added part.

## The two first messages

* **Epoch 1** (`SheetExtraction.withSheets`, the verifier `Epoch1.binaryJolt s` of
  `Epoch1.Soundness.rbrKnowledgeSound`). The statement is an instance `Instance s`, there is no
  input oracle (`.empty`), and the prover's only message before the first challenge is the
  committed sheets `s.Sheets`, queried through `SheetExtraction.sheetInterface`. The protocol is
  `withSheetsSpec s (PublicVerifier.rest s)`.
* **Full configuration** (`withMessage`, the verifier `FullProtocolParts.verifier`). The statement
  is a `PublicStatement s`, the input oracle is `programBundle s`, and the first message is
  `WitnessMessage s`: the trace sheets together with the committed advice table
  (`messageBundle s`, a query goes to one or the other). The protocol is
  `withMessageSpec s (P.wire s)`.

So the full verifier adds two things: the advice table in the first message, and the program
bundle as an input oracle. Rust binds the advice commitment only when the execution has an advice
binding, and then reads the trace commitment, with no challenge in between
(`crates/binary-jolt-verifier/src/verifier/commitments.rs:102`, `bind_trace`, advice branch;
`crates/binary-jolt-verifier/src/verifier/commitments.rs:129`, trace commitment). The committed
program's static table is read only on the committed-program path, as an input oracle
(`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`, static state).

## What a plain shape does with the added parts

At a plain shape (`Schedule.PlainShape`: masks 0 to 3, a public program, no advice) both added parts
are empty. The advice region is `none`, so the advice table is `Unit` and has no queries
(`adviceBundle none = .empty`). The program index is public, so the input oracle is the empty
bundle (`programBundleOf .publicProgram = .empty`). The full verifier at such a shape, built from
`todayBatches`, reads its oracles only through `sheetMap`, which answers sheet queries from the
sheets and drops the input oracle and the advice table. So it reads neither added part, and the
reduction to epoch 1 is a pure transport: the script after the message factors through the
projection of the message onto the sheets.

## What "does not read" means

The new verifier after the message must be the old one at a mapped statement, reading its oracles
through an oracle map `m` whose data map sends the new input data `d` and message `e` to
`(dataMap d, π e)` (`eval_firstMessage`). Then the decision of the new verifier on a transcript is
the decision of the old one on the transcript with the first message mapped by `π`, and that is
all the proof uses (`knowledgeSound_firstMessage_verifier`). The state function of the new
verifier at a history is the old one at the mapped history; at the root it is the old root. The
extractor is the old extractor, so the extracted witness reads only the projected message.

## Main definitions

* `firstTranscript`, `firstHistory`, `afterFirst`: transcripts, histories and challenges of the
  protocol with the larger first message, read in the protocol with the smaller one.
* `firstStateFunction`: a knowledge state function moved to the larger first message.

## Main results

* `knowledgeSound_firstMessage`: the transport for any role-level relations, draws and errors.
* `knowledgeSound_firstMessage_verifier`: the transport between oracle verifiers whose decisions
  agree on mapped transcripts.
* `eval_firstMessage`, `knowledgeSound_attachWitness`, `knowledgeSound_attachWitness_uniform`: the
  transport between scripts that send the first message and then run a script that factors
  through the projection.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Transport

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

section FirstMessage

variable {M M' : Type} {I : OracleInterface M} {I' : OracleInterface M'}
  {rest : OracleProtocolSpec} (π : M' → M)


/-- **A transcript read with its first message mapped.** A transcript of the protocol whose first
message is `M'` gives a transcript of the protocol whose first message is `M`: the first message
`m'` becomes `π m'`, and every later move stays. -/
def firstTranscript (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) :
    OracleTranscript (OracleProtocolSpec.oracle M I rest) :=
  ⟨π tr.1, tr.2⟩

/-- A challenge after the first message, as a challenge of the protocol `oracle X J rest`. -/
abbrev afterFirst (X : Type) (J : OracleInterface X) (c : ChallengeNode oracleRoles rest) :
    ChallengeNode oracleRoles (OracleProtocolSpec.oracle X J rest) :=
  ChallengeNode.child (P := OraclePoly) (roles := oracleRoles) (a := OraclePos.oracle X J)
    (next := fun _ => rest) () c

/-- A history after the first message, with the first message mapped by `π`. -/
def firstHistory {t : OracleProtocolSpec} (b : Unit) (tail : Cursor.Spine rest t)
    (history : PartialTranscriptAt oracleRoles
      (Cursor.Spine.down (P := OraclePoly) (a := OraclePos.oracle M' I') (next := fun _ => rest)
        b tail)) :
    PartialTranscriptAt oracleRoles
      (Cursor.Spine.down (P := OraclePoly) (a := OraclePos.oracle M I) (next := fun _ => rest)
        b tail) :=
  (⟨⟨π history.1.1, rfl⟩, history.2⟩ :
    {x : M // oracleRoles.toFunB (OraclePos.oracle M I) x = b} ×
    PartialTranscriptAt oracleRoles tail)

variable {S S' : Type} {WitIn : S → Type} {WitIn' : S' → Type}
  {W : S → OracleTranscript (OracleProtocolSpec.oracle M I rest) → Type}
  {relIn : (x : S) → WitIn x → Prop} {relIn' : (x : S') → WitIn' x → Prop}
  {valid : (x : S) → (tr : OracleTranscript (OracleProtocolSpec.oracle M I rest)) → W x tr →
    Prop}
  (g : S' → S)
  (F : KnowledgeStateFunction oracleRoles (OracleProtocolSpec.oracle M I rest) S W WitIn relIn
    valid)

include g F

/-- The witnesses of the moved state function: at the root those of `F` at the root, and after the
first message those of `F` at the history with the first message mapped. -/
def firstWitness (x : S') : {t : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) t) →
    PartialTranscriptAt oracleRoles pathPrefix → Type
  | _, .root _, _ => F.Witness (g x) (.root _) ⟨⟩
  | _, .down b tail, history => F.Witness (g x) (.down b tail) (firstHistory π b tail history)

/-- The state of the moved state function: the state of `F` at the mapped history. -/
def firstState (x : S') : {t : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) t) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    firstWitness π g F x pathPrefix history → Prop
  | _, .root _, _, w => F.toFun (g x) (.root _) ⟨⟩ w
  | _, .down b tail, history, w => F.toFun (g x) (.down b tail) (firstHistory π b tail history) w

/-- The step map of the moved state function: the step map of `F` at the mapped history. At the
first message it reads the mapped message. -/
def firstExtractStep (x : S') :
    {a : OraclePos} → {next : OraclePoly.B a → OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) (.liftBind a next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (mv : Move oracleRoles a) →
    firstWitness π g F x (pathPrefix.comp (.down (oracleRoles.toFunB a mv) (.root _)))
      (PartialTranscriptAt.snoc oracleRoles pathPrefix history mv) →
    firstWitness π g F x pathPrefix history
  | _, _, .root _, _, mv, w => F.extractStep (g x) (.root _) ⟨⟩ (π mv) w
  | _, _, .down b tail, history, mv, w =>
    F.extractStep (g x) (.down b tail) (firstHistory π b tail history) mv w

/-- The leaf map of the moved state function: the leaf map of `F` at the mapped history. -/
def firstExtractLeaf (x : S') :
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) (.pure ⟨⟩)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    W (g x) (firstTranscript π (PartialTranscriptAt.complete oracleRoles pathPrefix history)) →
    firstWitness π g F x pathPrefix history
  | .down b tail, history, w =>
    F.extractLeaf (g x) (.down b tail) (firstHistory π b tail history) w

/-- The prover-move condition of the moved state function is that of `F` at the mapped history. -/
theorem firstState_proverMove :
    {a : OraclePos} → {next : OraclePoly.B a → OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) (.liftBind a next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (x : S') →
    owner oracleRoles a = .sender → (mv : Move oracleRoles a) →
    (w : firstWitness π g F x (pathPrefix.comp (.down (oracleRoles.toFunB a mv) (.root _)))
      (PartialTranscriptAt.snoc oracleRoles pathPrefix history mv)) →
    firstState π g F x _ _ w →
    firstState π g F x pathPrefix history (firstExtractStep π g F x pathPrefix history mv w)
  | _, _, .root _, _, x, _, mv, w, hw => F.proverMove (.root _) ⟨⟩ (g x) rfl (π mv) w hw
  | _, _, .down b tail, history, x, ho, mv, w, hw =>
    F.proverMove (.down b tail) (firstHistory π b tail history) (g x) ho mv w hw

/-- The full-transcript condition of the moved state function: an output valid for `valid'` is
valid for `F` on the transcript with the first message mapped (`hout`). -/
theorem firstState_fullTranscript
    {valid' : (x : S') → (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      W (g x) (firstTranscript π tr) → Prop}
    (hout : ∀ x tr w, valid' x tr w → valid (g x) (firstTranscript π tr) w) :
    (pathPrefix : Cursor.Spine (OracleProtocolSpec.oracle M' I' rest) (.pure ⟨⟩)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (x : S') →
    (w : W (g x)
      (firstTranscript π (PartialTranscriptAt.complete oracleRoles pathPrefix history))) →
    valid' x _ w →
    firstState π g F x pathPrefix history (firstExtractLeaf π g F x pathPrefix history w)
  | .down b tail, history, x, w, hw =>
    F.fullTranscript (.down b tail) (firstHistory π b tail history) (g x) w (hout x _ w hw)

/-- **A knowledge state function moved to a larger first message.** Let `F` be a knowledge state
function of the protocol whose first message is `M`. On the protocol whose first message is `M'`,
with the same moves after it, read every history with its first message mapped by `π` and every
statement through `g`. The extracted input witness passes through `φ`. -/
def firstStateFunction (φ : ∀ x, WitIn (g x) → WitIn' x)
    (hin : ∀ x w, relIn (g x) w → relIn' x (φ x w))
    {valid' : (x : S') → (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      W (g x) (firstTranscript π tr) → Prop}
    (hout : ∀ x tr w, valid' x tr w → valid (g x) (firstTranscript π tr) w) :
    KnowledgeStateFunction oracleRoles (OracleProtocolSpec.oracle M' I' rest) S'
      (fun x tr => W (g x) (firstTranscript π tr)) WitIn' relIn' valid' where
  Witness := firstWitness π g F
  toFun := firstState π g F
  extractRoot x w := (F.extractRoot (g x) w).map (φ x)
  extractStep := firstExtractStep π g F
  extractLeaf := firstExtractLeaf π g F
  emptyTranscript x w hw := by
    obtain ⟨v, he, hv⟩ := F.emptyTranscript (g x) w hw
    exact ⟨φ x v, congrArg (Option.map (φ x)) he, hin x v hv⟩
  proverMove pathPrefix history x := firstState_proverMove π g F pathPrefix history x
  fullTranscript pathPrefix history x := firstState_fullTranscript π g F hout pathPrefix history x

omit F in
/-- **Round-by-round knowledge soundness across a larger first message.** Let the protocols
`oracle M I rest` and `oracle M' I' rest` differ only in the first message. Suppose the first is
round-by-round knowledge sound from `relIn` to `valid`. Read statements through `g`, the first
message through `π` and extracted witnesses through `φ`. Then the second is sound from `relIn'` to
`valid'`, given:
* `hin`: an extracted witness for `relIn` at `g x` maps to a witness for `relIn'` at `x`;
* `hout`: an output valid for `valid'` is valid for `valid` on the transcript with the first
  message mapped;
* `hdraw`: the two draws agree at every challenge after the first message;
* `hε`: at every such challenge the error of the first protocol is at most that of the second.

The first message draws no challenge, so these are all the challenges. -/
theorem knowledgeSound_firstMessage (φ : ∀ x, WitIn (g x) → WitIn' x)
    {valid' : (x : S') → (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      W (g x) (firstTranscript π tr) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M' I' rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M I rest) → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M' I' rest) → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing oracleRoles (OracleProtocolSpec.oracle M I rest) relIn valid
      draw ε)
    (hin : ∀ x w, relIn (g x) w → relIn' x (φ x w))
    (hout : ∀ x tr w, valid' x tr w → valid (g x) (firstTranscript π tr) w)
    (hdraw : ∀ c : ChallengeNode oracleRoles rest,
      draw' (afterFirst M' I' c) = draw (afterFirst M I c))
    (hε : ∀ c : ChallengeNode oracleRoles rest,
      ε (afterFirst M I c) ≤ ε' (afterFirst M' I' c)) :
    rbrKnowledgeSoundnessUsing oracleRoles (OracleProtocolSpec.oracle M' I' rest)
      (W := fun x tr => W (g x) (firstTranscript π tr)) relIn' valid' draw' ε' := by
  obtain ⟨F, bound⟩ := h
  refine ⟨firstStateFunction π g F φ hin hout, ?_⟩
  intro x a next pathPrefix ho history
  cases pathPrefix with
  | root => cases ho
  | down b tail =>
    have hd := hdraw (spineChallenge oracleRoles tail ho)
    have step := (bound (g x) a next (.down b tail) ho (firstHistory π b tail history)).trans
      (hε (spineChallenge oracleRoles tail ho))
    dsimp only [prefixSampleAt, PrefixDraw.ofNodes, PrefixError.ofNodes] at step ⊢
    erw [hd]
    exact step

end FirstMessage

section Verifier

variable {M M' : Type} {I : OracleInterface M} {I' : OracleInterface M'}
  {rest : OracleProtocolSpec} (π : M' → M) {J I₀ StmtOut : Type} {In In' Out : OracleBundle}


/-- **Knowledge soundness of a verifier whose first message carries more.** Let `V` read the first
message `M`, and let `V'` read the first message `M'`, with the same moves after it. Suppose `V'`
decides on every input `x` and transcript as `V` decides on `g x` and the transcript with the first
message mapped by `π` (`decides`). Then round-by-round knowledge soundness of `V` gives that of
`V'`, with the comparisons of `knowledgeSound_firstMessage` on the relations, draws and errors.
The witness that `V'` extracts at `x` is the one that `V` extracts at `g x`, mapped by `φ`. -/
theorem knowledgeSound_firstMessage_verifier
    {V : OracleVerifier (OracleProtocolSpec.oracle M I rest) J StmtOut In Out}
    {V' : OracleVerifier (OracleProtocolSpec.oracle M' I' rest) I₀ StmtOut In' Out}
    (g : I₀ × In'.Data → J × In.Data)
    (decides : ∀ x tr, V'.decisionOn x tr = V.decisionOn (g x) (firstTranscript π tr))
    {WitIn : J × In.Data → Type} {WitIn' : I₀ × In'.Data → Type}
    (φ : ∀ x, WitIn (g x) → WitIn' x)
    {W : J × In.Data → OracleTranscript (OracleProtocolSpec.oracle M I rest) → Type}
    {relIn : (x : J × In.Data) → WitIn x → Prop}
    {relIn' : (x : I₀ × In'.Data) → WitIn' x → Prop}
    {relOut : (x : J × In.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M I rest)) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relOut' : (x : I₀ × In'.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      OracleVerifier.Output StmtOut Out → W (g x) (firstTranscript π tr) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M' I' rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M I rest) → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M' I' rest) → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε)
    (hin : ∀ x w, relIn (g x) w → relIn' x (φ x w))
    (hout : ∀ x tr o w, relOut' x tr o w → relOut (g x) (firstTranscript π tr) o w)
    (hdraw : ∀ c, draw' (afterFirst M' I' c) = draw (afterFirst M I c))
    (hε : ∀ c, ε (afterFirst M I c) ≤ ε' (afterFirst M' I' c)) :
    V'.rbrKnowledgeSoundnessUsing (W := fun x tr => W (g x) (firstTranscript π tr)) relIn'
      relOut' draw' ε' := by
  refine (V'.rbrKnowledgeSoundnessUsing_iff _ _ _ _).mpr <|
    knowledgeSound_firstMessage π g φ ((V.rbrKnowledgeSoundnessUsing_iff _ _ _ _).mp h) hin ?_
      hdraw hε
  rintro x tr w ⟨o, accept, valid⟩
  exact ⟨o, (decides x tr).symm.trans accept, hout x tr o w valid⟩

variable {StmtIn StmtIn' Q : Type}

/-- **The script after a larger first message, read through the projection.** Let `rem` run after
the first message `M`. Let the script after `M'` run `rem` at `f y`, reading its oracles through
`m`, where `m` answers the input oracles from `dataMap` of the new ones and the message from `π` of
the new message (`hm`). Then the whole new script on `tr` evaluates as the whole old script on
the transcript with the first message mapped, at the mapped statement and input data. -/
theorem eval_firstMessage
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (f : StmtIn' → StmtIn)
    (m : OracleMap (In'.sum (OracleBundle.of M' I')) (In.sum (OracleBundle.of M I)))
    (dataMap : In'.Data → In.Data) (hm : ∀ d e, m.f (d, e) = (dataMap d, π e))
    (x : StmtIn') (d : In'.Data) (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) :
    ((Choreo.attachWitness (In := In') I' x).bind
        fun y => (rem (f y)).mapBundle (c' := .base _) m).eval d tr =
      ((Choreo.attachWitness (In := In) I (f x)).bind rem).eval (dataMap d)
        (firstTranscript π tr) := by
  obtain ⟨e, tr⟩ := tr
  have lhs := Choreo.eval_bind (Choreo.attachWitness (In := In') I' x)
    (fun y => (rem (f y)).mapBundle (c' := .base _) m) d
    (⟨e, ⟨⟩⟩ : OracleTranscript (OracleProtocolSpec.oracle M' I' .done)) tr
  have rhs := Choreo.eval_bind (Choreo.attachWitness (In := In) I (f x)) rem (dataMap d)
    (⟨π e, ⟨⟩⟩ : OracleTranscript (OracleProtocolSpec.oracle M I .done)) tr
  simp only [Choreo.eval_mapBundle, hm] at lhs rhs
  exact lhs.trans rhs.symm

/-- **Knowledge soundness of a script whose first message carries more.** Let the old script send
the message `M` and then run `rem`. Let the new script send the message `M'` and then run `rem` at
`f y`, reading its oracles through `m`, which answers the old input oracles from `dataMap` of the
new ones and the old message from `π` of the new one (`hm`). Then round-by-round knowledge
soundness of the old script gives that of the new one, for the input relation `relIn'` at `x`
that the witness of `relIn` at `(f x.1, dataMap x.2)` gives through `φ`, and at errors `ε'` that
dominate `ε` after the first message. The draws must agree after the first message (`hdraw`).
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
theorem knowledgeSound_attachWitness
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (f : StmtIn' → StmtIn)
    (m : OracleMap (In'.sum (OracleBundle.of M' I')) (In.sum (OracleBundle.of M I)))
    (dataMap : In'.Data → In.Data) (hm : ∀ d e, m.f (d, e) = (dataMap d, π e))
    {WitIn : StmtIn × In.Data → Type} {WitIn' : StmtIn' × In'.Data → Type}
    (φ : ∀ x, WitIn (f x.1, dataMap x.2) → WitIn' x)
    {W : StmtIn × In.Data → OracleTranscript (OracleProtocolSpec.oracle M I rest) → Type}
    {relIn : (x : StmtIn × In.Data) → WitIn x → Prop}
    {relIn' : (x : StmtIn' × In'.Data) → WitIn' x → Prop}
    {relOut : (x : StmtIn × In.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M I rest)) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relOut' : (x : StmtIn' × In'.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      OracleVerifier.Output StmtOut Out → W (f x.1, dataMap x.2) (firstTranscript π tr) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M' I' rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M I rest) → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M' I' rest) → ℝ≥0∞}
    (h : (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M I rest)
      fun x => (Choreo.attachWitness (In := In) I x).bind rem).rbrKnowledgeSoundnessUsing
        relIn relOut draw ε)
    (hin : ∀ x w, relIn (f x.1, dataMap x.2) w → relIn' x (φ x w))
    (hout : ∀ x tr o w, relOut' x tr o w →
      relOut (f x.1, dataMap x.2) (firstTranscript π tr) o w)
    (hdraw : ∀ c, draw' (afterFirst M' I' c) = draw (afterFirst M I c))
    (hε : ∀ c, ε (afterFirst M I c) ≤ ε' (afterFirst M' I' c)) :
    (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M' I' rest)
      fun x => (Choreo.attachWitness (In := In') I' x).bind
        fun y => (rem (f y)).mapBundle (c' := .base _) m).rbrKnowledgeSoundnessUsing
      (W := fun x tr => W (f x.1, dataMap x.2) (firstTranscript π tr)) relIn' relOut' draw' ε' :=
  knowledgeSound_firstMessage_verifier π (fun x => (f x.1, dataMap x.2))
    (fun x tr => by
      obtain ⟨x, d⟩ := x
      rw [Choreo.oracleVerifier_decisionOn_eq, Choreo.oracleVerifier_decisionOn_eq,
        eval_firstMessage π rem f m dataMap hm])
    φ h hin hout hdraw hε

/-- **The same with uniform challenges.** When every challenge after the first message is drawn
uniformly, the two draws agree, and soundness with the uniform draw moves as in
`knowledgeSound_attachWitness`. -/
theorem knowledgeSound_attachWitness_uniform [Choreo.HasUniformChallenges rest]
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (f : StmtIn' → StmtIn)
    (m : OracleMap (In'.sum (OracleBundle.of M' I')) (In.sum (OracleBundle.of M I)))
    (dataMap : In'.Data → In.Data) (hm : ∀ d e, m.f (d, e) = (dataMap d, π e))
    {WitIn : StmtIn × In.Data → Type} {WitIn' : StmtIn' × In'.Data → Type}
    (φ : ∀ x, WitIn (f x.1, dataMap x.2) → WitIn' x)
    {W : StmtIn × In.Data → OracleTranscript (OracleProtocolSpec.oracle M I rest) → Type}
    {relIn : (x : StmtIn × In.Data) → WitIn x → Prop}
    {relIn' : (x : StmtIn' × In'.Data) → WitIn' x → Prop}
    {relOut : (x : StmtIn × In.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M I rest)) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relOut' : (x : StmtIn' × In'.Data) →
      (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) →
      OracleVerifier.Output StmtOut Out → W (f x.1, dataMap x.2) (firstTranscript π tr) → Prop}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M I rest) → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles (OracleProtocolSpec.oracle M' I' rest) → ℝ≥0∞}
    (h : (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M I rest)
      fun x => (Choreo.attachWitness (In := In) I x).bind rem).rbrKnowledgeSoundness
        relIn relOut ε)
    (hin : ∀ x w, relIn (f x.1, dataMap x.2) w → relIn' x (φ x w))
    (hout : ∀ x tr o w, relOut' x tr o w →
      relOut (f x.1, dataMap x.2) (firstTranscript π tr) o w)
    (hε : ∀ c, ε (afterFirst M I c) ≤ ε' (afterFirst M' I' c)) :
    (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M' I' rest)
      fun x => (Choreo.attachWitness (In := In') I' x).bind
        fun y => (rem (f y)).mapBundle (c' := .base _) m).rbrKnowledgeSoundness
      (W := fun x tr => W (f x.1, dataMap x.2) (firstTranscript π tr)) relIn' relOut' ε' := by
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw] at h ⊢
  exact knowledgeSound_attachWitness π rem f m dataMap hm φ h hin hout (fun _ => rfl) hε

end Verifier

end BinaryJoltQed.Piop.Composition.Full.Transport
