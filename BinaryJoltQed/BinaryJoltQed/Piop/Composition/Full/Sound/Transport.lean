import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Knowledge soundness along maps of verifiers

A verifier of the full configuration can be an existing verifier read through two maps: a map of
public statements and a map of the committed oracles (the sheet map). This file transports
round-by-round knowledge soundness to such a verifier. Nothing here fixes a protocol: the
statements hold for any oracle verifier, so they apply to the epoch-1 verifier read as a full
configuration with no add-on.

Every transport follows from one fact (`knowledgeSound_transport`). Let `V'` decide on each input
`x` as `V` decides on `g x`. Then knowledge soundness of `V` gives knowledge soundness of `V'`,
with the input relation read at `g x`, at errors at least those of `V`. The state function of
`V'` at `x` is the state function of `V` at `g x`.

## Directions

* Errors: soundness at errors `ε` gives soundness at any `ε'` with `ε ≤ ε'` at every challenge
  node. ArkLib proves this (`OracleVerifier.rbrKnowledgeSoundnessUsing_mono`), and
  `knowledgeSound_transport` takes the comparison as a premise.
* Input relation: soundness for `R` gives soundness for any `R'` with `R ⊆ R'`. A witness that
  the extractor returns satisfies `R`, hence `R'`. The converse fails: a verifier with no rounds
  that accepts every input is sound for the relation `True` and is not sound for `False`.
* Output relation: the opposite direction. Soundness for `relOut` gives soundness for any smaller
  output relation, because fewer outputs count as accepted.

## Main definitions

* `pullStatement f V`: the verifier that runs `V` on the statement `f x`.

## Main results

* `knowledgeSound_transport`: the transport along a map of inputs on which the decisions agree.
* `knowledgeSound_pullStatement`, `oracleVerifier_comp`: along a map of statements.
* `knowledgeSound_comapInputs`, `knowledgeSound_mapBundle`: along a map of input oracles.
* `knowledgeSound_of_rel`: for a larger input relation and a smaller output relation.
* `checked_mapBundle`: a certificate along a map of input oracles.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Transport

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open Router.Slots (Checked Errors)
open scoped ENNReal

section Core

variable {protocol : OracleProtocolSpec} {S S' : Type} {WitIn : S → Type}
  {W : S → OracleTranscript protocol → Type}

/-- **Knowledge soundness along a map of inputs, for any state function.** If the protocol is
round-by-round knowledge sound for inputs `S`, it is sound for inputs `S'` read through
`g : S' → S`, with the same draw. The input relation may grow, the valid outputs may shrink and
the error may grow. The state function at `x` is the one at `g x`. -/
theorem prefixDraw_transport (g : S' → S) {relIn : (x : S) → WitIn x → Prop}
    {relIn' : (x : S') → WitIn (g x) → Prop}
    {valid : (x : S) → (tr : OracleTranscript protocol) → W x tr → Prop}
    {valid' : (x : S') → (tr : OracleTranscript protocol) → W (g x) tr → Prop}
    {draw : PrefixDraw oracleRoles ProbComp protocol} {ε ε' : PrefixError oracleRoles protocol}
    (h : rbrKnowledgeSoundnessPrefixDraw oracleRoles protocol relIn valid draw ε)
    (hin : ∀ x w, relIn (g x) w → relIn' x w)
    (hout : ∀ x tr w, valid' x tr w → valid (g x) tr w)
    (hε : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (ho : owner oracleRoles a = .receiver) (history : PartialTranscriptAt oracleRoles pathPrefix),
      ε pathPrefix ho history ≤ ε' pathPrefix ho history) :
    rbrKnowledgeSoundnessPrefixDraw oracleRoles protocol (WitIn := fun x => WitIn (g x))
      (W := fun x => W (g x)) relIn' valid' draw ε' := by
  obtain ⟨F, hF⟩ := h
  refine ⟨{ Witness := fun x => F.Witness (g x)
            toFun := fun x => F.toFun (g x)
            extractRoot := fun x => F.extractRoot (g x)
            extractStep := fun x => F.extractStep (g x)
            extractLeaf := fun x => F.extractLeaf (g x)
            emptyTranscript := fun x w hw =>
              (F.emptyTranscript (g x) w hw).imp fun _ e => ⟨e.1, hin x _ e.2⟩
            proverMove := fun pathPrefix history x => F.proverMove pathPrefix history (g x)
            fullTranscript := fun pathPrefix history x w hw =>
              F.fullTranscript pathPrefix history (g x) w (hout x _ w hw) },
    fun x _ _ pathPrefix ho history =>
      (hF (g x) _ _ pathPrefix ho history).trans (hε pathPrefix ho history)⟩

end Core

variable {protocol : OracleProtocolSpec} {I J StmtOut : Type} {In In' Out : OracleBundle}
  {WitIn : J × In.Data → Type} {W : J × In.Data → OracleTranscript protocol → Type}
  {relIn : (x : J × In.Data) → WitIn x → Prop}
  {relOut : (x : J × In.Data) → (tr : OracleTranscript protocol) →
    OracleVerifier.Output StmtOut Out → W x tr → Prop}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- **Knowledge soundness of a verifier that decides as another one on mapped inputs.** Let `V'`
decide on every input `x` and full transcript as `V` decides on `g x` (`decides`). If `V` is
round-by-round knowledge sound from `relIn` to `relOut` at the node errors `ε`, then `V'` is
sound from `relIn'` to `relOut'` at the node errors `ε'`, given three comparisons:
* `hin`: a witness for `relIn` at `g x` is a witness for `relIn'` at `x`;
* `hout`: an output valid for `relOut'` at `x` is valid for `relOut` at `g x`;
* `hε`: `ε c ≤ ε' c` at every challenge node `c`.

The draw is the same for both, so the uniform draw of `rbrKnowledgeSoundness` is a special case.
The full verifier runs today's checks on the statement and the committed data it reads
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`). -/
theorem knowledgeSound_transport {V : OracleVerifier protocol J StmtOut In Out}
    {V' : OracleVerifier protocol I StmtOut In' Out} (g : I × In'.Data → J × In.Data)
    (decides : ∀ x tr, V'.decisionOn x tr = V.decisionOn (g x) tr)
    {relIn' : (x : I × In'.Data) → WitIn (g x) → Prop}
    {relOut' : (x : I × In'.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W (g x) tr → Prop}
    {ε' : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε)
    (hin : ∀ x w, relIn (g x) w → relIn' x w)
    (hout : ∀ x tr o w, relOut' x tr o w → relOut (g x) tr o w) (hε : ∀ c, ε c ≤ ε' c) :
    V'.rbrKnowledgeSoundnessUsing (WitIn := fun x => WitIn (g x)) (W := fun x => W (g x))
      relIn' relOut' draw ε' := by
  refine (V'.rbrKnowledgeSoundnessUsing_iff _ _ _ _).mpr <|
    prefixDraw_transport g ((V.rbrKnowledgeSoundnessUsing_iff _ _ _ _).mp h) hin ?_
      fun pathPrefix ho _ => hε (spineChallenge oracleRoles pathPrefix ho)
  rintro x tr w ⟨o, accept, valid⟩
  exact ⟨o, (decides x tr).symm.trans accept, hout x tr o w valid⟩

/-- **Larger input relation, smaller output relation.** Soundness from `relIn` to `relOut` gives
soundness from any `relIn'` with `relIn ⊆ relIn'` to any `relOut'` with `relOut' ⊆ relOut`, at
the same errors. The extractor's witness satisfies `relIn`, hence `relIn'`. -/
theorem knowledgeSound_of_rel {V : OracleVerifier protocol J StmtOut In Out}
    {relIn' : (x : J × In.Data) → WitIn x → Prop}
    {relOut' : (x : J × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε)
    (hin : ∀ x w, relIn x w → relIn' x w)
    (hout : ∀ x tr o w, relOut' x tr o w → relOut x tr o w) :
    V.rbrKnowledgeSoundnessUsing relIn' relOut' draw ε :=
  knowledgeSound_transport id (fun _ _ => rfl) h hin hout fun _ => le_rfl

section Statement

/-- **A verifier read along a map of statements.** On the statement `x` it runs `V` on `f x`,
with the same oracles, view and output. This is the verifier that `HostBatches.comap` produces
from a host's scripts (`oracleVerifier_comp`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def pullStatement (f : I → J) (V : OracleVerifier protocol J StmtOut In Out) :
    OracleVerifier protocol I StmtOut In Out where
  verify x v := V.verify (f x) v
  outputMap x v := V.outputMap (f x) v

/-- The oracle verifier of scripts read at `f i` is the oracle verifier of the scripts read along
`f`. -/
theorem oracleVerifier_comp {P Q : Type}
    (s : J → Choreo .oracle (.base In) Out P Q StmtOut protocol) (f : I → J) :
    Choreo.oracleVerifier (fun i => s (f i)) = pullStatement f (Choreo.oracleVerifier s) :=
  rfl

/-- **Knowledge soundness along a map of statements.** If `V` is round-by-round knowledge sound
from `relIn` to `relOut`, then `V` read along `f : I → J` is sound from `relIn` at `f x` to
`relOut` at `f x`, at the same errors. -/
theorem knowledgeSound_pullStatement (f : I → J) {V : OracleVerifier protocol J StmtOut In Out}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε) :
    (pullStatement f V).rbrKnowledgeSoundnessUsing
      (WitIn := fun x => WitIn (f x.1, x.2)) (W := fun x => W (f x.1, x.2))
      (fun x => relIn (f x.1, x.2)) (fun x => relOut (f x.1, x.2)) draw ε :=
  knowledgeSound_transport (fun x => (f x.1, x.2)) (fun _ _ => rfl) h (fun _ _ => id)
    (fun _ _ _ _ => id) fun _ => le_rfl

end Statement

section Oracles

/-- **Knowledge soundness along a map of input oracles.** If `V` is round-by-round knowledge sound
from `relIn` to `relOut`, then `V` reading its input oracles through `r : OracleMap In' In`
(`OracleVerifier.comapInputs`) is sound from `relIn` at the mapped data to `relOut` at the mapped
data, at the same errors. -/
theorem knowledgeSound_comapInputs (r : OracleMap In' In)
    {V : OracleVerifier protocol J StmtOut In Out}
    (h : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε) :
    (V.comapInputs r).rbrKnowledgeSoundnessUsing
      (WitIn := fun x => WitIn (x.1, r.f x.2)) (W := fun x => W (x.1, r.f x.2))
      (fun x => relIn (x.1, r.f x.2)) (fun x => relOut (x.1, r.f x.2)) draw ε := by
  refine knowledgeSound_transport (fun x => (x.1, r.f x.2)) (fun x tr => ?_) h (fun _ _ => id)
    (fun _ _ _ _ => id) fun _ => le_rfl
  simp only [OracleVerifier.decisionOn, OracleVerifier.comapInputs_verifyWith,
    OracleVerifier.comapInputs_outputData]

/-- **Knowledge soundness of scripts read through an oracle map.** Let each script `s i` read the
oracles `In`, and let `m : OracleMap In' In` answer them from the oracles `In'`. If the oracle
verifier of `s` is round-by-round knowledge sound from `relIn` to `relOut`, the oracle verifier of
the scripts `(s i).mapBundle m` is sound from `relIn` at the mapped data to `relOut` at the mapped
data, at the same errors. The full configuration reads today's script through the sheet map in
this form (`todayBatches`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem knowledgeSound_mapBundle {P Q : Type}
    {s : J → Choreo .oracle (.base In) Out P Q StmtOut protocol} (m : OracleMap In' In)
    (h : (Choreo.oracleVerifier s).rbrKnowledgeSoundnessUsing relIn relOut draw ε) :
    (Choreo.oracleVerifier fun i => (s i).mapBundle (c' := .base In') m).rbrKnowledgeSoundnessUsing
      (WitIn := fun x => WitIn (x.1, m.f x.2)) (W := fun x => W (x.1, m.f x.2))
      (fun x => relIn (x.1, m.f x.2)) (fun x => relOut (x.1, m.f x.2)) draw ε := by
  refine knowledgeSound_transport (fun x => (x.1, m.f x.2)) (fun x tr => ?_) h (fun _ _ => id)
    (fun _ _ _ _ => id) fun _ => le_rfl
  rw [Choreo.oracleVerifier_decisionOn_eq, Choreo.oracleVerifier_decisionOn_eq,
    Choreo.eval_mapBundle]

/-- **A certificate along a map of input oracles.** A certificate of the script `s` at the data
`m.f d` is a certificate of `s.mapBundle m` at `d`, with the same state, output test and errors.
The certificate of a script is per input, so a map of statements needs no lemma: the certificate
of the script at `f i` is the certificate of the pulled-back script at `i`. -/
theorem checked_mapBundle {O O' M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p}
    (m : OracleMap O' O) {d : O'.Data} {state : Prop} {post : A → M.Data → Prop}
    {err : Errors p} (cert : Checked s (m.f d) state post err) :
    Checked (s.mapBundle (c' := .base O') m) d state post err := by
  simp only [Checked, Choreo.eval_mapBundle]
  exact cert

end Oracles

end BinaryJoltQed.Piop.Composition.Full.Transport
