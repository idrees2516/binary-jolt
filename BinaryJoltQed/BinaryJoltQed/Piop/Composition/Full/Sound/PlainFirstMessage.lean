import BinaryJoltQed.Piop.Composition.Epoch1.Statements
import BinaryJoltQed.Piop.Composition.Full.PlainVerifier
import BinaryJoltQed.Piop.Composition.Full.Sound.Cast
import BinaryJoltQed.Piop.Composition.Full.Sound.FirstMessage

/-!
# Knowledge soundness of today's script behind the full witness message

The full verifier at a plain shape whose batches are today's script, `todayBatches` read along a
statement map `toEpoch1`, runs after the witness message the epoch-1 script at `toEpoch1 x`, reading
the sheets through `sheetMap` (`fullRemaining_today`, `fullRemaining_comap`). This file moves the
epoch-1 theorem to the verifier that sends the full witness message and then runs that script.

`sheetMap` sends the committed data `(program, (sheets, advice))` to the epoch-1 data
`((), sheets)`: the script after the message factors through the projection of the message onto
the sheets, and the program input oracle is not read. `knowledgeSound_attachWitness_uniform` then
applies with the message map `Prod.fst`.

## Main definitions

* `plainRemaining`: the epoch-1 script after the sheet message, read at `toEpoch1 x` through
  `sheetMap`.

## Main results

* `remainingAt_eq_plainRemaining`: parts whose batches are `todayBatches` read along `toEpoch1`
  run `plainRemaining` after the witness message, at a plain shape.
* `plain_knowledgeSound`: the full witness message followed by `plainRemaining` is round-by-round
  knowledge sound for the epoch-1 relation pulled back along `toEpoch1`, at errors that dominate
  the epoch-1 errors after the first message.
* `plain_knowledgeSound_of_epoch1`: the same from the epoch-1 statement
  `Epoch1.BinaryJoltRbrKnowledgeSoundAt`, with the full error `withMessageError s price`.
* `fullWire_today_comap`: such parts have today's wire and today's draws after the message.
* `parts_knowledgeSound`, `parts_knowledgeSound_of_epoch1`: the parts' own verifier
  `(P.reduction s).verifier` is knowledge sound at `P.nodeError s`, when that error dominates the
  epoch-1 errors after the message. The proof moves `plain_knowledgeSound` along the equality of
  the two wires (`Transport.knowledgeSound_cast_uniform`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open scoped ENNReal
open Spec.Full.Epoch1 (Shape)
open Spec.Epoch1 (HaltingSailRun)
open Schedule
open BinaryJoltQed.Piop.Composition.Epoch1
open Transport (afterFirst)

variable {s : Shape} (toEpoch1 : PublicStatement s → Spec.Epoch1.Instance s.core)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
  (ρ : UnreservedVerifier.Route)

/-- **Today's script after the witness message.** On the public statement `x` it runs the epoch-1
script after the sheet message at the instance `toEpoch1 x`, and answers its sheet queries from
the sheets of the witness message (`sheetMap`). It reads neither the program input oracle nor the
advice table.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def plainRemaining :
    AfterMessage (PublicStatement s) (programBundle s) s (PublicVerifier.rest s.core) :=
  fun x => (PublicVerifier.remaining cursor π ρ (toEpoch1 x)).mapBundle
    (c' := .base (committedBundle s)) (sheetMap s)

/-- **On a plain shape the body is empty for batches equal to today's script read along
`toEpoch1`.** A host stage of `todayBatches` is the empty step, and an extension stage does not
run on a plain shape, whatever the extensions are.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullStep_today_comap (plain : PlainShape s) (facts : DerivedFacts)
    (ext : Extensions (PublicStatement s) (committedBundle s) Unit) :
    fullStep facts s ((todayBatches s cursor π ρ).comap toEpoch1) ext = Step.pass := by
  apply Step.chain_eq_pass
  intro a mem
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 mem
  rw [guardedStep, stageStep]
  cases h : st.isExtension
  · have empty : (todayBatches s cursor π ρ).hostStep st = Step.pass := by
      cases st <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, HostBatches.hostStep_comap, empty,
      Step.comap_pass]
    exact Step.when_pass _
  · simp only [↓reduceIte]
    rw [Stage.runs_of_plain plain facts st ((Stage.isExtension_iff st).1 h)]
    rfl

/-- **Batches equal to today's script read along `toEpoch1` run `plainRemaining`.** On a plain
shape no stage of the body runs anything, whatever the extensions are, so the full verifier of
these batches hands the start value to the closing script, which is `plainRemaining`. The wires
are equal as a theorem, so the agreement is an `HEq`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_today_comap (plain : PlainShape s) (facts : DerivedFacts) {σ : Type}
    (hσ : σ = Unit) (host : HostBatches (PublicStatement s) (committedBundle s) σ)
    (ext : Extensions (PublicStatement s) (committedBundle s) σ)
    (pull : HEq host ((todayBatches s cursor π ρ).comap toEpoch1)) :
    HEq (fullRemaining facts s host ext) (plainRemaining toEpoch1 cursor π ρ) := by
  subst hσ
  rw [eq_of_heq pull]
  have run_pass : ∀ {X : Step (PublicStatement s) (committedBundle s) Unit}, X = Step.pass →
      ∀ {W : OracleProtocolSpec} (close : PublicStatement s → Unit → Rest (committedBundle s) W),
      HEq (fun i => X.run i () W (close i)) (fun i => close i ()) := by
    intro X h W close
    subst h
    rfl
  exact run_pass (fullStep_today_comap toEpoch1 cursor π ρ plain facts ext) _

/-- **Parts that run today's script after the message run `plainRemaining`.** Take parts whose
carried value at the plain shape `s` is `Unit`, and a route `r`. Suppose the parts' batches, read
along `x ↦ (r, x)`, are today's script read along `toEpoch1` (`pull`). Then the parts' verifier
after the witness message at `r` is `plainRemaining`. At `r = P.defaultRoute s` it is the verifier
inside `P.verifier s`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem remainingAt_eq_plainRemaining (plain : PlainShape s) (P : FullProtocolParts)
    (hσ : P.Carried s = Unit) (r : P.Route s)
    (pull : HEq ((P.batches s).comap fun x => (r, x))
      ((todayBatches s cursor π ρ).comap toEpoch1)) :
    HEq (P.remainingAt s r) (plainRemaining toEpoch1 cursor π ρ) :=
  (fullRemaining_comap (fun x => (r, x)) s.derivedFacts s (P.batches s) (P.extensions s)).trans
    (fullRemaining_today_comap toEpoch1 cursor π ρ plain s.derivedFacts hσ _ _ pull)

/-- **Knowledge soundness of today's script behind the full witness message.** Suppose the epoch-1
verifier `PublicVerifier.run cursor π ρ` is round-by-round knowledge sound for halting Sail runs at
the node errors `e`. Then the verifier that sends the full witness message (the sheets and the
advice table) and runs `plainRemaining` is round-by-round knowledge sound for the relation that asks
for a halting Sail run of `toEpoch1 x` with the witness's step count, at any node errors `e'` that
dominate `e` at every challenge after the first message. The extracted witness is the epoch-1 step
count with the advice bytes `advice`; at a plain shape these are `()`.

The script after the message reads only the sheets, so the transport is
`Transport.knowledgeSound_attachWitness_uniform` with the message map `Prod.fst`.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
theorem plain_knowledgeSound (advice : Spec.Full.Epoch1.AdviceBytes s.adviceRegion)
    {e : ChallengeNode oracleRoles (PublicVerifier.spec s.core) → ℝ≥0∞}
    {e' : ChallengeNode oracleRoles (withMessageSpec s (PublicVerifier.rest s.core)) → ℝ≥0∞}
    (h : (Choreo.oracleVerifier (PublicVerifier.run (s := s.core) cursor π ρ)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True) e)
    (he : ∀ c, e (afterFirst _ _ c) ≤ e' (afterFirst _ _ c)) :
    (Choreo.oracleVerifier (withMessage (plainRemaining toEpoch1 cursor π ρ))).rbrKnowledgeSoundness
      (WitIn := fun _ => Spec.Full.Epoch1.Witness s) (W := fun _ _ => Unit)
      (fun x w => HaltingSailRun (toEpoch1 x.1) w.1) (fun _ _ _ (_ : Unit) => True) e' :=
  Transport.knowledgeSound_attachWitness_uniform Prod.fst
    (PublicVerifier.remaining cursor π ρ) toEpoch1
    (sheetMap s) (fun _ => ()) (fun _ _ => rfl) (fun _ n => (n, advice)) h (fun _ _ => id)
    (fun _ _ _ _ => id) he

/-- **The same from the epoch-1 statement.** At the lane cursor `cursor` and the public defaults
(`π = 0` and the zero crossing route) the epoch-1 statement
`Epoch1.BinaryJoltRbrKnowledgeSoundAt s.core`, which `Epoch1.Soundness.rbrKnowledgeSound` proves,
gives knowledge soundness of the full witness message followed by `plainRemaining`, at the errors
`withMessageError s price` for any `price` that is at least the epoch-1 price `PathBudget.atNode` of
the compressed ledger at every challenge after the message.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem plain_knowledgeSound_of_epoch1 (advice : Spec.Full.Epoch1.AdviceBytes s.adviceRegion)
    (epoch1 : Composition.Epoch1.BinaryJoltRbrKnowledgeSoundAt s.core)
    {price : ChallengeNode oracleRoles (PublicVerifier.rest s.core) → ℝ≥0∞}
    (hprice : ∀ c, PathBudget.atNode (PublicVerifier.restUniform s.core).uniform
      (compressedNodes s.core) c ≤ price c) :
    (Choreo.oracleVerifier
      (withMessage (plainRemaining toEpoch1 cursor (fun _ => 0) UnreservedVerifier.zeroRoute))
      ).rbrKnowledgeSoundness
      (WitIn := fun _ => Spec.Full.Epoch1.Witness s) (W := fun _ _ => Unit)
      (fun x w => HaltingSailRun (toEpoch1 x.1) w.1) (fun _ _ _ (_ : Unit) => True)
      (withMessageError s price) :=
  plain_knowledgeSound toEpoch1 cursor (fun _ => 0) UnreservedVerifier.zeroRoute advice
    (epoch1 cursor) hprice

/-- A step whose pullback is the empty step adds no move and no draw: on the rest `q` its wire is
`q` and its draws are those of `q`. -/
private theorem wire_uniform_of_pass {I I' : Type} {B : OracleBundle} {X : Step I B Unit}
    {f : I' → I} (pass : X.comap f = Step.pass) {q q' : OracleProtocolSpec}
    {u : Choreo.HasUniformChallenges q} {u' : Choreo.HasUniformChallenges q'} (hq : q = q')
    (hu : HEq u u') : X.wire q = q' ∧ HEq (X.uniform q u) u' := by
  subst hq
  cases hu
  show (X.comap f).wire q = q ∧ HEq ((X.comap f).uniform q u) u
  rw [pass]
  exact ⟨rfl, HEq.rfl⟩

/-- **Batches that read today's script along `toEpoch1` have today's wire and draws.** Take
batches over the instances `I` whose carried value is `Unit` by `hσ`, and a map `f` from the
public statements. Suppose the batches read along `f` are today's script read along `toEpoch1`
(`pull`). Then, at a plain shape, the full wire of the batches is the epoch-1 wire after the
sheet message, and its uniform draws are the epoch-1 draws. The wire is equal only as a
theorem, so the draws agree as an `HEq`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullWire_today_comap (plain : PlainShape s) (facts : DerivedFacts) {I σ : Type}
    (hσ : σ = Unit) (host : HostBatches I (committedBundle s) σ)
    (ext : Extensions I (committedBundle s) σ) (f : PublicStatement s → I)
    (pull : HEq (host.comap f) ((todayBatches s cursor π ρ).comap toEpoch1)) :
    fullWire facts s host ext = PublicVerifier.rest s.core ∧
      HEq (fullWireUniform facts s host ext) (PublicVerifier.restUniform s.core) := by
  subst hσ
  have pass : fullStep facts s (host.comap f) (Extensions.comap f ext) = Step.pass := by
    rw [eq_of_heq pull]
    exact fullStep_today_comap toEpoch1 cursor π ρ plain facts _
  rw [fullStep_comap] at pass
  exact wire_uniform_of_pass pass (congrArg HostBatches.closeWire (eq_of_heq pull))
    (congr_arg_heq HostBatches.closeUniform (eq_of_heq pull))

/-- A function read through a cast of its domain is the function. -/
private theorem heq_comp_cast {α β γ : Type} (e : α = β) (g : β → γ) :
    HEq (fun a => g (cast e a)) g := by
  subst e
  rfl

/-- **Knowledge soundness of the witness message and a rest, along an equality of rests.** The
verifier that sends the full witness message and runs `R` on the rest `r` is sound at the errors
`withMessageError s price`. Along `r = r'`, with the rests' draws, the scripts and the prices
equal, the verifier that sends the message and runs `R'` is sound at `withMessageError s price'`.
This is `Transport.knowledgeSound_cast_uniform` at the spec `withMessageSpec s r`. -/
private theorem knowledgeSound_withMessage_cast {Stmt : Type} {In : OracleBundle}
    {r r' : OracleProtocolSpec} (h : r = r') [u : Choreo.HasUniformChallenges r]
    [u' : Choreo.HasUniformChallenges r'] (hu : HEq u u') {R : AfterMessage Stmt In s r}
    {R' : AfterMessage Stmt In s r'} (hR : HEq R R') {WitIn : Stmt × In.Data → Type}
    {relIn : (x : Stmt × In.Data) → WitIn x → Prop}
    {price : ChallengeNode oracleRoles r → ℝ≥0∞} {price' : ChallengeNode oracleRoles r' → ℝ≥0∞}
    (hp : HEq price price')
    (sound : (Choreo.oracleVerifier (withMessage R)).rbrKnowledgeSoundness (W := fun _ _ => Unit)
      relIn (fun _ _ _ (_ : Unit) => True) (withMessageError s price)) :
    (Choreo.oracleVerifier (withMessage R')).rbrKnowledgeSoundness (W := fun _ _ => Unit)
      relIn (fun _ _ _ (_ : Unit) => True) (withMessageError s price') :=
  Transport.knowledgeSound_cast_uniform (congrArg (withMessageSpec s) h)
    (by subst h; cases hu; rfl) (by subst h; cases hR; rfl) (by subst h; rfl) (by subst h; rfl)
    (Transport.le_of_heq_errors (congrArg (withMessageSpec s) h) (by subst h; cases hp; rfl)) sound

/-- **Knowledge soundness of the parts' verifier at a plain shape.** Take parts whose carried
value at the plain shape `s` is `Unit` (`hσ`), and whose batches, read along
`x ↦ (P.defaultRoute s, x)`, are today's script at `π` and `ρ` read along `toEpoch1` (`pull`).
Suppose the epoch-1 verifier at `π` and `ρ` is round-by-round knowledge sound for halting Sail
runs at the node errors `e` (`h`). Suppose `P.nodeError s` dominates `e` after the witness
message: at a challenge node `c` of the parts' wire and the same node `c'` of the epoch-1 wire
(`dominates`). Then the parts' verifier `(P.reduction s).verifier` is round-by-round knowledge
sound for the relation that asks for a halting Sail run of `toEpoch1 x` with the witness's step
count, at `P.nodeError s`.

The proof moves `plain_knowledgeSound` along the equality of the parts' wire with the epoch-1
wire (`fullWire_today_comap`) by `Transport.knowledgeSound_cast_uniform`. The extracted advice
bytes are `()`: a plain shape has no advice.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem parts_knowledgeSound (plain : PlainShape s) (P : FullProtocolParts)
    (hσ : P.Carried s = Unit)
    (pull : HEq ((P.batches s).comap fun x => (P.defaultRoute s, x))
      ((todayBatches s cursor π ρ).comap toEpoch1))
    {e : ChallengeNode oracleRoles (PublicVerifier.spec s.core) → ℝ≥0∞}
    (h : (Choreo.oracleVerifier (PublicVerifier.run (s := s.core) cursor π ρ)).rbrKnowledgeSoundness
      (fun input => HaltingSailRun input.1) (fun _ _ _ (_ : Unit) => True) e)
    (dominates : ∀ (c : ChallengeNode oracleRoles (P.wire s))
      (c' : ChallengeNode oracleRoles (PublicVerifier.rest s.core)), HEq c c' →
        e (afterFirst _ _ c') ≤ P.nodeError s (afterFirst _ _ c)) :
    (P.reduction s).verifier.rbrKnowledgeSoundness
      (WitIn := fun _ => Spec.Full.Epoch1.Witness s) (W := fun _ _ => Unit)
      (fun x w => HaltingSailRun (toEpoch1 x.1) w.1) (fun _ _ _ (_ : Unit) => True)
      (P.nodeError s) := by
  obtain ⟨wire, uniform⟩ := fullWire_today_comap toEpoch1 cursor π ρ plain s.derivedFacts hσ
    (P.batches s) (P.extensions s) (fun x => (P.defaultRoute s, x)) pull
  have nodes := congrArg (ChallengeNode oracleRoles) wire.symm
  have advice : Spec.Full.Epoch1.AdviceBytes s.adviceRegion :=
    cast (congrArg Spec.Full.Epoch1.AdviceBytes plain.noAdvice.symm) ()
  exact knowledgeSound_withMessage_cast wire.symm uniform.symm
    (remainingAt_eq_plainRemaining toEpoch1 cursor π ρ plain P hσ (P.defaultRoute s) pull).symm
    (heq_comp_cast nodes _)
    (plain_knowledgeSound toEpoch1 cursor π ρ advice h fun c => dominates _ c (cast_heq nodes c))

/-- **The same from the epoch-1 statement.** At the lane cursor `cursor` and the public defaults
(`π = 0` and the zero crossing route), the epoch-1 statement
`Epoch1.BinaryJoltRbrKnowledgeSoundAt s.core`, which `Epoch1.Soundness.rbrKnowledgeSound` proves,
gives knowledge soundness of the parts' verifier at `P.nodeError s`, when `P.nodeError s` is at
least the epoch-1 price `PathBudget.atNode` of the compressed ledger at every challenge after the
message (`dominates`).
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem parts_knowledgeSound_of_epoch1 (plain : PlainShape s) (P : FullProtocolParts)
    (hσ : P.Carried s = Unit)
    (pull : HEq ((P.batches s).comap fun x => (P.defaultRoute s, x))
      ((todayBatches s cursor (fun _ => 0) UnreservedVerifier.zeroRoute).comap toEpoch1))
    (epoch1 : Composition.Epoch1.BinaryJoltRbrKnowledgeSoundAt s.core)
    (dominates : ∀ (c : ChallengeNode oracleRoles (P.wire s))
      (c' : ChallengeNode oracleRoles (PublicVerifier.rest s.core)), HEq c c' →
        PathBudget.atNode (PublicVerifier.restUniform s.core).uniform (compressedNodes s.core) c'
          ≤ P.nodeError s (afterFirst _ _ c)) :
    (P.reduction s).verifier.rbrKnowledgeSoundness
      (WitIn := fun _ => Spec.Full.Epoch1.Witness s) (W := fun _ _ => Unit)
      (fun x w => HaltingSailRun (toEpoch1 x.1) w.1) (fun _ _ _ (_ : Unit) => True)
      (P.nodeError s) :=
  parts_knowledgeSound toEpoch1 cursor (fun _ => 0) UnreservedVerifier.zeroRoute plain P hσ pull
    (epoch1 cursor) dominates

end BinaryJoltQed.Piop.Composition.Full
