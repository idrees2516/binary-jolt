import BinaryJoltQed.Piop.Stages.Stage

/-!
# The scope of a block, and the one-draw and one-send stages

A `protocol` block runs stages one after another, and each `run` line may read any claim named
earlier in the block. While a stage runs, the claims in scope that it does not read form its
*frame*: a fact about the committed data that the stage cannot change, since every stage keeps the
data. This file gives the three steps that carry the frame along a block, one per `run` line, so
that the proof of a block never names a claim it does not use. The last `run` line of a block and
the `output` line after it are proved with `Stage.Cert.completeAt`, `Stage.Cert.soundAt` and the
lemmas of the section "Messages, checks and the last line".

* Soundness goes backward. To show that a block from false claims rarely ends with true claims,
  each step asks that the claims before the stage follow from the stage's input claims and the
  frame (`Stage.Cert.bindScope`): if the claims before the stage were false, then the stage's
  input claims or the frame were false, and the stage or the rest of the block catches it.
* Completeness goes forward. Each step asks that the stage's input claims hold, and gives the rest
  of the block the stage's true output claims (`Stage.Cert.bindComplete`); the frame stays a
  hypothesis in scope.
* A fact that the stage does not touch at all passes it (`Stage.Cert.passScope`); the statement
  charges the stage's errors, which the proof does not use.

Two small stages sit between batches. In the *one-draw stage* the verifier draws a challenge that
a later batch reads, such as the `γ` that `memory.read` draws before its batch
(`specs/stage-declarations.md`, the `memory.read` table). In the *one-send stage* the prover sends
a value that a later batch reads as an input claim, such as the initial-image evaluation that
`memory.image` reads before its coefficients.

The section "Messages, checks and the last line" gives the lines inside and at the end of a
stage's own script: a prover message whose value the honest prover computes from the data, and a
last line that checks a condition and outputs the claims.

## Main definitions

* `drawStage`: the verifier draws one challenge and outputs it beside the input claims.
* `sendStage`: the prover sends one value and the verifier outputs it beside the input claims.
* `checkThenOutput`: the last line of a block that checks a condition and outputs its claims.
* `Stage.Keeps`: on every transcript, a stage outputs a part of its input claims unchanged.

## Main statements

* `Stage.Cert.bindScope`: soundness of a `run` line followed by the rest of the block.
* `Stage.Cert.bindComplete`: completeness of a `run` line followed by the rest of the block.
* `Stage.Cert.passScope`: a fact that no stage reads passes a certified stage.
* `Stage.Keeps.completeAt`, `evalOutput_bind`: a stage that passes on a part of its input on
  every transcript does so in every honest run.
* `Stage.Cert.bindScopeKeeps`, `Stage.Cert.bindCompleteKeeps`: the steps of a `run` line whose
  rest may also assume that the stage passed on that part of its input.
* `CompleteAt.challenge`: completeness of a challenge, from completeness at every value.
* `drawStage_cert`: the one-draw stage is certified with the error of its draw.
* `sendStage_cert`: the one-send stage is certified with no error.
* `CompleteAt.send`, `completeAt_finish_check`, `completeAt_finish`, `soundAt_done`: completeness
  of a message from the honest prover, of a last check and of any last verifier computation, and
  soundness of a last line.

## Implementation notes

The error of a step is `Stage.errThen`, so that the errors of a block are those of its stages,
each charged once, and `Stage.Cert.sum_errThen_le` adds them up. A frame is a proposition, not a
predicate on the data: every stage keeps the data (`Stage.Cert.keeps`), so the frame is the same
before and after the stage.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::Evidence::draw` (lines 49-52), the
  transcript draw that the one-draw stage models.
* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 706-709), the input message of
  a batch, which the one-send stage models; `memory.image` reads one field there
  (`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::inputs`, line 141).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} {In Out B : Type} {q : OracleProtocolSpec}

/-! ## The steps of a block -/

/-- **The challenges of a stage followed by the rest of a block are uniform** when those of the
rest are. Every challenge of a stage is uniform (`Stage.uniform`), so a block of stages has
uniform challenges, one stage at a time. -/
instance (priority := high) Stage.uniformThen (s : Stage O In Out) (q : OracleProtocolSpec)
    [h : Choreo.HasUniformChallenges q] :
    Choreo.HasUniformChallenges (s.spec.append fun _ => q) :=
  ⟨s.uniform.uniform.append fun _ => h.uniform⟩

/-- **Soundness of a `run` line followed by the rest of the block.** The stage `s` runs on the
input claims `x`, and `frame` stands for the claims in scope that `s` does not read. Suppose that
the claims before the line, `pre`, follow from the input claims of `s` together with the frame.
Suppose that the rest `k` of the block is sound at every output `y` of `s` from the output claims
of `s` together with the frame. Then the line followed by the rest is sound from `pre`, at the
errors of `s` and then of the rest.

The reason: from false `pre`, either the input claims of `s` are false, and `s` makes its output
claims true only through a bad challenge, or the frame is false, and it stays false because `s`
keeps the data. In both cases the rest starts from a false state, unless a challenge of `s` was
bad. -/
theorem Stage.Cert.bindScope [Choreo.HasUniformChallenges q] {s : Stage O In Out} (cs : s.Cert)
    {x : In} {d : O.Data} {pre frame : Prop} {k : Out → Choreo .oracle (.base O) O Unit Unit B q}
    {post : B → O.Data → Prop} {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hPre : s.Pre x d ∧ frame → pre)
    (hk : ∀ y, SoundAt (k y) d (s.Post y d ∧ frame) post cost) :
    SoundAt ((s.script x).bind k) d pre post (s.errThen cost) := by
  refine (SoundAt.bind_of_accepts (cs.soundAt_beside (fun _ => frame) x d) fun tr _ => ?_).weaken
    hPre fun _ _ h => h
  rw [cs.keeps x d tr]
  exact hk _

/-- **Completeness of a `run` line followed by the rest of the block.** If the input claims of
the stage `s` hold, and the rest `k` of the block is complete at every output `y` of `s` whose
output claims hold, then the line followed by the rest is complete. The claims in scope that `s`
does not read stay hypotheses of the proof of `hk`. -/
theorem Stage.Cert.bindComplete {s : Stage O In Out} (cs : s.Cert) {x : In} {d : O.Data}
    {k : Out → Choreo .oracle (.base O) O Unit Unit B q} {post : B → O.Data → Prop}
    (pre : s.Pre x d) (hk : ∀ y, s.Post y d → CompleteAt (k y) d post) :
    CompleteAt ((s.script x).bind k) d post :=
  CompleteAt.bind (cs.completeAt pre) fun y _ h => by
    obtain ⟨rfl, h⟩ := h
    exact hk y h

/-- **A fact that the stage does not read passes it.** If the rest `k` of the block is sound from
`frame` at every output of the stage `s`, then `s` followed by the rest is sound from `frame`, at
the errors of `s` and then of the rest. A false frame stays false while `s` runs, since `s` keeps
the data, so the proof uses only the soundness of the rest and never the errors of `s`. -/
theorem Stage.Cert.passScope [Choreo.HasUniformChallenges q] {s : Stage O In Out} (cs : s.Cert)
    {x : In} {d : O.Data} {frame : Prop} {k : Out → Choreo .oracle (.base O) O Unit Unit B q}
    {post : B → O.Data → Prop} {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hk : ∀ y, SoundAt (k y) d frame post cost) :
    SoundAt ((s.script x).bind k) d frame post (s.errThen cost) := by
  have first : SoundAt (s.script x) d frame (fun _ _ => frame) s.err := by
    by_cases held : frame
    · exact SoundAt.of_holds held
    · exact SoundAt.impossible fun _ h => held h
  refine SoundAt.bind_of_accepts first fun tr _ => ?_
  rw [cs.keeps x d tr]
  exact (hk _).weaken id fun _ _ h => h

/-! ## Points that a stage passes on -/

/-- **A stage passes on a part of its input**: on every transcript `tr` and committed table `d`,
the part `g` of the output claims that the verifier evaluates is the part `f` of the input claims
`x`. A stage that draws new points and outputs them beside the points it was given passes on the
given points, accepting or not: `memory.read` outputs the bit point `p` and the cycle point `r₃`
of its input. A later stage of a block may read these points either from the earlier stage's
output or from the block's input, and `Stage.Keeps` says the two agree. -/
def Stage.Keeps {K : Type} (s : Stage O In Out) (f : In → K) (g : Out → K) : Prop :=
  ∀ x d tr, g ((s.script x).eval d tr).2.1 = f x

/-- **The output of a `run` line followed by the rest**: a fact `P` about the output claims of
`s` followed by `k` holds on every transcript when, for every transcript `tr₁` of `s` and `tr₂`
of the rest, it holds of the output of `k` run at the output and data that `s` evaluates on
`tr₁`. -/
theorem evalOutput_bind {M N : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    {s : Choreo .oracle (.base O) M Unit Unit A p}
    {k : A → Choreo .oracle (.base M) N Unit Unit B q} {d : O.Data} {P : B → Prop}
    (h : ∀ tr₁ tr₂, P ((k (s.eval d tr₁).2.1).eval (s.eval d tr₁).2.2 tr₂).2.1)
    (tr : OracleTranscript (p.append fun _ => q)) : P ((s.bind k).eval d tr).2.1 := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  exact h _ _

/-- **Every honest output passes on the part of the input**: if `s` keeps `f` and `g`, then in
every outcome of the honest run of `s` on `x` the honest output `y` has `g y = f x`, beside any
other fact `post` that the honest outputs satisfy. -/
theorem Stage.Keeps.completeAt {K : Type} {s : Stage O In Out} {f : In → K} {g : Out → K}
    (keeps : s.Keeps f g) {x : In} {d : O.Data} {post : Out → O.Data → Prop}
    (h : CompleteAt (s.script x) d post) :
    CompleteAt (s.script x) d fun y e => post y e ∧ g y = f x := by
  intro obs hobs
  obtain ⟨accept, holds⟩ := h obs hobs
  refine ⟨accept, holds, ?_⟩
  rw [honestOutput_eq_eval hobs]
  exact keeps x d obs.1

/-- **Soundness of a `run` line that passes on a part of its input**, followed by the rest of the
block. As `Stage.Cert.bindScope`, and the rest `k y` need only be sound at the outputs `y` with
`g y = f x`: every transcript of `s` evaluates to such an output (`Stage.Keeps`). -/
theorem Stage.Cert.bindScopeKeeps [Choreo.HasUniformChallenges q] {K : Type}
    {s : Stage O In Out} (cs : s.Cert) {f : In → K} {g : Out → K} (keeps : s.Keeps f g) {x : In}
    {d : O.Data} {pre frame : Prop} {k : Out → Choreo .oracle (.base O) O Unit Unit B q}
    {post : B → O.Data → Prop} {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hPre : s.Pre x d ∧ frame → pre)
    (hk : ∀ y, g y = f x → SoundAt (k y) d (s.Post y d ∧ frame) post cost) :
    SoundAt ((s.script x).bind k) d pre post (s.errThen cost) := by
  refine (SoundAt.bind_of_accepts (cs.soundAt_beside (fun _ => frame) x d) fun tr _ => ?_).weaken
    hPre fun _ _ h => h
  rw [cs.keeps x d tr]
  exact hk _ (keeps x d tr)

/-- **Completeness of a `run` line that passes on a part of its input**, followed by the rest of
the block. As `Stage.Cert.bindComplete`, and the rest `k y` need only be complete at the outputs
`y` with `g y = f x`: every honest output is one (`Stage.Keeps.completeAt`). -/
theorem Stage.Cert.bindCompleteKeeps {K : Type} {s : Stage O In Out} (cs : s.Cert) {f : In → K}
    {g : Out → K} (keeps : s.Keeps f g) {x : In} {d : O.Data}
    {k : Out → Choreo .oracle (.base O) O Unit Unit B q} {post : B → O.Data → Prop}
    (pre : s.Pre x d) (hk : ∀ y, s.Post y d → g y = f x → CompleteAt (k y) d post) :
    CompleteAt ((s.script x).bind k) d post :=
  CompleteAt.bind (keeps.completeAt (cs.completeAt pre)) fun y _ h => by
    obtain ⟨⟨rfl, h⟩, same⟩ := h
    exact hk y h same

/-! ## The one-draw stage -/

/-- **Completeness of a challenge.** If the rest `k` is complete at every value of the challenge,
then the challenge followed by `k` is complete. -/
theorem CompleteAt.challenge {M : OracleBundle} {A C : Type} [SampleableType C]
    {k : C → Choreo .oracle (.base O) M Unit Unit A q} {d : O.Data} {post : A → M.Data → Prop}
    (h : ∀ c, CompleteAt (k c) d post) : CompleteAt (Choreo.challenge C k) d post := by
  intro obs hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨c, -, hobs⟩ := hobs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨r, hr, hobs⟩ := hobs
  rw [Choreo.support_simulateQ_liftChalChallenge] at hr
  erw [mem_support_pure_iff] at hobs
  subst hobs
  exact h c r hr

/-- **The input claims with one value beside them**: the output claims of the one-draw stage,
whose value is the drawn challenge, and of the one-send stage, whose value is the sent value. A
later stage reads the input claims as `y.claims` and the value as `y.value`. -/
structure WithValue (In V : Type) where
  /-- The input claims of the stage, passed on unchanged. -/
  claims : In
  /-- The challenge drawn or the value sent. -/
  value : V

/-- **The one-draw stage.** The verifier draws a challenge `c` from `C` and outputs it beside the
input claims `x`; it checks nothing and keeps the committed data. The output claims `Post ⟨x, c⟩`
may say something about `c`, such as a Schwartz–Zippel event, and the draw charges `ε`.
`crates/binary-jolt-verifier/src/stages/engine.rs::Evidence::draw` (lines 49-52) -/
def drawStage (C : Type) [SampleableType C] (Pre : In → O.Data → Prop)
    (Post : WithValue In C → O.Data → Prop) (ε : ℝ≥0∞) : Stage O In (WithValue In C) where
  spec := OracleProtocolSpec.challenge C OracleProtocolSpec.done
  script :=
    protocol
      input x, oracles o
      verifier sends challenge c : C
      output ⟨x, c⟩, oracles o
  Pre := Pre
  Post := Post
  err _ := ε
  errBound := ε

/-- **The one-draw stage is certified** when true input claims give true output claims at every
challenge, and from false input claims the challenge makes the output claims true with
probability at most `ε`. -/
theorem drawStage_cert {C : Type} [SampleableType C] {Pre : In → O.Data → Prop}
    {Post : WithValue In C → O.Data → Prop} {ε : ℝ≥0∞}
    (complete : ∀ x d c, Pre x d → Post ⟨x, c⟩ d)
    (sound : ∀ x d, ¬ Pre x d → Pr{let c ← $ᵗ C}[Post ⟨x, c⟩ d] ≤ ε) :
    (drawStage C Pre Post ε).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_) fun path => ?_
  · exact CompleteAt.challenge fun c => completeAt_output ⟨rfl, complete x d c pre⟩
  · exact SoundAt.draw (fun c => Post ⟨x, c⟩ d) (sound x d) fun c => soundAt_output id
  · refine le_of_eq (?_ : ∑ _c ∈ challengeNodesOn oracleRoles
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done) path, ε = ε)
    obtain ⟨_, ⟨⟩⟩ := path
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]

/-! ## Messages, checks and the last line -/

/-- Completeness of a prover message whose value the honest prover computes from the data. -/
theorem CompleteAt.send {M : OracleBundle} {A X : Type}
    {q : OracleProtocolSpec} {v : O.Data → X} {k : X → Choreo .oracle (.base O) M Unit Unit A q}
    {d : O.Data} {post : A → M.Data → Prop} (h : CompleteAt (k (v d)) d post) :
    CompleteAt (Choreo.send X (fun _ e => pure ⟨v e, ()⟩) k) d post := by
  intro obs hobs
  rw [Choreo.jointRunAux_send] at hobs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨⟨s, ⟨⟩⟩, hs, hobs⟩ := hobs
  rw [Choreo.support_liftUnif] at hs
  erw [mem_support_pure_iff] at hs
  cases hs
  erw [mem_support_bind_iff] at hobs
  obtain ⟨r, hr, hobs⟩ := hobs
  rw [Choreo.support_simulateQ_liftChalMessage] at hr
  erw [mem_support_pure_iff] at hobs
  subst hobs
  exact h r hr

/-- **The last line of a block that checks `b` and outputs `z`**: what the lines
`verifier checks "name" : φ` and `output z, oracles o` denote at the end of a block, with
`b = decide φ`; it keeps the committed data. -/
abbrev checkThenOutput {A : Type} (name : String) (b : Bool) (z : A) :
    Choreo .oracle (.base O) O Unit Unit A OracleProtocolSpec.done :=
  Choreo.finish (m := .oracle) (Q := Unit)
    (OracleMap.weaken (c₀ := .base O) (c := .base O) (OracleMap.id O))
    (Choreo.VerifierComp.check name b >>= fun _ => pure z)

/-- Completeness of the last line of a block that checks `b` and outputs `y`. -/
theorem completeAt_finish_check {A : Type} {name : String}
    {b : Bool} {y : A} {d : O.Data} {post : A → O.Data → Prop} (hb : b = true) (h : post y d) :
    CompleteAt (checkThenOutput name b y) d post := by
  subst hb
  intro obs hobs
  rw [Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, h⟩

/-- A verifier's last computation, with no message before it, is complete when its checks pass
and its output holds. -/
theorem completeAt_finish {A : Type}
    {s : Choreo .oracle (.base O) O Unit Unit A OracleProtocolSpec.done}
    {m : OracleMap (Choreo.OracleScope.base O).bundle O} {dec : Choreo.VerifierComp (.base O) A}
    (hs : s = Choreo.finish (m := .oracle) (Q := Unit) m dec) {d : O.Data}
    {post : A → O.Data → Prop} (h : (s.eval d ⟨⟩).1.all Choreo.VerifierCheck.holds = true)
    (hp : post (s.eval d ⟨⟩).2.1 (s.eval d ⟨⟩).2.2) : CompleteAt s d post := by
  subst hs
  intro obs hobs
  rw [Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  rw [Choreo.eval] at h hp
  simp only [h, Bool.and_true, ite_true, true_and]
  exact hp

/-- Soundness of the last line of a block: a false state stays false unless the checks pass and
the output claims hold. -/
theorem soundAt_done {M : OracleBundle} {A : Type}
    {s : Choreo .oracle (.base O) M Unit Unit A OracleProtocolSpec.done} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop}
    {err : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞}
    (h : (∀ chk ∈ (s.eval d ⟨⟩).1, chk.holds = true) →
      post (s.eval d ⟨⟩).2.1 (s.eval d ⟨⟩).2.2 → state) :
    SoundAt s d state post err :=
  ⟨.done fun hn accept => hn (h accept.1 accept.2)⟩

/-! ## The one-send stage -/

/-- **The one-send stage.** The prover sends a value `v` of `V`, which the honest prover computes
from the input claims `x` and the committed data, and the verifier outputs it beside `x`; it draws
nothing, checks nothing and keeps the committed data. The output claims `Post ⟨x, v⟩` say what `v`
is, for example an evaluation of the committed data, and a later batch reads `v` as one of its
input claims. A batch whose prover sends its input claims is this stage followed by the batch.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 706-709) -/
def sendStage (V : Type) (honest : In → O.Data → V) (Pre : In → O.Data → Prop)
    (Post : WithValue In V → O.Data → Prop) : Stage O In (WithValue In V) where
  spec := OracleProtocolSpec.message V fun _ => OracleProtocolSpec.done
  script :=
    protocol
      input x, oracles o
      prover sends v : V := honest x o
      output ⟨x, v⟩, oracles o
  Pre := Pre
  Post := Post
  err _ := 0
  errBound := 0

/-- **The one-send stage is certified** when true input claims give true output claims at the
honest value, and true output claims at any sent value give true input claims. The stage draws no
challenge, so from false input claims no run ends with true output claims, and its error is
zero. -/
theorem sendStage_cert {V : Type} {honest : In → O.Data → V} {Pre : In → O.Data → Prop}
    {Post : WithValue In V → O.Data → Prop} (complete : ∀ x d, Pre x d → Post ⟨x, honest x d⟩ d)
    (sound : ∀ x d v, Post ⟨x, v⟩ d → Pre x d) : (sendStage V honest Pre Post).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_) fun _ => ?_
  · exact CompleteAt.send (v := honest x) (completeAt_output ⟨rfl, complete x d pre⟩)
  · exact SoundAt.message fun v => soundAt_output (sound x d v)
  · exact Finset.sum_const_zero.le

end BinaryJoltQed.Piop.Stages
