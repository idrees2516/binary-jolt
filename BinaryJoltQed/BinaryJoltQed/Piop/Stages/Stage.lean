import BinaryJoltQed.Piop.Stages.SoundAt
import ArkLib.Interactive.Choreo.Lift
import ArkLib.Interactive.Choreo.CompletenessError

/-!
# Stages of claims and their certificates

A polynomial IOP in Binary Jolt is a sequence of stages over the committed trace data. Each stage
takes input claims about the committed data, exchanges messages and challenges with the prover,
and leaves output claims about the same data. A stage is complete when an honest run from true
input claims accepts and leaves true output claims. It is sound when a run from false input claims
reaches an accepting transcript with true output claims only through a bad challenge, with the
probability of each bad challenge bounded by an error.

A `Stage` bundles an ArkLib oracle script from input claims to output claims with what the claims
say about the committed data and with the error of each challenge. Its certificate (`Stage.Cert`)
states completeness and soundness in ArkLib's terms. A protocol is a `protocol` block whose `run`
lines run stages on claims named earlier in the block. The claims a stage does not read stay in
scope as names, and the block's `output` line collects the claims it hands on:

```
protocol
  input c
  run e ← fun _ => stage₁.script c.first
  run y, oracles o ← fun _ => stage₂.script c.second
  output ⟨e, y⟩, oracles o
```

In `run e ← fun _ => …`, the `fun _ =>` ignores the output of the line above: each stage reads
its input claims by name from the scope, here `c.first` and `c.second`, not from the stage before
it.

The block is itself a stage, whose script is the block, and whose messages and challenges are
those of its stages in order. Its certificate is proved one input at a time. *Soundness at one
input* (`SoundAt`) is ArkLib's round-by-round soundness for one run: a soundness tree for the run
of a script on given claims and data, rooted at the truth of the input claims, whose leaves ask
that every check pass and that the output claims hold, and in which, while the claims are false,
the challenge at each node makes them true with probability at most its error.
`Stage.Cert.soundAt_beside` and `Stage.Cert.completeAt` give each `run` line's soundness and
completeness at that input, `SoundAt.bind_of_accepts` and `CompleteAt.bind` chain
them along the block, and `Stage.Cert.of_inputs` collects them into a certificate.

## Main definitions

* `Stage`: a stage over the committed data, from input claims to output claims.
* `holdsAt`: the claims true of one committed table, as a relation of ArkLib's completeness.
* `Stage.Cert`: its certificate: it keeps the data, it is perfectly complete, it is
  round-by-round sound, and its errors along a run sum to at most its error bound.
* `verdict`, `honestOutput`: the verifier's verdict and the honest prover's output in an outcome
  of a joint run.
* `CompleteAt`: completeness at one input and one committed table.
* `Stage.errThen`: the errors of a block that runs a stage and then the rest of the block.
* `outputLine`, `Stage.specThenOutput`, `Stage.errThenOutput`: the `output` line of a block, and
  the messages and errors of a last stage followed by it.

## Main statements

* `Stage.Cert.of_inputs`: a certificate from soundness and completeness at each input.
* `Stage.Cert.soundAt`: a certified stage is sound at every input.
* `Stage.Cert.soundAt_beside`: a certified stage is sound at one input beside any fact about the
  committed data, which it cannot change.
* `Stage.Cert.completeAt`, `CompleteAt.bind`: completeness at one input, and along a block.
* `honestOutput_eq_eval`: the honest output of a run is the evaluated output of its transcript.
* `Stage.Cert.sum_errThen_le`, `Stage.Cert.sum_errThenOutput_le`: the errors along a run of a
  block add up stage by stage.
* `eval_bind_keeps`, `soundAt_output`, `completeAt_output`: a block keeps the data when each of
  its lines does, and its `output` line is sound and complete.
* `soundAt_liftContext`: soundness at one input survives a lift of the claims.

## Implementation notes

Every stage here keeps the committed data: claim reductions read the trace commitment and commit
nothing. This is what lets a claim about the data stay true or false while another stage runs, and
so lets a later `run` line read it from scope. Soundness is proved one input at a time because a
later line of a block may read any earlier name, also the block's input, which the composition
theorems of ArkLib (`Choreo.rbrSoundnessUsing_bind`, `PerfectlyComplete.bind`) do not allow.
`SoundAt` and its rules are in `Piop/Stages/SoundAt.lean`, and `SoundAt.sound` turns soundness
at every input back into ArkLib's round-by-round soundness.

A stage may assume a claim that a later stage establishes. In Binary Jolt the earlier stages read
the one-hot chunks of the trace as if they were well formed, and the final cycle reduction checks
the chunk mirror identity in its terminal sum
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/mod.rs:53`, the member `chunk_mirror`). Here
the assumed fact is an input claim of the later stage (`CycleInputClaims.mirror`), which the block
reads from its own input. The stages in between do not carry it: each of them keeps the data about
which it speaks, so `Stage.Cert.soundAt_beside` covers the runs in which it is false. In the earlier
form, where each stage passed the untouched claims on in a record, the fact had to be a field of
every record between the two stages.

Every stage reads and returns the same oracle bundle `O`. That alone does not forbid oracle
messages: the protocol spec of a stage may still contain oracle messages that live only inside the
stage. The eight stage scripts of the RV64I PIOP (`rv64iStage`) contain none, only public messages
and challenges, and every run of each keeps the committed data (`Stage.Cert.keeps`). Binary Jolt has
no stage that commits after the first stage starts: the verifier reads the one trace commitment at
the start of the execution body
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:307`, `read_execution`), and in the
protocol the witness message is the only oracle message and comes first
(`Composition.Full.withMessage`). The folded oracles of the WHIR opening belong to the commitment
scheme, not to a stage.

## References

* Binary Jolt book, chapter "Layout", section "Stage order": the stages of the PIOP and the claims
  each one hands to the next.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

/-- **A stage** over the committed data `O`, from input claims of type `In` to output claims of
type `Out`. The verifier and the honest prover run `script`; `Pre` and `Post` say when the input
and the output claims are true of the committed data; the verifier charges the error `err c` at
each challenge `c`, and the errors along any run sum to at most `errBound`. -/
structure Stage (O : OracleBundle) (In Out : Type) where
  /-- The messages and challenges of the stage, in order. -/
  spec : OracleProtocolSpec
  /-- Every challenge is drawn uniformly from its type. -/
  [uniform : Choreo.HasUniformChallenges spec]
  /-- The verifier and the honest prover. -/
  script : Choreo.OracleScript In O Out O spec Unit Unit
  /-- The input claims are true of the committed data. -/
  Pre : In → O.Data → Prop
  /-- The output claims are true of the committed data. -/
  Post : Out → O.Data → Prop
  /-- A bound on the probability that the challenge drawn at node `c` turns false claims
  true. -/
  err : ChallengeNode oracleRoles spec → ℝ≥0∞
  /-- A bound on the total error along any run. -/
  errBound : ℝ≥0∞

attribute [instance] Stage.uniform

variable {O M N : OracleBundle} {In Out A B : Type} {p q : OracleProtocolSpec}

/-- The claims `C` true of the committed table `d`, as a relation of ArkLib's completeness: the
statements `x` at the data `d` with `C x d`, with the empty prover state. -/
def holdsAt (C : In → O.Data → Prop) (d : O.Data) : Set ((In × O.Data) × Unit) :=
  {z | z.1.2 = d ∧ C z.1.1 d}

/-- **The certificate of a stage.** Every run keeps the committed data. From input claims true of a
table `d`, every honest run accepts with output claims true of `d`. The verifier is round-by-round
sound from `Pre` to `Post` with the error `err`: from false input claims, an accepting run ends with
true output claims only if some challenge `c` turns the claims true, which has probability at most
`err c`; a rejected run may end with any output claims. Along every run the errors sum to at most
`errBound`. -/
structure Stage.Cert (s : Stage O In Out) : Prop where
  /-- Every run, accepting or not, outputs the committed data it was given. The verifier's
  evaluation `(s.script x).eval d tr` on the transcript `tr` is the triple of its checks, its
  output claims and its output data; `.2.2` is the output data. -/
  keeps : ∀ x d tr, ((s.script x).eval d tr).2.2 = d
  /-- From input claims true of `d`, every honest run accepts with output claims true of `d`. -/
  complete : ∀ d, Choreo.PerfectlyComplete s.script (holdsAt s.Pre d) (holdsAt s.Post d)
  /-- From false input claims, the verifier accepts true output claims only after a challenge
  `c` that turns the claims true, which happens with probability at most `err c`. -/
  sound : (Choreo.oracleVerifier s.script).rbrSoundness {z | s.Pre z.1 z.2}
    {z | s.Post z.1 z.2} s.err
  /-- Along every path of the protocol, the errors of the challenges sum to at most
  `errBound`. -/
  bound : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles s.spec path, s.err c ≤ s.errBound

/-! ## Soundness and completeness at one input -/

/-- **The verifier's verdict** in an outcome `obs` of a joint run: `some` of its output claims
and output data when every check passes, and `none` when a check fails. -/
abbrev verdict {p : OracleProtocolSpec} {Y : Generic.Transcript oracleRoles p → Type} {Z : Type}
    (obs : Outcome oracleRoles p Y Z) : Option Z :=
  obs.2.2

/-- **The honest prover's output** in an outcome `obs` of a joint run: the output claims and the
output data that it computes, without its final private state. -/
abbrev honestOutput {p : OracleProtocolSpec} {X Q Z : Type}
    (obs : Outcome oracleRoles p (fun _ => X × Q) Z) : X :=
  obs.2.1.1

/-- **The honest prover's output is the verifier's evaluation of its transcript.** In every
outcome `obs` of a joint run of `s` on the committed table `d`, the output claims and output data
that the honest prover computes are those that the verifier's evaluation `s.eval d obs.1` reads
from the transcript `obs.1` of the run, whether or not the checks pass. So a fact about the
evaluated output on every transcript is a fact about every honest output. -/
theorem honestOutput_eq_eval {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {ok : Bool} {obs : Outcome oracleRoles p (fun _ => (A × M.Data) × Unit) (A × M.Data)}
    (h : obs ∈ support (s.jointRunAux () d ok)) :
    honestOutput obs = ((s.eval d obs.1).2.1, (s.eval d obs.1).2.2) :=
  Choreo.jointRunAux_claim_eq_evalClaim s () d ok obs h

/-- **Completeness at one input**: in every outcome of the honest run of `s` on the committed
table `d`, the verifier accepts with the honest prover's output, that is, its verdict is `some`
of the output claims and output data that the honest prover computes, and these satisfy
`post`. -/
def CompleteAt (s : Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data)
    (post : A → M.Data → Prop) : Prop :=
  ∀ obs ∈ support (s.jointRunAux () d true), verdict obs = some (honestOutput obs) ∧
    post (honestOutput obs).1 (honestOutput obs).2

/-- **Completeness along a block.** If every honest run of `s` accepts with an output in `mid`,
and the rest `k` is complete from every output in `mid`, then `s` followed by `k` is complete.
The rest may read any name in scope, not only the output of `s`. -/
theorem CompleteAt.bind {s : Choreo .oracle (.base O) M Unit Unit A p}
    {k : A → Choreo .oracle (.base M) N Unit Unit B q} {d : O.Data} {mid : A → M.Data → Prop}
    {post : B → N.Data → Prop} (hs : CompleteAt s d mid)
    (hk : ∀ a e, mid a e → CompleteAt (k a) e post) : CompleteAt (s.bind k) d post := by
  intro obs hobs
  obtain ⟨o₁, h₁, o₂, h₂, he⟩ :=
    Choreo.support_jointRunAux_bindPath (p₂ := fun _ => q) s (fun _ => k) () d true obs hobs
  obtain ⟨accept, out⟩ := hs o₁ h₁
  rw [show o₁.2.2 = some o₁.2.1.1 from accept, Option.isSome_some] at h₂
  dsimp only [verdict, honestOutput]
  rw [he]
  exact hk _ _ out o₂ h₂

/-- **A certificate from each input.** A stage that keeps the data, is complete at each input
with true input claims, is sound at each input with the error `err` (`SoundAt`: a soundness tree
for the run on those claims, whose leaves ask that the checks pass and the output claims hold),
and whose errors sum to at most `errBound` along every path is certified. -/
theorem Stage.Cert.of_inputs {s : Stage O In Out}
    (keeps : ∀ x d tr, ((s.script x).eval d tr).2.2 = d)
    (complete : ∀ x d, s.Pre x d → CompleteAt (s.script x) d fun y e => e = d ∧ s.Post y d)
    (sound : ∀ x d, SoundAt (s.script x) d (s.Pre x d) s.Post s.err)
    (bound : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles s.spec path, s.err c ≤ s.errBound) :
    s.Cert where
  keeps := keeps
  complete d := by
    rintro ⟨x, e⟩ ⟨⟩ ⟨same, pre⟩ obs hobs
    subst same
    exact complete x e pre obs hobs
  sound := SoundAt.sound sound
  bound := bound

/-- **Completeness at one input.** From true input claims at the table `d`, every honest run of
a certified stage accepts, keeps `d`, and leaves true output claims. -/
theorem Stage.Cert.completeAt {s : Stage O In Out} (c : s.Cert) {x : In} {d : O.Data}
    (pre : s.Pre x d) : CompleteAt (s.script x) d fun y e => e = d ∧ s.Post y d :=
  fun obs hobs => c.complete d (x, d) () ⟨rfl, pre⟩ obs hobs

/-- **The certificate as a soundness tree.** At every input `x` and committed table `d`, a run
from false input claims reaches an accepting transcript with true output claims only through a
bad challenge. -/
theorem Stage.Cert.soundAt {s : Stage O In Out} (c : s.Cert) (x : In) (d : O.Data) :
    SoundAt (s.script x) d (s.Pre x d) s.Post s.err :=
  SoundAt.of_sound c.sound id fun _ h => h

/-- **A stage beside the rest of the scope.** Let `rest` be a fact about the committed data, such as
the claims in scope that the stage does not read. From false input claims or a false `rest`, an
accepting run of a certified stage ends with true output claims and a true `rest` only through a bad
challenge of the stage. If `rest` is false it stays false, because the stage keeps the data, and no
run ends with it true. -/
theorem Stage.Cert.soundAt_beside {s : Stage O In Out} (c : s.Cert) (rest : O.Data → Prop)
    (x : In) (d : O.Data) :
    SoundAt (s.script x) d (s.Pre x d ∧ rest d) (fun y e => s.Post y e ∧ rest e) s.err := by
  by_cases held : rest d
  · exact SoundAt.weaken (c.soundAt x d) (fun h => ⟨h, held⟩) fun _ _ h => h.1
  · refine SoundAt.impossible fun tr h => held ?_
    rw [← c.keeps x d tr]
    exact h.2

/-! ## The lines of a block -/

/-- **A block keeps the committed data** when its first part does on every transcript and the
rest does at every output of the first part. -/
theorem eval_bind_keeps {s : Choreo .oracle (.base O) O Unit Unit A p}
    {k : A → Choreo .oracle (.base O) O Unit Unit B q} {d : O.Data}
    (hs : ∀ tr, (s.eval d tr).2.2 = d) (hk : ∀ a tr, ((k a).eval d tr).2.2 = d)
    (tr : OracleTranscript (p.append fun _ => q)) : ((s.bind k).eval d tr).2.2 = d := by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  dsimp only
  rw [hs]
  exact hk _ _

/-- **The `output` line of a block** with the output claims `z`: it sends nothing, draws nothing,
checks nothing and keeps the committed data. It is what the line `output z, oracles o` of a
`protocol` block denotes. -/
abbrev outputLine (z : A) : Choreo .oracle (.base O) O Unit Unit A OracleProtocolSpec.done :=
  Choreo.finish (m := .oracle) (Q := Unit)
    (OracleMap.weaken (c₀ := .base O) (c := .base O) (OracleMap.id O)) (pure z)

/-- **The `output` line of a block is sound.** It makes no check and draws no challenge, so it
ends with a true output only from a true state. -/
theorem soundAt_output {z : A} {d : O.Data} {state : Prop} {post : A → O.Data → Prop}
    {err : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞} (h : post z d → state) :
    SoundAt (outputLine z) d state post err := by
  by_cases held : state
  · exact SoundAt.of_holds held
  · exact SoundAt.impossible fun _ out => held (h out)

/-- **The `output` line of a block is complete** when its output satisfies `post`. -/
theorem completeAt_output {z : A} {d : O.Data} {post : A → O.Data → Prop} (h : post z d) :
    CompleteAt (outputLine (O := O) z) d post := by
  intro obs hobs
  rw [Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, h⟩

/-- **Soundness at one input survives a lift.** Soundness of the script `s` at the projected
claims `L.proj x` gives soundness of the lifted script at `x`, for any output test `post'` whose
truth at a lifted output gives `post` at the inner output. -/
theorem soundAt_liftContext {In Out X Y : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo.OracleScript In O Out O p Unit Unit}
    {L : Choreo.ContextLift X In Y Out O O Unit Unit Unit Unit} {x : X} {d : O.Data}
    {state : Prop} {post : Out → O.Data → Prop} {post' : Y → O.Data → Prop}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : SoundAt (s (L.proj x)) ((L.oracles x).f d) state post ε)
    (finish : ∀ y e, post' (L.lift x y) e → post y e) :
    SoundAt (Choreo.liftContext s L x) d state post' ε := by
  obtain ⟨tree⟩ := h
  refine ⟨tree.weaken id fun tr accept => ?_⟩
  rw [Choreo.eval_liftContext] at accept
  exact ⟨accept.1, finish _ _ accept.2⟩

/-! ## The errors of a block -/

/-- **The errors of a block** that runs the stage `s` and then the rest of the block, whose
errors are `rest`: each challenge is charged by the part that draws it. -/
def Stage.errThen (s : Stage O In Out) (rest : ChallengeNode oracleRoles q → ℝ≥0∞) :
    ChallengeNode oracleRoles (s.spec.append fun _ => q) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles s.spec (fun _ => q) s.err fun _ => rest

/-- **The errors along a block add up.** Along every path, the errors of `s` followed by a rest
whose errors sum to at most `bound` sum to at most `s.errBound + bound`. -/
theorem Stage.Cert.sum_errThen_le {s : Stage O In Out} (c : s.Cert)
    {rest : ChallengeNode oracleRoles q → ℝ≥0∞} {bound : ℝ≥0∞}
    (h : ∀ path, ∑ x ∈ challengeNodesOn oracleRoles q path, rest x ≤ bound) (path) :
    ∑ x ∈ challengeNodesOn oracleRoles (s.spec.append fun _ => q) path, s.errThen rest x ≤
      s.errBound + bound :=
  (sum_challengeNodesOn_combineDraw _ _ _ _ path).le.trans (add_le_add (c.bound _) (h _))

/-- **The messages and challenges of a last stage**, followed by the block's `output` line, which
adds none. -/
abbrev Stage.specThenOutput (s : Stage O In Out) : OracleProtocolSpec :=
  s.spec.append fun _ => OracleProtocolSpec.done

/-- **The errors of a last stage** followed by the block's `output` line, which charges nothing. -/
def Stage.errThenOutput (s : Stage O In Out) : ChallengeNode oracleRoles s.specThenOutput → ℝ≥0∞ :=
  s.errThen fun _ => 0

/-- **The errors along a last stage and the `output` line** sum to at most the stage's bound. -/
theorem Stage.Cert.sum_errThenOutput_le {s : Stage O In Out} (c : s.Cert) (path) :
    ∑ x ∈ challengeNodesOn oracleRoles s.specThenOutput path, s.errThenOutput x ≤ s.errBound :=
  (c.sum_errThen_le (bound := 0) (fun _ => by simp) path).trans_eq (add_zero _)

end BinaryJoltQed.Piop.Stages
