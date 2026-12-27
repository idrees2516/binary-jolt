import BinaryJoltQed.Piop.Stages.Stage
import BinaryJoltQed.Piop.Integer.Proofs.CompleteBind

/-!
# Stages that commit an oracle and may fail an honest run

A `Stage` keeps the committed data and is perfectly complete. Two parts of the integer extension
need more. Its prime prefix draws a prime by rejection sampling, so an honest run fails with a
small probability; and after the prefix the prover commits an auxiliary oracle, the nonterminal
partial sums of the exponent schedule, which the verifier reads in the middle of the protocol
(`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204`, `commit_stream`). An oracle stage
(`OStage O₁ O₂ In Out`) is a stage from the committed data `O₁` to the data `O₂` that may extend
it, with a completeness error.

Completeness and soundness of a commitment need different claims about the new oracle. An honest
run commits the honest value, and the stage after it is complete only from that value. A cheating
prover commits anything, and the stage after it must be sound from any committed value. An oracle
stage therefore carries two pairs of claims: `Pre` and `Post` for soundness, and `CompletePre` and
`CompletePost` for completeness. The commitment stage (`commitOracleStage`) leaves the committed
value free in `Post` and pins it to the honest value in `CompletePost`.

## Main definitions

* `CompleteErrAt`: completeness at one input with an error, as a bound on the probability that
  an honest run accepts with true output claims.
* `OStage`: a stage from the committed data `O₁` to `O₂`, with a map `keep` back to `O₁`, claims
  for soundness and for completeness, and errors for both.
* `OStage.Cert`: its certificate.
* `OStage.ofStage`: a stage as an oracle stage.
* `commitOracleStage`: the prover commits one oracle and the claims pass on unchanged.

## Main statements

* `CompleteAt.toErrAt`: perfect completeness is completeness with error zero.
* `CompleteErrAt.bind`: completeness errors add along a block.
* `OStage.Cert.completeness`, `OStage.Cert.rbrSoundness`: a certificate gives ArkLib's
  completeness and round-by-round soundness.
* `Stage.Cert.toOStage`: a certified stage is a certified oracle stage.
* `commitOracleStage_cert`: the commitment stage is certified with both errors zero.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open scoped ENNReal

variable {O M N O₁ O₂ : OracleBundle} {In Out A B : Type} {p q : OracleProtocolSpec}

/-- **Completeness at one input with error `ε`**: under uniform challenges, the honest run of `s`
on the committed table `d` accepts with output claims and data satisfying `post` with probability
at least `1 - ε`. With `ε = 0` it is implied by `CompleteAt` (`CompleteAt.toErrAt`). -/
def CompleteErrAt [Choreo.HasUniformChallenges p] (s : Choreo .oracle (.base O) M Unit Unit A p)
    (d : O.Data) (post : A → M.Data → Prop) (ε : ℝ≥0∞) : Prop :=
  1 - ε ≤ Integer.honestSuccess s (Choreo.uniformDraw p) () d true {z | post z.1.1 z.1.2}

/-- **A larger error or a weaker output test** keeps completeness at one input. -/
theorem CompleteErrAt.mono [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {post post' : A → M.Data → Prop}
    {ε ε' : ℝ≥0∞} (h : CompleteErrAt s d post ε) (hε : ε ≤ ε')
    (hpost : ∀ a e, post a e → post' a e) : CompleteErrAt s d post' ε' := by
  refine (tsub_le_tsub_left hε 1).trans (h.trans ?_)
  unfold Integer.honestSuccess
  exact prEvent_mono _ _ _ fun _ h => ⟨h.1, hpost _ _ h.2⟩

/-- **Perfect completeness is completeness with error zero**: if every honest run accepts with
output claims satisfying `post`, then it does so with probability one. -/
theorem CompleteAt.toErrAt [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {post : A → M.Data → Prop}
    (h : CompleteAt s d post) : CompleteErrAt s d post 0 := by
  have perfect : Choreo.PerfectlyComplete (fun _ : Unit => s) {z | z.1.2 = d}
      {z | post z.1.1 z.1.2} := by
    rintro ⟨⟨⟩, e⟩ ⟨⟩ (same : e = d) obs hobs
    subst same
    exact h obs hobs
  exact (Integer.complete_iff_honestSuccess _ (Choreo.uniformDraw p) _ _ 0).mp
    (perfect.completeness _) ((), d) () rfl

/-- In `ℝ≥0∞`, `1 - (a + b) ≤ (1 - b) * (1 - a)`: two errors that add bound the failure of both
steps. -/
private theorem one_sub_add_le_mul (a b : ℝ≥0∞) : 1 - (a + b) ≤ (1 - b) * (1 - a) := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ (1 - a) + a := le_tsub_add
    _ ≤ ((1 - b) + b) * (1 - a) + a :=
      add_le_add (le_mul_of_one_le_left zero_le le_tsub_add) le_rfl
    _ = (1 - b) * (1 - a) + b * (1 - a) + a := by rw [add_mul]
    _ ≤ (1 - b) * (1 - a) + b + a :=
      add_le_add (add_le_add le_rfl (mul_le_of_le_one_right zero_le tsub_le_self)) le_rfl
    _ = (1 - b) * (1 - a) + (a + b) := by rw [add_assoc, add_comm b a]

/-- **Completeness errors add along a block.** If the honest run of `s` succeeds into `mid` with
error `ε₁`, and from every output in `mid` the rest `k` succeeds with error `ε₂`, then `s` followed
by `k` succeeds with error `ε₁ + ε₂`. The rest may start from any oracle data `e` in `mid`, which
may extend the data `d` of `s`. -/
theorem CompleteErrAt.bind [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]
    {s : Choreo .oracle (.base O) M Unit Unit A p}
    {k : A → Choreo .oracle (.base M) N Unit Unit B q} {d : O.Data} {mid : A → M.Data → Prop}
    {post : B → N.Data → Prop} {ε₁ ε₂ : ℝ≥0∞} (hs : CompleteErrAt s d mid ε₁)
    (hk : ∀ a e, mid a e → CompleteErrAt (k a) e post ε₂) :
    CompleteErrAt (s.bind k) d post (ε₁ + ε₂) := by
  unfold CompleteErrAt
  rw [Choreo.uniformDraw_append]
  have tailOk : ∀ (x : A × M.Data) (w : Unit), (x, w) ∈ {z : (A × M.Data) × Unit |
      mid z.1.1 z.1.2} → 1 - ε₂ ≤ Integer.honestSuccess (k x.1) (Choreo.uniformDraw q) w x.2 true
        {z | post z.1.1 z.1.2} := fun x ⟨⟩ h => hk x.1 x.2 h
  exact (one_sub_add_le_mul ε₁ ε₂).trans ((mul_le_mul_right hs _).trans
    (Integer.success_le_bind ε₂ s (Choreo.uniformDraw q) tailOk (Choreo.uniformDraw p) () d true))

/-- **An oracle stage** from the committed data `O₁` to the data `O₂`, from input claims of type
`In` to output claims of type `Out`. The verifier and the honest prover run `script`. The output
data extends the input data, which `keep` recovers. `Pre` and `Post` are the claims of soundness.
At the commitment itself (`commitOracleStage`) `Post` says nothing of the new oracle, which a
cheating prover chooses; a stage that later checks the oracle may constrain it in `Post`, as
`Examples/CommitThenRead.lean` does. `CompletePre` and `CompletePost` are the claims of
completeness, which may say that a committed oracle holds its honest value. An honest run fails
with probability at most `cErrBound`; the verifier charges `err c` at each challenge `c`, and the
errors along any run sum to at most `errBound`. A `Stage` is the case `O₁ = O₂`, `keep = id`,
equal claims and `cErrBound = 0` (`OStage.ofStage`). -/
structure OStage (O₁ O₂ : OracleBundle) (In Out : Type) where
  /-- The messages and challenges of the stage, in order. -/
  spec : OracleProtocolSpec
  /-- Every challenge is drawn uniformly from its type. -/
  [uniform : Choreo.HasUniformChallenges spec]
  /-- The verifier and the honest prover. -/
  script : Choreo.OracleScript In O₁ Out O₂ spec Unit Unit
  /-- The input data inside the output data. -/
  keep : O₂.Data → O₁.Data
  /-- The input claims are true of the committed data, for soundness. -/
  Pre : In → O₁.Data → Prop
  /-- The output claims are true of the output data, for soundness. -/
  Post : Out → O₂.Data → Prop
  /-- The input claims from which an honest run succeeds. -/
  CompletePre : In → O₁.Data → Prop := Pre
  /-- The output claims in which an honest run ends. -/
  CompletePost : Out → O₂.Data → Prop := Post
  /-- A bound on the probability that the challenge drawn at node `c` turns false claims
  true. -/
  err : ChallengeNode oracleRoles spec → ℝ≥0∞
  /-- A bound on the total soundness error along any run. -/
  errBound : ℝ≥0∞
  /-- A bound on the probability that an honest run fails. -/
  cErrBound : ℝ≥0∞ := 0

attribute [instance] OStage.uniform

/-- **The certificate of an oracle stage.** Every run extends the committed data it was given:
`keep` of the output data is the input data. From input claims in `CompletePre` at `d`, an honest
run accepts with output claims in `CompletePost`, on output data that extends `d`, with
probability at least `1 - cErrBound`. At every input, from false `Pre`, an accepting run ends with
true `Post` only through a challenge `c` that turns the claims true, which has probability at most
`err c`. Along every run the errors sum to at most `errBound`. -/
structure OStage.Cert (s : OStage O₁ O₂ In Out) : Prop where
  /-- Every run, accepting or not, extends the committed data it was given. -/
  keeps : ∀ x d tr, s.keep ((s.script x).eval d tr).2.2 = d
  /-- From true completeness claims, an honest run succeeds except with probability
  `cErrBound`. -/
  complete : ∀ x d, s.CompletePre x d →
    CompleteErrAt (s.script x) d (fun y e => s.keep e = d ∧ s.CompletePost y e) s.cErrBound
  /-- From false input claims, the verifier accepts true output claims only after a bad
  challenge. -/
  sound : ∀ x d, SoundAt (s.script x) d (s.Pre x d) s.Post s.err
  /-- Along every path of the protocol, the errors of the challenges sum to at most
  `errBound`. -/
  bound : ∀ path, ∑ c ∈ challengeNodesOn oracleRoles s.spec path, s.err c ≤ s.errBound

/-- **A certified oracle stage is complete** in ArkLib's sense, from `CompletePre` to
`CompletePost`, with error `cErrBound` under uniform challenges. -/
theorem OStage.Cert.completeness {s : OStage O₁ O₂ In Out} (c : s.Cert) :
    (Choreo.oracleReduction s.script).completeness
      (.ofStateless ⟨Choreo.uniformDraw s.spec⟩)
      {z | s.CompletePre z.1.1 z.1.2} {z | s.CompletePost z.1.1 z.1.2} s.cErrBound := by
  refine (Integer.complete_iff_honestSuccess _ _ _ _ _).mpr ?_
  rintro ⟨x, d⟩ ⟨⟩ pre
  exact (c.complete x d pre).mono le_rfl fun _ _ h => h.2

/-- **A certified oracle stage is round-by-round sound** in ArkLib's sense, from `Pre` to `Post`,
with the error `err`. -/
theorem OStage.Cert.rbrSoundness {s : OStage O₁ O₂ In Out} (c : s.Cert) :
    (Choreo.oracleVerifier s.script).rbrSoundness {z | s.Pre z.1 z.2} {z | s.Post z.1 z.2}
      s.err :=
  SoundAt.sound c.sound

/-- **A stage as an oracle stage**: the same script and claims, the data kept by `id`, the same
claims for completeness and soundness, and no completeness error. -/
def OStage.ofStage (s : Stage O In Out) : OStage O O In Out where
  spec := s.spec
  script := s.script
  keep := id
  Pre := s.Pre
  Post := s.Post
  err := s.err
  errBound := s.errBound

/-- **A certified stage is a certified oracle stage.** -/
theorem Stage.Cert.toOStage {s : Stage O In Out} (c : s.Cert) : (OStage.ofStage s).Cert where
  keeps := c.keeps
  complete _ _ pre := (CompleteAt.toErrAt (c.completeAt pre)).mono le_rfl fun _ _ h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, h⟩
  sound := c.soundAt
  bound := c.bound

/-- **The commitment of one oracle.** The prover sends the oracle `honest x d : X`, read through
the interface `I`, and the stage passes its input claims `x` on unchanged; the output data is the
input data with the new oracle beside it. The verifier draws nothing and checks nothing. For
soundness the output claims are `Pre` of the input data, whatever oracle was committed. For
completeness they are `CompletePre` of the input data and the fact that the committed oracle is
the honest one. In Rust the verifier reads the auxiliary commitment of the integer extension in
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204` (`commit_stream`) and binds it to the
transcript in `check_commitment` (lines 223-236). -/
def commitOracleStage (X : Type) (I : OracleInterface X) (honest : In → O.Data → X)
    (Pre CompletePre : In → O.Data → Prop) : OStage O (O.sum (OracleBundle.of X I)) In In where
  spec := OracleProtocolSpec.oracle X I OracleProtocolSpec.done
  script x := .sendOracle X I (fun _ d => pure (honest x d, ())) fun _ =>
    .finish (OracleMap.id _) (.pure x)
  keep := Prod.fst
  Pre := Pre
  Post y e := Pre y e.1
  CompletePre := CompletePre
  CompletePost y e := CompletePre y e.1 ∧ e.2 = honest y e.1
  err _ := 0
  errBound := 0

/-- The honest run of the commitment accepts and outputs the input claims beside the honest
oracle. -/
private theorem commit_completeAt (X : Type) (I : OracleInterface X) (h : O.Data → X) (x : In)
    (d : O.Data) :
    CompleteAt (.sendOracle X I (fun _ d => pure (h d, ())) fun _ =>
        .finish (OracleMap.id _) (.pure x) :
          Choreo .oracle (.base O) (O.sum (OracleBundle.of X I)) Unit Unit In
            (OracleProtocolSpec.oracle X I OracleProtocolSpec.done)) d
      fun y e => y = x ∧ e = (d, h d) := by
  intro obs hobs
  simp only [Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_finish, Choreo.liftUnif_pure,
    pure_bind, simulateQ_pure, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, rfl, rfl⟩

/-- **The commitment of one oracle is certified** with soundness and completeness errors zero.
It commits nothing the verifier checks, so from false input claims no run ends with true output
claims, and the honest run commits the honest oracle. -/
theorem commitOracleStage_cert (X : Type) (I : OracleInterface X) (honest : In → O.Data → X)
    (Pre CompletePre : In → O.Data → Prop) :
    (commitOracleStage X I honest Pre CompletePre).Cert where
  keeps _ _ := fun ⟨_, ⟨⟩⟩ => rfl
  complete x d pre := (CompleteAt.toErrAt
      (s := (commitOracleStage X I honest Pre CompletePre).script x)
      (commit_completeAt X I (honest x) x d)).mono le_rfl fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, pre, rfl⟩
  sound x d := by
    by_cases held : Pre x d
    · exact SoundAt.of_holds held
    · exact SoundAt.impossible fun ⟨_, ⟨⟩⟩ h => held h
  bound _ := by simp [commitOracleStage]

end BinaryJoltQed.Piop.Stages
