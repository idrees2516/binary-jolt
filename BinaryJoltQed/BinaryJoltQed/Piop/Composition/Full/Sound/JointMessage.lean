import BinaryJoltQed.Piop.Composition.Full.Sound.FirstMessage

/-!
# The honest run across a larger first message

`Full/Sound/FirstMessage.lean` moves knowledge soundness from a script that sends the message `M`
and then runs `rem` to a script that sends a larger message `M'` and then runs `rem` through the
projection `π : M' → M`. This file does the same for the honest run, which completeness reads.

Both scripts start with `Choreo.attachWitness`: the prover sends its witness as the first
message, with no challenge before it. The joint run (`Choreo.jointRun`) of such a script is the
joint run of the rest on the input data and the message, with the message put in front of the
transcript (`jointRun_attachWitness_bind`). When the rest after `M'` is `rem` read through an
oracle map that answers from the projected message (`hm`), the two rests are the same joint run.
The outcomes then differ only in the first message of the transcript. Completeness reads the
verdict and the prover's output, never the transcript, so with draws that agree in distribution
after the message the two runs have the same chance of an honest outcome
(`evalDistEq_jointRun_firstMessage`, `honestMass_eq_of_evalDistEq`).

These are statements about ArkLib's `Choreo` scripts, proved here over variables.

## Main results

* `jointRun_attachWitness_bind`: the joint run of a script that sends its witness first.
* `evalDistEq_jointRun_firstMessage`: the prover outputs and verdicts of the two honest runs are
  equal in distribution.
* `evalDistEq_uniformDraw_afterFirst`: uniform draws agree in distribution after the message.
* `honestMass_eq_of_evalDistEq`: runs whose prover outputs and verdicts agree in distribution have
  the same probability of an honest outcome.
* `decisionOn_firstMessage`: the decision of the larger script is that of the smaller one on the
  transcript with the projected message.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Transport

open Interactive Interaction PFunctor FreeM OracleComp
open scoped ENNReal

variable {M M' : Type} {I : OracleInterface M} {I' : OracleInterface M'}
  {rest : OracleProtocolSpec} {In In' Out : OracleBundle} {StmtIn StmtIn' Q StmtOut : Type}

/-- **The joint run of a script that sends its witness first.** The prover sends `e` as an
oracle, and the script then runs `rem x` on the input data `d` and the message `e`. The joint run
is that of `rem x` at `(d, e)`, lifted below the message, with `e` in front of the transcript. -/
theorem jointRun_attachWitness_bind
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (x : StmtIn) (d : In.Data) (e : M) :
    Choreo.jointRun (fun y => (Choreo.attachWitness (In := In) I y).bind rem) x d e =
      (fun res => ⟨⟨e, res.1⟩, res.2⟩) <$>
        simulateQ (Choreo.liftChalOracle (I := I)) ((rem x).jointRunAux () (d, e) true) := by
  rw [map_eq_bind_pure_comp]
  simp only [Choreo.jointRun, Choreo.bind, Choreo.bindPath, Choreo.attachWitness,
    Choreo.withInputOracles, Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_verifierRun, Choreo.jointRunAux_mapBundle, Choreo.liftUnif_pure,
    simulateQ_pure, simulateQ_bind]
  rfl

/-- **The draws after the message.** Simulating a run lifted below the first message with the
draws of the whole protocol simulates it with those draws read after the message. -/
theorem simulateQ_draw_liftChalOracle (draw : Choreo.Draw (OracleProtocolSpec.oracle M I rest))
    {α : Type} (run : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    simulateQ (QueryImpl.id' unifSpec +
        (⟨draw⟩ : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest))
          ProbComp))
      (simulateQ (Choreo.liftChalOracle (I := I)) run) =
      simulateQ (QueryImpl.id' unifSpec +
        (⟨fun c => draw (afterFirst M I c)⟩ :
          QueryImpl (challengeSpec oracleRoles rest) ProbComp)) run := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  let impl := QueryImpl.id' unifSpec + (⟨draw⟩ :
    QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)) ProbComp)
  rintro (q | q)
  · exact simulateQ_spec_query impl (.inl q)
  · exact simulateQ_spec_query impl (.inr (afterFirst M I q))

/-- **The honest runs across a larger first message agree in distribution.** Let the smaller
script send `M` and run `rem`, and the larger one send `M'` and run `rem` at `f y` through `m`,
which answers from `dataMap` of the input data and `π` of the message (`hm`). Let the draws
`draw'` and `draw` agree in distribution after the message (`hdraw`). Then the prover's output and
the verdict of the larger run at `(x, d, e)` are equal in distribution to those of the smaller run
at `(f x, dataMap d, π e)`. -/
theorem evalDistEq_jointRun_firstMessage (π : M' → M)
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (f : StmtIn' → StmtIn)
    (m : OracleMap (In'.sum (OracleBundle.of M' I')) (In.sum (OracleBundle.of M I)))
    (dataMap : In'.Data → In.Data) (hm : ∀ d e, m.f (d, e) = (dataMap d, π e))
    (draw : Choreo.Draw (OracleProtocolSpec.oracle M I rest))
    (draw' : Choreo.Draw (OracleProtocolSpec.oracle M' I' rest))
    (hdraw : ∀ c, EvalDistEq (draw' (afterFirst M' I' c)) (draw (afterFirst M I c)))
    (x : StmtIn') (d : In'.Data) (e : M') :
    EvalDistEq
      ((fun o => o.2) <$> simulateQ (QueryImpl.id' unifSpec + (⟨draw'⟩ :
          QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M' I' rest)) ProbComp))
        (Choreo.jointRun (fun y => (Choreo.attachWitness (In := In') I' y).bind
          fun z => (rem (f z)).mapBundle (c' := .base _) m) x d e))
      ((fun o => o.2) <$> simulateQ (QueryImpl.id' unifSpec + (⟨draw⟩ :
          QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest)) ProbComp))
        (Choreo.jointRun (fun y => (Choreo.attachWitness (In := In) I y).bind rem)
          (f x) (dataMap d) (π e))) := by
  rw [jointRun_attachWitness_bind, jointRun_attachWitness_bind, Choreo.jointRunAux_mapBundle,
    hm, simulateQ_map, simulateQ_map, simulateQ_draw_liftChalOracle,
    simulateQ_draw_liftChalOracle, Functor.map_map, Functor.map_map]
  let _ : MeasurableSpace
      (Outcome oracleRoles rest (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data)) := ⊤
  refine EvalDistEq.map (EvalDistEq.of_evalDist_eq
    (evalDist_simulateQ_congr _ _ (fun q => ?_) _)) _
  rcases q with q | c
  · exact EvalDistEq.rfl
  · exact hdraw c

/-- **Uniform draws agree in distribution after the first message**, whatever evidence of uniform
challenges each protocol carries: both draw each challenge uniformly. -/
theorem evalDistEq_uniformDraw_afterFirst
    [u : Choreo.HasUniformChallenges (OracleProtocolSpec.oracle M I rest)]
    [u' : Choreo.HasUniformChallenges (OracleProtocolSpec.oracle M' I' rest)]
    (c : ChallengeNode oracleRoles rest) :
    EvalDistEq (Choreo.uniformDraw _ (afterFirst M' I' c))
      (Choreo.uniformDraw _ (afterFirst M I c)) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let _ : MeasurableSpace
      (challengeSpec oracleRoles (OracleProtocolSpec.oracle M' I' rest) (afterFirst M' I' c)) := ⊤
  let _ : MeasurableSpace
      (challengeSpec oracleRoles (OracleProtocolSpec.oracle M I rest) (afterFirst M I c)) := ⊤
  exact (u'.uniform.evalDist_draw (afterFirst M' I' c)).trans
    (u.uniform.evalDist_draw (afterFirst M I c)).symm

/-- **Runs whose prover outputs and verdicts agree in distribution are equally often honest.**
Completeness reads an outcome through `OutputJudgement.ofPair`: the verdict, the prover's output
statement and its output witness. So two runs, possibly of different protocols, whose prover
outputs and verdicts are equal in distribution under their draws have the same probability of an
honest outcome. -/
theorem honestMass_eq_of_evalDistEq {p p' : OracleProtocolSpec} {Output W : Type}
    {X : OracleComp (unifSpec + challengeSpec oracleRoles p)
      (Outcome oracleRoles p (fun _ => Output × W) Output)}
    {X' : OracleComp (unifSpec + challengeSpec oracleRoles p')
      (Outcome oracleRoles p' (fun _ => Output × W) Output)}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles p') ProbComp}
    (h : EvalDistEq ((fun o => o.2) <$> simulateQ (QueryImpl.id' unifSpec + draw) X)
      ((fun o => o.2) <$> simulateQ (QueryImpl.id' unifSpec + draw') X'))
    (rel : Set (Output × W))
    {_ : MeasurableSpace (Outcome oracleRoles p (fun _ => Output × W) Output)}
    [discrete : DiscreteMeasurableSpace (Outcome oracleRoles p (fun _ => Output × W) Output)]
    {_ : MeasurableSpace (Outcome oracleRoles p' (fun _ => Output × W) Output)}
    [discrete' : DiscreteMeasurableSpace (Outcome oracleRoles p' (fun _ => Output × W) Output)] :
    𝒟[(StatefulOracle.ofStateless draw).experiment X]
        {obs | OutputJudgement.ofPair.honest rel obs} =
      𝒟[(StatefulOracle.ofStateless draw').experiment X']
        {obs | OutputJudgement.ofPair.honest rel obs} := by
  rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
    experiment_ofStateless, experiment_ofStateless]
  let honest : (Output × W) × Option Output → Prop := fun z =>
    ∃ out, z.2 = some out ∧ z.1.1 = out ∧ (out, z.1.2) ∈ rel
  have lhs := prEvent_map (simulateQ (QueryImpl.id' unifSpec + draw) X) (fun o => o.2) honest
  have rhs := prEvent_map (simulateQ (QueryImpl.id' unifSpec + draw') X') (fun o => o.2) honest
  rw [prEvent_congr _ _ (fun o => honest o.2) fun _ => OutputJudgement.ofPair_honest_iff,
    prEvent_congr _ (fun obs => OutputJudgement.ofPair.honest rel obs) (fun o => honest o.2)
      fun _ => OutputJudgement.ofPair_honest_iff]
  exact (lhs.symm.trans (h honest)).trans rhs

/-- **The decision across a larger first message.** The decision of the script that sends `M'`
and runs `rem` at `f y` through `m` is the decision of the script that sends `M` and runs `rem`,
at the mapped statement and input data, on the transcript with the message projected by `π`. -/
theorem decisionOn_firstMessage (π : M' → M)
    (rem : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of M I))) Out Unit Q StmtOut rest)
    (f : StmtIn' → StmtIn)
    (m : OracleMap (In'.sum (OracleBundle.of M' I')) (In.sum (OracleBundle.of M I)))
    (dataMap : In'.Data → In.Data) (hm : ∀ d e, m.f (d, e) = (dataMap d, π e))
    (x : StmtIn') (d : In'.Data) (tr : OracleTranscript (OracleProtocolSpec.oracle M' I' rest)) :
    (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M' I' rest) fun y =>
        (Choreo.attachWitness (In := In') I' y).bind
          fun z => (rem (f z)).mapBundle (c' := .base _) m).decisionOn (x, d) tr =
      (Choreo.oracleVerifier (p := OracleProtocolSpec.oracle M I rest) fun y =>
        (Choreo.attachWitness (In := In) I y).bind rem).decisionOn (f x, dataMap d)
          (firstTranscript π tr) := by
  rw [Choreo.oracleVerifier_decisionOn_eq, Choreo.oracleVerifier_decisionOn_eq,
    eval_firstMessage π rem f m dataMap hm]

end BinaryJoltQed.Piop.Composition.Full.Transport
