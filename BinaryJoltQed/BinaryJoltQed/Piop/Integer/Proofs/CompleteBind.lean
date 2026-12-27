import ArkLib.Interactive.Choreo.CompletenessError
import ArkLib.Interactive.Choreo.Draw

/-!
# Completeness of sequentially composed oracle scripts

The composition `Choreo.bind` runs a head script and then, on the head's output claim, a tail
script. Under uniform challenges the composition keeps the completeness error of either part
when the other part is perfectly complete. Completeness is read through the honest success
probability of one joint run: the probability that the verdict accepts the prover's output
claim and that the claim lies in the output relation.

## Main definitions

* `honestSuccess`: the honest success probability of a script under a challenge sampler.

## Main results

* `complete_iff_honestSuccess`: completeness is a lower bound on the honest success probability.
* `complete_bind_perfect`: a head with error `ε` and a perfectly complete tail.
* `perfect_bind_complete`: a perfectly complete head and a tail with error `ε`.
* `completeness_of_perfect`: error zero for every oracle gives any error for the uniform one.
* `honestSuccess_mapBundle`, `complete_mapBundle`: an oracle map keeps the success probability.
* `honestSuccess_cast_uniform`: a cast of the protocol spec keeps the uniform success probability.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction OracleComp
open scoped ENNReal

open Choreo PFunctor FreeM

/-- Private coins do not use the challenge handler. -/
private theorem simulate_coins {p : OracleProtocolSpec} (draw : Draw p) {α : Type}
    (coins : ProbComp α) :
    simulateQ (QueryImpl.id' unifSpec + (⟨draw⟩ : QueryImpl (challengeSpec oracleRoles p) ProbComp))
      (liftUnif (m := .oracle) (p := p) coins) = coins := by
  unfold liftUnif
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _), simulateQ_id']
  intro q
  simp only [liftUnifImpl, simulateQ_spec_query]
  rfl

/-- Simulating the lifted child run restricts the challenge handler to that child. -/
private theorem simulate_child {a : OraclePoly.A} {next : OraclePoly.B a → OracleProtocolSpec}
    (draw : Draw (.liftBind a next)) (b : OraclePoly.B a) {α : Type}
    (run : OracleComp (unifSpec + challengeSpec oracleRoles (next b)) α) :
    simulateQ (QueryImpl.id' unifSpec + (⟨draw⟩ :
      QueryImpl (challengeSpec oracleRoles (.liftBind a next)) ProbComp))
        (simulateQ (liftChalChild oracleRoles b) run) =
      simulateQ (QueryImpl.id' unifSpec + (⟨childDraw oracleRoles a next draw b⟩ :
        QueryImpl (challengeSpec oracleRoles (next b)) ProbComp)) run := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  let impl := QueryImpl.id' unifSpec + (⟨draw⟩ :
    QueryImpl (challengeSpec oracleRoles (.liftBind a next)) ProbComp)
  rintro (q | q)
  · exact simulateQ_spec_query impl (.inl q)
  · exact simulateQ_spec_query impl (.inr (ChallengeNode.child b q))

/-- A pointwise bound with a constant factor survives a common draw. -/
private theorem mul_prEvent_bind_le {α β γ : Type} (k : ℝ≥0∞) (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, k * Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y]) :
    k * Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact (MeasureTheory.lintegral_const_mul_le k _).trans (MeasureTheory.lintegral_mono h)

variable {Mid Out : OracleBundle} {Q R B C : Type} {t : OracleProtocolSpec}

/-- **Honest success probability.** The probability, over the prover's coins and the challenges
drawn by `draw`, that one joint run of `s` from prover state `w`, oracle data `d` and incoming
verdict `ok` ends with a verdict that accepts the prover's output claim, and that the claim with
the prover's final state lies in `rel`. -/
noncomputable def honestSuccess {c : OracleScope} {P : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle c Mid P Q B p) (draw : Draw p)
    (w : P) (d : c.bundle.Data) (ok : Bool) (rel : Set ((B × Mid.Data) × Q)) : ℝ≥0∞ :=
  Pr{let o ← simulateQ (QueryImpl.id' unifSpec + (⟨draw⟩ :
    QueryImpl (challengeSpec oracleRoles p) ProbComp)) (s.jointRunAux w d ok)}[
      o.2.2 = some o.2.1.1 ∧ o.2.1 ∈ rel]

/-- The induction statement for the oracle-mode constructors of a head script: when the tail
succeeds with probability at least `1 - ε` on every claim in `mid`, the composition succeeds with
probability at least `1 - ε` times the head's success probability. -/
private def KeepsSuccess (ε : ℝ≥0∞) :
    {mode : Mode} → {c : OracleScope} → {Mid : OracleBundle} → {P Q B : Type} →
    {p : mode.Tree} → Choreo mode c Mid P Q B p → Prop
  | .plain, _, _, _, _, _, _, _ => True
  | .oracle, c, Mid, P, Q, B, p, s =>
    ∀ {mid : Set ((B × Mid.Data) × Q)} {out : Set ((C × Out.Data) × R)}
      {tail : B → Choreo .oracle (.base Mid) Out Q R C t} (suffix : Draw t),
      (∀ x q, (x, q) ∈ mid → 1 - ε ≤ honestSuccess (tail x.1) suffix q x.2 true out) →
      ∀ (draw : Draw p) (w : P) (d : c.bundle.Data) (ok : Bool),
      (1 - ε) * honestSuccess s draw w d ok mid ≤ honestSuccess (s.bind tail)
        (combineDraw oracleRoles p (fun _ => t) draw fun _ => suffix) w d ok out

/-- A tail with error `ε` keeps the factor `1 - ε` after every head step: if every
intermediate output passes the tail with probability at least `1 - ε`, the success
probability of the bound script is at least `1 - ε` times that of the head. -/
theorem success_le_bind (ε : ℝ≥0∞) :
    {mode : Mode} → {c : OracleScope} → {Mid : OracleBundle} → {P Q B : Type} →
    {p : mode.Tree} → (s : Choreo mode c Mid P Q B p) →
      KeepsSuccess (Out := Out) (C := C) (R := R) (t := t) ε s
  | .plain, _, _, _, _, _, _, _ => trivial
  | .oracle, _, _, _, _, _, _, .finish f decision => by
    intro suffix tailOk draw w d ok
    classical
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_finish,
      jointRunAux_verifierRun, jointRunAux_mapBundle, simulateQ_pure, prEvent_pure]
    cases (ok && (decision.eval d).1.all VerifierCheck.holds)
    · simp
    simp only [↓reduceIte, eq_self, true_and]
    split_ifs with honest
    · rw [mul_one]
      exact tailOk _ w honest
    · rw [mul_zero]
      exact bot_le
  | .oracle, _, _, _, _, _, _, .send X msg k => by
    intro suffix tailOk draw w d ok
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_send, simulateQ_bind,
      simulate_coins, simulateQ_pure]
    refine mul_prEvent_bind_le _ _ _ _ _ _ fun ⟨x, w'⟩ => ?_
    simp only [LawfulMonad.bind_pure_comp, prEvent_map, liftChalMessage, simulate_child]
    erw [simulate_child]
    exact success_le_bind ε (k x) suffix tailOk (childDraw oracleRoles (.message X) _ draw x)
      w' d ok
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k => by
    intro suffix tailOk draw w d ok
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_sendOracle,
      simulateQ_bind, simulate_coins, simulateQ_pure]
    refine mul_prEvent_bind_le _ _ _ _ _ _ fun ⟨x, w'⟩ => ?_
    simp only [LawfulMonad.bind_pure_comp, prEvent_map, liftChalOracle, simulate_child]
    erw [simulate_child]
    exact success_le_bind ε (k (OracleMap.snd c.bundle (OracleBundle.of X I))) suffix tailOk
      (childDraw oracleRoles (.oracle X I) _ draw ()) w' (d, x) ok
  | .oracle, _, _, _, _, _, _, .challenge X k => by
    intro suffix tailOk draw w d ok
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_challenge]
    erw [simulateQ_bind, simulateQ_bind]
    simp only [drawRootChal, rootDraw, simulateQ_pure, simulateQ_bind]
    erw [simulateQ_spec_query]
    refine mul_prEvent_bind_le _ _ _ _ _ _ fun x => ?_
    simp only [LawfulMonad.bind_pure_comp, prEvent_map, liftChalChallenge, simulate_child]
    erw [simulate_child]
    exact success_le_bind ε (k x) suffix tailOk (childDraw oracleRoles (.challenge X) _ draw ())
      w d ok
  | .oracle, _, _, _, _, _, _, .proverUpdate step k => by
    intro suffix tailOk draw w d ok
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_proverUpdate,
      simulateQ_bind, simulate_coins]
    exact mul_prEvent_bind_le _ _ _ _ _ _ fun w' =>
      success_le_bind ε k suffix tailOk draw w' d ok
  | .oracle, _, _, _, _, _, _, .verifierRun prog k => by
    intro suffix tailOk draw w d ok
    simp only [honestSuccess, Choreo.bind, Choreo.bindPath, jointRunAux_verifierRun]
    exact success_le_bind ε (k (prog.eval d).2) suffix tailOk draw w d _

/-- **Completeness as honest success.** The projected oracle reduction of `s`, with challenges
drawn by `draw`, is complete with error `err` from `input` to `mid` exactly when every input in
`input` has honest success probability at least `1 - err`. -/
theorem complete_iff_honestSuccess {In : OracleBundle} {A P : Type}
    {p : OracleProtocolSpec} (s : A → Choreo .oracle (.base In) Mid P Q B p)
    (draw : Draw p) (input : Set ((A × In.Data) × P)) (mid : Set ((B × Mid.Data) × Q))
    (err : ℝ≥0∞) :
    (oracleReduction s).completeness (.ofStateless ⟨draw⟩) input mid err ↔
      ∀ stmt w, (stmt, w) ∈ input →
        1 - err ≤ honestSuccess (s stmt.1) draw w stmt.2 true mid := by
  let : MeasurableSpace (Outcome oracleRoles p
    (fun _ => (B × Mid.Data) × Q) (B × Mid.Data)) := ⊤
  unfold OracleReduction.completeness Interactive.completeness
  refine forall_congr' fun stmt => forall_congr' fun w => forall_congr' fun _ => ?_
  dsimp only
  rw [oracleReduction_runOutcome_eq_jointRun, ← prEvent_eq_evalDist_of_discrete,
    experiment_ofStateless]
  unfold honestSuccess
  apply iff_of_eq
  apply congrArg (fun x : ℝ≥0∞ => 1 - err ≤ x)
  refine prEvent_congr _ _ _ fun obs => ?_
  exact OutputJudgement.ofPair_honest_iff.trans <| by simp

/-- **Head with error, perfect tail.** If the head `s` is complete with error `err` under uniform
challenges and every tail is perfectly complete from `mid` to `out`, then the composition is
complete with error `err` under the uniform challenges of the appended protocol. -/
theorem complete_bind_perfect {In : OracleBundle} {A P : Type}
    {p : OracleProtocolSpec} [HasUniformChallenges p] [HasUniformChallenges t]
    {s : A → Choreo .oracle (.base In) Mid P Q B p}
    {tail : B → Choreo .oracle (.base Mid) Out Q R C t}
    {input : Set ((A × In.Data) × P)} {mid : Set ((B × Mid.Data) × Q)}
    {out : Set ((C × Out.Data) × R)} {err : ℝ≥0∞}
    (first : (oracleReduction s).completeness (.ofStateless ⟨uniformDraw p⟩) input mid err)
    (last : PerfectlyComplete tail mid out) :
    (oracleReduction fun a => (s a).bind tail).completeness
      (.ofStateless ⟨uniformDraw (p.append fun _ => t)⟩) input out err := by
  rw [complete_iff_honestSuccess, uniformDraw_append]
  intro stmt w valid
  have tailOk := (complete_iff_honestSuccess tail (uniformDraw t) mid out 0).mp
    (last.completeness _)
  have step := success_le_bind 0 (s stmt.1) (uniformDraw t) tailOk (uniformDraw p) w stmt.2 true
  rw [tsub_zero, one_mul] at step
  exact ((complete_iff_honestSuccess ..).mp first stmt w valid).trans step

/-- **Perfect head, tail with error.** If the head `s` is complete with error zero under uniform
challenges (for example by `PerfectlyComplete.completeness`) and the tail is complete with error
`err` from `mid` to `out`, so on every claim the head can output, then the composition is
complete with error `err` under the uniform challenges of the appended protocol. -/
theorem perfect_bind_complete {In : OracleBundle} {A P : Type}
    {p : OracleProtocolSpec} [HasUniformChallenges p] [HasUniformChallenges t]
    {s : A → Choreo .oracle (.base In) Mid P Q B p}
    {tail : B → Choreo .oracle (.base Mid) Out Q R C t}
    {input : Set ((A × In.Data) × P)} {mid : Set ((B × Mid.Data) × Q)}
    {out : Set ((C × Out.Data) × R)} {err : ℝ≥0∞}
    (first : (oracleReduction s).completeness (.ofStateless ⟨uniformDraw p⟩) input mid 0)
    (last : (oracleReduction tail).completeness (.ofStateless ⟨uniformDraw t⟩) mid out err) :
    (oracleReduction fun a => (s a).bind tail).completeness
      (.ofStateless ⟨uniformDraw (p.append fun _ => t)⟩) input out err := by
  rw [complete_iff_honestSuccess, uniformDraw_append]
  intro stmt w valid
  have head := (complete_iff_honestSuccess ..).mp first stmt w valid
  rw [tsub_zero] at head
  calc 1 - err = (1 - err) * 1 := (mul_one _).symm
    _ ≤ (1 - err) * honestSuccess (s stmt.1) (uniformDraw p) w stmt.2 true mid :=
      mul_le_mul_right head _
    _ ≤ _ := success_le_bind err (s stmt.1) (uniformDraw t)
      ((complete_iff_honestSuccess ..).mp last) (uniformDraw p) w stmt.2 true

/-- **Error zero for every oracle.** An oracle reduction that is complete with error zero for every
stateful challenge oracle is complete, with any error `err`, for the uniform challenges. -/
theorem completeness_of_perfect {p : OracleProtocolSpec} [HasUniformChallenges p]
    {A P D W : Type} {I Out' : OracleBundle} {R' : OracleReduction p A I P D Out' W}
    {input : Set ((A × I.Data) × P)} {out : Set (OracleVerifier.Output D Out' × W)}
    (perfect : ∀ oracle, R'.completeness oracle input out 0) (err : ℝ≥0∞) :
    R'.completeness (.ofStateless ⟨uniformDraw p⟩) input out err :=
  OracleReduction.completeness_mono (perfect _) bot_le

/-- **Success along an oracle map.** Running `s.mapBundle m` on oracle data `d` succeeds with the
probability that `s` succeeds on `m.f d`. -/
theorem honestSuccess_mapBundle {c c' : OracleScope} {P : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle c Mid P Q B p) (m : OracleMap c'.bundle c.bundle) (draw : Draw p)
    (w : P) (d : c'.bundle.Data) (ok : Bool) (rel : Set ((B × Mid.Data) × Q)) :
    honestSuccess (s.mapBundle m) draw w d ok rel = honestSuccess s draw w (m.f d) ok rel := by
  unfold honestSuccess
  rw [jointRunAux_mapBundle]

/-- **Completeness along an oracle map.** If the reduction of `s` is complete with error `err`
under the sampler `draw`, the reduction of the scripts moved along `m` is complete with the same
error on the inputs whose oracle data `m` maps into `input`. -/
theorem complete_mapBundle {In In' : OracleBundle} {A P : Type} {p : OracleProtocolSpec}
    {s : A → Choreo .oracle (.base In) Mid P Q B p} (m : OracleMap In' In) {draw : Draw p}
    {input : Set ((A × In.Data) × P)} {mid : Set ((B × Mid.Data) × Q)} {err : ℝ≥0∞}
    (h : (oracleReduction s).completeness (.ofStateless ⟨draw⟩) input mid err) :
    (oracleReduction fun a => (s a).mapBundle (c' := .base In') m).completeness
      (.ofStateless ⟨draw⟩) {x | ((x.1.1, m.f x.1.2), x.2) ∈ input} mid err := by
  rw [complete_iff_honestSuccess] at h ⊢
  intro stmt w valid
  rw [honestSuccess_mapBundle]
  exact h (stmt.1, m.f stmt.2) w valid

/-- **Uniform success does not depend on the sampler instances.** Two uniform samplers of the
same protocol spec give every script the same success probability. -/
theorem honestSuccess_uniform {c : OracleScope} {P : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle c Mid P Q B p) (u v : UniformChallenges p)
    (w : P) (d : c.bundle.Data) (ok : Bool) (rel : Set ((B × Mid.Data) × Q)) :
    honestSuccess s u.draw w d ok rel = honestSuccess s v.draw w d ok rel := by
  let : MeasurableSpace (Outcome Mode.oracle.roles p (fun _ => (B × Mid.Data) × Q)
    (B × Mid.Data)) := ⊤
  unfold honestSuccess
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    evalDist_simulateQ_congr _ _ fun q => ?_]
  rcases q with q | q
  · exact EvalDistEq.rfl
  · let : MeasurableSpace (challengeSpec oracleRoles p q) := ⊤
    exact EvalDistEq.of_evalDist_eq ((u.evalDist_draw q).trans (v.evalDist_draw q).symm)

/-- **Success across a cast of the protocol spec.** A script cast from protocol spec `p` to an
equal spec `r` succeeds under `draw` with the probability that the original succeeds under the
cast sampler. -/
theorem honestSuccess_cast {c : OracleScope} {P : Type} {r p : OracleProtocolSpec} (eq : r = p)
    (h : Choreo .oracle c Mid P Q B p = Choreo .oracle c Mid P Q B r)
    (s : Choreo .oracle c Mid P Q B p) (draw : Draw r)
    (w : P) (d : c.bundle.Data) (ok : Bool) (rel : Set ((B × Mid.Data) × Q)) :
    honestSuccess (cast h s) draw w d ok rel =
      honestSuccess s (cast (congrArg Draw eq) draw) w d ok rel := by
  cases eq
  rfl

/-- **Uniform success across a cast of the protocol spec.** A script cast from protocol spec `p`
to an equal spec `r` succeeds under the uniform challenges of `r` with the probability that the
original succeeds under the uniform challenges of `p`. It is the probability form of the support
transport that the epoch-1 wire alignment uses. -/
theorem honestSuccess_cast_uniform {c : OracleScope} {P : Type} {r p : OracleProtocolSpec}
    [HasUniformChallenges r] [HasUniformChallenges p] (eq : r = p)
    (h : Choreo .oracle c Mid P Q B p = Choreo .oracle c Mid P Q B r)
    (s : Choreo .oracle c Mid P Q B p)
    (w : P) (d : c.bundle.Data) (ok : Bool) (rel : Set ((B × Mid.Data) × Q)) :
    honestSuccess (cast h s) (uniformDraw r) w d ok rel =
      honestSuccess s (uniformDraw p) w d ok rel := by
  cases eq
  exact honestSuccess_uniform s _ _ w d ok rel

end BinaryJoltQed.Piop.Integer
