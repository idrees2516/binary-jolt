import BinaryJoltQed.Piop.CubicCodec
import BinaryJoltQed.Piop.Hosted.Proofs.Codec
import BinaryJoltQed.Piop.Hosted.Proofs.Loop
import BinaryJoltQed.Piop.Memory.Read.Proofs.Certificate

/-!
# Sum-check rounds with a codec and a degree for each round

A Sum-check loop runs one round per variable. Each round has its own message codec and its own
degree bound $d$. A false claim survives the round's challenge with probability at most $d/q$,
where $q$ is the field size. This needs two facts: the honest round polynomial has degree at
most $d$, and every message decodes to a polynomial of degree at most $d$.

The memory read batch uses this loop in two ways. Without pair reads every round has the cubic
codec. With pair reads the rounds follow a degree schedule (`Hosted.scheduledCodec`).

Rounds are indexed as in ArkLib's loops, by the number `k` of variables left after the round.

## Main definitions

* `RoundCodec`: the three laws one round needs from its codec.
* `codecLoop`, `codecLoopError`: the loop with a codec per round and its error.
* `LoopInvariant`, `loopState`: what the loop keeps from round to round.

## Main statements

* `cubicCodec_roundCodec`, `scheduledCodec_roundCodec`: both codecs satisfy the laws.
* `codecRound_certificate`: one round carries the claim and a side condition.
* `codecLoop_certificate`: the loop does, at the error $d/q$ of each round.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive Interaction Sumcheck
open BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open OracleComp
open scoped ENNReal NNReal

open Sumcheck.Impl.Representation (Message evaluate)

attribute [local instance] fieldComparison lawfulFieldComparison

/-- **The laws one Sum-check round needs from its message codec**, on the Boolean grid
$\{0, 1\}$, for a round of degree at most `degree`. The verifier's sum check always passes on a
decoded message, so a false claim must hide in the decoded polynomial itself. -/
structure RoundCodec {bound : ℕ} (codec : Codec F128 bound) (degree : ℕ) : Prop where
  /-- Every message decodes to a polynomial whose grid sum is the claim. -/
  determines : codec.Determines (Rule.grid (![0, 1] : Fin 2 → F128))
  /-- Every message decodes to a polynomial of degree at most `degree`. -/
  decoded : ∀ t msg, (codec.decode (Rule.grid (![0, 1] : Fin 2 → F128)) t msg).val.degree ≤
    (degree : WithBot ℕ)
  /-- The honest message of a polynomial of degree at most `degree` decodes back to it. -/
  recovers : ∀ g : Message F128 bound, g.val.degree ≤ (degree : WithBot ℕ) →
    codec.decode (Rule.grid (![0, 1] : Fin 2 → F128))
      ((Rule.grid (![0, 1] : Fin 2 → F128)).apply g) (codec.encode g) = g

/-- **The cubic codec satisfies the round laws at degree three.** It sends the round polynomial
without its linear coefficient. -/
theorem cubicCodec_roundCodec : RoundCodec cubicCodec 3 where
  determines := (Codec.omitCoeff_determines_iff _ _).mpr
    (Rule.coeffWeight_boolean_of_ne_zero one_ne_zero)
  decoded t msg := (cubicCodec.decode (Rule.grid (![0, 1] : Fin 2 → F128)) t msg).property
  recovers g _ := (Codec.omitCoeff_lawful_iff _ _).mpr
    (Rule.coeffWeight_boolean_of_ne_zero one_ne_zero) g

/-- **The codec of a round of degree $d$ satisfies the round laws at degree $d$**, inside a
summand of degree bound `bound`. The premises $1 \le d \le$ `bound` make the omitted coefficient
the linear one. -/
theorem scheduledCodec_roundCodec (bound d : ℕ) (positive : 1 ≤ d) (fits : d ≤ bound) :
    RoundCodec (Hosted.scheduledCodec bound d) d where
  determines t msg := by
    have linear : (1 : Fin (bound + 1)) ≠ 0 := by
      rw [Ne, Fin.one_eq_zero_iff]
      omega
    exact (Codec.omitCoeff_determines_iff _ _).mpr
      (Rule.coeffWeight_boolean_of_ne_zero linear) t _
  decoded := Hosted.decodedDegree bound d positive fits
  recovers := Hosted.codecRecovers.1 bound d positive fits

/-- **The Sum-check loop with a codec for each round**: round `k`, with `k` variables left after
it, is ArkLib's round `Summand.roundWith` with the codec `codec k`. -/
abbrev codecLoop {bound : ℕ} (S : Summand F128 bound) (codec : ℕ → Codec F128 bound) (n : ℕ) :
    Choreo.OracleScript (F128 × S.Stmt n) (S.Oracle n) (F128 × S.Stmt 0) (S.Oracle 0)
      (Choreo.repeatDownProtocolSpec (fun k => (codec k).roundProtocolSpec) n
        OracleProtocolSpec.done) Unit Unit :=
  Choreo.repeatDown (T := fun k => F128 × S.Stmt k) (B := S.Oracle) (W := fun _ => Unit)
    (p := fun k => (codec k).roundProtocolSpec) n
    (fun k => S.roundWith ![0, 1] (codec k) k Unit) (S.sumcheckWith ![0, 1] (codec 0) 0 Unit)

/-- **The round-by-round error of `codecLoop`**: $d/q$ at the challenge of a round of degree
$d$, where $d$ = `degree k` for the round with `k` variables left after it. -/
abbrev codecLoopError {bound : ℕ} (codec : ℕ → Codec F128 bound) (degree : ℕ → ℕ) (n : ℕ) :
    ChallengeNode oracleRoles (Choreo.repeatDownProtocolSpec (fun k => (codec k).roundProtocolSpec)
      n OracleProtocolSpec.done) → ℝ≥0∞ :=
  Choreo.repeatDownNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done
    (fun k _ => ((((degree k : ℕ) : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) fun _ => 0

/-- A set of at most $d$ exceptional challenges has probability at most $d/q$. -/
theorem prob_le_of_ncard_le (d : ℕ) (p : F128 → Prop) (h : {x | p x}.ncard ≤ d) :
    Pr{let x ← $ᵗ F128}[p x] ≤ ((((d : ℕ) : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast,
    SampleableType.prEvent_uniformSample_le_div_iff]
  rw [Set.ncard_eq_toFinset_card] at h
  simpa using h

section Loop

variable {bound : ℕ} (S : Summand F128 bound) (codec : ℕ → Codec F128 bound) (degree : ℕ → ℕ)
  (rounds : ℕ) (o : ∀ k, (S.Oracle k).Data) (H M : ∀ k, S.Stmt k → Prop)

/-- **What a loop of `rounds` rounds keeps from round to round.** The oracle data `o k` stay
fixed, a shape predicate `H` holds on every reachable statement, and a side condition `M` is
carried along.
* `codecs`: each round's codec satisfies the round laws at that round's degree;
* `honest`: on a reachable statement, the summand has degree at most the round's degree in the
  variable that the round binds;
* `exceptions`: a false side condition becomes true at no more challenges than the round's
  degree.
Only the rounds `k < rounds` need `codecs`, `honest` and `exceptions`: a schedule may give later
indices degree zero. -/
structure LoopInvariant : Prop where
  codecs : ∀ k, k < rounds → RoundCodec (codec k) (degree k)
  tables : ∀ k r, (S.fixOracle (k := k) r).f (o (k + 1)) = o k
  shape : ∀ k r x, H (k + 1) x → H k (S.fixStmt r x)
  honest : ∀ k, k < rounds → ∀ x, H (k + 1) x →
    (S.poly x (o (k + 1))).val.degreeOf 0 ≤ degree k
  keep : ∀ k r x, M (k + 1) x → M k (S.fixStmt r x)
  exceptions : ∀ k, k < rounds → ∀ x, ¬ M (k + 1) x → {r | M k (S.fixStmt r x)}.ncard ≤ degree k

/-- **The state the loop certifies** with `k` variables left: the claim holds, and so do the
shape predicate and the side condition. -/
def loopState (k : ℕ) (y : F128 × S.Stmt k) : Prop :=
  (y, o k) ∈ S.language ![0, 1] k ∧ H k y.2 ∧ M k y.2

/-- The prover-side invariant: the oracle data are `o k`, and the shape and side hold. -/
private def honestData (k : ℕ) (x : S.Stmt k) (data : (S.Oracle k).Data) (_ : Unit) : Prop :=
  data = o k ∧ H k x ∧ M k x

variable {S codec degree rounds o H M}

/-- The honest prover passes a round: its message decodes back to the round polynomial. -/
private theorem round_complete (laws : LoopInvariant S codec degree rounds o H M) (k : ℕ)
    (hk : k < rounds) :
    Choreo.PerfectlyComplete (S.roundWith ![0, 1] (codec k) k Unit)
      (S.relation ![0, 1] (honestData S o H M) (k + 1))
      (S.relation ![0, 1] (honestData S o H M) k) := by
  rintro ⟨⟨t, x⟩, data⟩ w ⟨hrel, hw⟩ obs hobs
  let D : Fin 2 → F128 := ![0, 1]
  have hsum : ∑ i, evaluate F128 bound (roundMessage bound D (S.poly x data)) (D i) = t :=
    (sum_evaluate_roundMessage bound D (S.poly x data)).trans hrel
  have hdeg : (roundMessage bound D (S.poly x data)).val.degree ≤ (degree k : WithBot ℕ) := by
    obtain ⟨rfl, shape, -⟩ := hw
    exact roundPolynomial_degree_le _ _ _ (laws.honest k hk x shape)
  have hdec : (codec k).decode (Rule.grid D) t
      ((codec k).encode (roundMessage bound D (S.poly x data))) =
        roundMessage bound D (S.poly x data) := by
    have h := (laws.codecs k hk).recovers _ hdeg
    rwa [Rule.apply_grid, hsum] at h
  simp only [Choreo.jointRun, Summand.roundWith, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨r, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  dsimp only [D] at hdec hsum
  simp only [hdec, hsum, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, ?_, ?_⟩
  · simp [Summand.language, sumcheckLang, S.poly_fixStmt_fixOracle,
      evaluate_roundMessage_eq_sum_fixFirstVar]
  · obtain ⟨rfl, shape, side⟩ := hw
    exact ⟨laws.tables k r, laws.shape k r x shape, laws.keep k r x side⟩

/-- A false sum and its decoded round polynomial agree on at most the round's degree of
challenges. -/
private theorem round_agreement (laws : LoopInvariant S codec degree rounds o H M) (k : ℕ)
    (hk : k < rounds) (t : F128)
    (x : S.Stmt (k + 1)) (hx : H (k + 1) x) (msg : (codec k).Msg)
    (bad : ((t, x), o (k + 1)) ∉ S.language ![0, 1] (k + 1)) :
    Pr{let r ← $ᵗ F128}[((evaluate F128 bound
        ((codec k).decode (Rule.grid ![0, 1]) t msg) r, S.fixStmt r x),
      (S.fixOracle r).f (o (k + 1))) ∈ S.language ![0, 1] k] ≤
        ((((degree k : ℕ) : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) := by
  let D : Fin 2 → F128 := ![0, 1]
  let g := (codec k).decode (Rule.grid D) t msg
  have hsum : ∑ i, evaluate F128 bound g (D i) = t := by
    rw [← Rule.apply_grid]
    exact (laws.codecs k hk).determines _ _
  let honest := roundMessage bound D (S.poly x (o (k + 1)))
  obtain ⟨a, ha⟩ : ∃ a, evaluate F128 bound honest (D a) ≠ evaluate F128 bound g (D a) := by
    by_contra! same
    exact bad ((sum_evaluate_roundMessage bound D _).symm.trans
      ((Finset.sum_congr rfl fun i _ => same i).trans hsum))
  have honestDegree : honest.val.degree ≤ (degree k : WithBot ℕ) :=
    roundPolynomial_degree_le _ _ _ (laws.honest k hk x hx)
  refine (prEvent_mono _ _ _ fun r hr => ?_).trans
    (Hosted.agreement_le honest g honestDegree ((laws.codecs k hk).decoded t msg) (D a) ha)
  unfold honest
  rw [evaluate_roundMessage_eq_sum_fixFirstVar, ← S.poly_fixStmt_fixOracle]
  exact hr

/-- **One round carries the claim, the shape and the side condition** at the error $d/q$ of
its degree $d$. A false claim survives only if the decoded and honest polynomials agree at the
challenge. A false side condition survives only at its exceptional challenges. -/
theorem codecRound_certificate (laws : LoopInvariant S codec degree rounds o H M)
    (k : ℕ) (hk : k < rounds) (t : F128) (x : S.Stmt (k + 1)) (hx : H (k + 1) x) :
    Certificate (S.roundWith ![0, 1] (codec k) k Unit (t, x)) (o (k + 1)) (o k)
      (loopState S o H M (k + 1) (t, x)) (loopState S o H M k)
      (fun _ => ((((degree k : ℕ) : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) := by
  constructor
  · rintro ⟨_, r, ⟨⟩⟩
    exact laws.tables k r
  · intro hp obs hobs
    obtain ⟨ok, valid, same, shape, side⟩ :=
      round_complete laws k hk ((t, x), o (k + 1)) () ⟨hp.1, rfl, hp.2⟩ obs hobs
    refine ⟨ok, same, ?_, shape, side⟩
    rw [← same]
    exact valid
  · refine ⟨.messageKeep fun msg => ?_⟩
    let g := (codec k).decode (Rule.grid ![0, 1]) t msg
    let next := fun r => loopState S o H M k (evaluate F128 bound g r, S.fixStmt r x)
    refine .oracleChallenge next (fun bad => ?_) fun _ => .done fun hn h => hn h.2
    by_cases side : M (k + 1) x
    · have hbad := round_agreement laws k hk t x hx msg (fun valid => bad ⟨valid, hx, side⟩)
      refine (prEvent_mono _ _ _ fun r hr => ?_).trans hbad
      rw [laws.tables]
      exact hr.1
    · exact (prEvent_mono _ _ _ fun _ h => h.2.2).trans
        (prob_le_of_ncard_le _ _ (laws.exceptions k hk x side))

/-- **The loop carries the claim and the side condition to the last statement**, at the error
$d/q$ of each round's degree $d$. The terminal test `Q` must agree with the loop state on every
reachable final statement. -/
theorem codecLoop_certificate (laws : LoopInvariant S codec degree rounds o H M)
    (Q : F128 × S.Stmt 0 → Prop) (terminal : ∀ y, H 0 y.2 → (loopState S o H M 0 y ↔ Q y))
    (k : ℕ) (hk : k ≤ rounds) (y : F128 × S.Stmt k) (hy : H k y.2) :
    Certificate (codecLoop S codec k y) (o k) (o 0) (loopState S o H M k y) Q
      (codecLoopError codec degree k) := by
  induction k with
  | zero =>
    refine Certificate.finish rfl ?_
    erw [Choreo.VerifierComp.eval_pure]
    simpa using terminal y hy
  | succ k ih =>
    replace hk : k < rounds := hk
    rcases y with ⟨t, x⟩
    refine Certificate.bindWhere (k := codecLoop S codec k)
      (δ := codecLoopError codec degree k) (H := fun z => H k z.2)
      (codecRound_certificate laws k hk t x hy) ?_ (fun _ hz => hz.2.1) (ih (by omega))
    rintro ⟨_, r, ⟨⟩⟩
    exact laws.shape k r x hy

end Loop

end BinaryJoltQed.Piop.Memory.Read
