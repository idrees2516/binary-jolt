import BinaryJoltQed.Piop.Memory.Read.Proofs.Batching
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.OutputDraw

/-!
# The comparison phases of the memory read batch with pair reads

The comparison phases of the pair batch are those of the batch without pair reads. Only the last
draw changes: it holds the six register coefficients instead of three. Each comparison draw
restricts the folded port reads to the current point, at the error of `phasesError`. The last
draw tests the six register claims at error $1/q$.

## Main definitions

* `pairBeforeProtection`: the obligations before the protection draw.

## Main statements

* `pairComparison_certificate`: the comparison phases carry the obligations and end with the
  six-coefficient register test.
* `pairComparisons_step`: the same for the folded port reads of the batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive Interaction Matrix OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

section Phases

variable {config : ReadConfig} {oracle : OracleBundle} {plan : PortPlan}
  (hooks : PortHooks config oracle plan) (data : oracle.Data) (p : Fin 6 → F128)

/-- The comparison phases preserve the other obligations and end with the six-coefficient
register draw. -/
private theorem pairPhases_certificate {D : Type} (offset : ℕ) (shapes : List ComparisonShape)
    (P : Prop) (u v : PairRegisterValues) (f : D → PhasesOutcome shapes → F128)
    (form : ∀ d, PhaseForm hooks data p offset shapes (f d)) :
    letI := pairPhasesUniformChallenges shapes
    Certificate (pairPhasesProtocol oracle hooks.target p offset shapes ()) data data
      (P ∧ remainingTests hooks data p offset shapes f ∧ u = v)
      (fun out => P ∧ PhasesHonest hooks data p offset shapes (pairPhasesNative shapes out) ∧
        (∀ d, f d (pairPhasesNative shapes out) = 0) ∧
        pairDot (pairPhasesCoefficients shapes out) u =
          pairDot (pairPhasesCoefficients shapes out) v)
      (pairPhasesError shapes) := by
  induction shapes generalizing offset P with
  | nil =>
    refine Certificate.challenge (fun γ : PairCoefficients =>
      P ∧ (∀ d, f d γ.1 = 0) ∧ pairDot γ u = pairDot γ v) ?_ ?_ ?_
    · exact fun h γ => ⟨h.1, h.2.1 γ.1 trivial, congrArg (pairDot γ ·) h.2.2⟩
    · intro bad
      by_cases same : u = v
      · refine (prEvent_eq_zero_of_forall_not _ _ ?_).trans_le bot_le
        intro γ h
        exact bad ⟨h.1, fun out _ d => ((form d) out γ.1).trans (h.2.1 d), same⟩
      · exact (prEvent_mono _ _ _ fun _ h => h.2.2).trans (prob_pairDot_eq u v same)
    · intro γ
      refine Certificate.finish rfl ?_
      erw [Choreo.VerifierComp.eval_pure]
      simp [PhasesHonest, pairPhasesNative, pairPhasesCoefficients]
  | cons s rest ih =>
    let _ := pairPhasesUniformChallenges rest
    let target := fun x => hooks.target offset s x p data
    refine Certificate.challenge (fun x : ComparisonDraw s =>
      P ∧ remainingTests hooks data p (offset + 1) rest
        (fun d tail => f d ((x, target x), tail)) ∧ u = v) ?_
      (comparison_bound hooks data p offset s rest P u v f form) ?_
    · intro h x
      exact ⟨h.1, fun tail ht => h.2.1 ((x, target x), tail) ⟨rfl, ht⟩, h.2.2⟩
    · intro x
      refine Certificate.send (target x) rfl ?_
      intro z
      have suffix := ih (offset + 1) (P ∧ z = target x)
        (fun d tail => f d ((x, z), tail)) (fun d => (form d).2 (x, z))
      refine Certificate.bind (δ := fun _ => 0) (suffix.congr ?_ (fun _ => Iff.rfl)) ?_
      · by_cases hz : z = target x <;> simp [hz]
      · intro tail
        refine Certificate.finish rfl ?_
        erw [Choreo.VerifierComp.eval_pure]
        simp [PhasesHonest, pairPhasesNative, pairPhasesCoefficients, target, and_assoc]

/-- **The comparison phases of the pair batch carry their obligations.** Each comparison draw
restricts the gaps `f` to the honest outcomes seen so far. The last draw holds the six register
coefficients and tests the six values `u` against the six claims `v`. Without a comparison the
first draw already holds the coefficients, so the test `pairRegisterTest` passes through.

The premise `form` describes each gap at one comparison draw $(\rho, \beta)$. The earlier
outcomes and the later tail are fixed. The gap is then a constant plus the multilinear
extension at $\rho$ of the weighted values $\beta \cdot v_i$ (`PhaseForm`). With $\beta$ fixed it
has degree at most one in each coordinate of $\rho$. With $\rho$ fixed it is affine in $\beta$:
a constant plus a linear term. It need not be jointly affine in $(\rho, \beta)$. It may contain
products of a coordinate of $\rho$ and a coefficient of $\beta$, but a constant gap is also
allowed. These degree bounds give the error of each draw.

Rust has no comparison phase, and epoch 1 has no comparing family
(`Epoch1.portComparisons_toPortPlan`). Only the case without a comparison runs there. The cited
function joins the six register coefficients to the first draw in that case.
`crates/binary-jolt-verifier/src/grinding.rs::insert_read_phases` -/
theorem pairComparison_certificate (shapes : List ComparisonShape)
    (τ : PairOutputDraw config.logKRam shapes) (P : Prop) (u v : PairRegisterValues)
    {D : Type} (f : D → ComparisonOutcome shapes → F128)
    (form : ∀ d, ComparisonForm hooks data p shapes (f d)) :
    letI := pairComparisonsUniformChallenges shapes
    Certificate (pairComparisonsProtocol oracle hooks.target p shapes ()) data data
      (P ∧ (∀ out, ComparisonsHonest hooks data p shapes out → ∀ d, f d out = 0) ∧
        pairRegisterTest shapes τ u v)
      (fun out => P ∧ ComparisonsHonest hooks data p shapes (pairComparisonNative shapes out) ∧
        (∀ d, f d (pairComparisonNative shapes out) = 0) ∧
        pairDot (pairRegisterCoefficients shapes τ out) u =
          pairDot (pairRegisterCoefficients shapes τ out) v)
      (pairComparisonsError shapes) := by
  cases shapes with
  | nil =>
    refine Certificate.finish rfl ?_
    erw [Choreo.VerifierComp.eval_pure]
    simp only [ComparisonsHonest, pairRegisterTest, pairRegisterCoefficients,
      pairComparisonNative, true_implies]
    exact ⟨fun ⟨a, b, c⟩ => ⟨fun _ h => (nomatch h), a, trivial, fun d => b () d, c⟩,
      fun ⟨_, a, _, b, c⟩ => ⟨a, fun _ d => b d, c⟩⟩
  | cons s rest =>
    exact pairPhases_certificate hooks data p 0 (s :: rest) P u v f form

end Phases

variable (config : ReadConfig) {oracle : OracleBundle} {plan : PortPlan}
  (hooks : PortHooks config oracle plan) (bits : ReadBits config) (data : oracle.Data)
  (claims : ReadInput config) (memory : Fin (memoryReads plan) → F128)
  (u v : PairRegisterValues) (M : List F128 → Prop)

/-- **The obligations before the protection draw.** The RAM equation awaits the protection draw.
The six register claims passed the test with the coefficients `γ`, and the output residual
vanishes at the point `τ`. The comparison targets of the outcome `out` are honest. -/
def pairBeforeProtection (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (out : ComparisonOutcome (portComparisons plan)) : Prop :=
  ramPremise config hooks bits data claims memory out ∧
    (pairDot γ u = pairDot γ v ∧
      mleAt τ (portOutputResidual config hooks bits data claims.p) = 0) ∧
    (PortReadsDisjoint config hooks bits data ∧
      ComparisonsHonest hooks data claims.p _ out) ∧ M []

/-- The universal quantifier in the folded claim ranges over outcomes and protection draws. -/
private theorem folded_split :
    FoldedReadsHold config hooks bits data claims.p memory ↔
      ∀ out, ComparisonsHonest hooks data claims.p _ out →
        ∀ d, foldGap config hooks bits data claims.p memory out d = 0 := by
  simp only [FoldedReadsHold, Prod.forall, foldGap, sub_eq_zero]
  exact ⟨fun h out honest d => h out d honest, fun h out d honest => h out honest d⟩

/-- **The comparison phases of the pair batch as a certificate step.** They carry the
obligations after the first draw $\tau$ to those before the protection draw, at the outcome of
the phases. The folded port reads become claims at the honest comparison targets.
Rust has no comparison phase, and epoch 1 has no comparing family. The cited function places
only the register coefficients and the protection phase.
`crates/binary-jolt-verifier/src/grinding.rs::insert_read_phases` -/
theorem pairComparisons_step (τ : PairOutputDraw config.logKRam (portComparisons plan)) :
    letI := pairComparisonsUniformChallenges (portComparisons plan)
    Certificate (pairComparisonsProtocol oracle hooks.target claims.p (portComparisons plan) ())
      data data (pairAfterOutput config hooks bits data claims memory u v τ ∧ M [])
      (fun out => pairBeforeProtection config hooks bits data claims memory u v M
        (pairOutputPoint _ τ) (pairRegisterCoefficients _ τ out) (pairComparisonNative _ out))
      (pairComparisonsError (portComparisons plan)) := by
  let _ := pairComparisonsUniformChallenges (portComparisons plan)
  let fixed := (PortReadsDisjoint config hooks bits data ∧
      claims.ramReadValue = twoPartValue claims.p claims.r₃
        (portRamRead config hooks bits data) ∧
      ∀ k, combinedProtectionResidual config hooks bits data claims.p claims.r₃ k = 0) ∧
    mleAt (pairOutputPoint _ τ) (portOutputResidual config hooks bits data claims.p) = 0 ∧ M []
  refine (pairComparison_certificate hooks data claims.p _ τ fixed u v
    (fun d out => foldGap config hooks bits data claims.p memory out d)
    (foldGap_form config hooks bits data claims.p memory)).congr ?_ ?_
  · rw [pairAfterOutput, folded_split]
    exact ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨a, d, e⟩, b, c⟩,
      fun ⟨⟨a, d, e⟩, b, c⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩
  · intro out
    exact ⟨fun ⟨⟨⟨a, b, c⟩, d, e⟩, f, g, h⟩ => ⟨⟨b, g, c⟩, ⟨h, d⟩, ⟨a, f⟩, e⟩,
      fun ⟨⟨b, g, c⟩, ⟨h, d⟩, ⟨a, f⟩, e⟩ => ⟨⟨⟨a, b, c⟩, d, e⟩, f, g, h⟩⟩

end BinaryJoltQed.Piop.Memory.Read
