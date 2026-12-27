import BinaryJoltQed.Piop.Memory.Read.Defs.Pair
import BinaryJoltQed.Piop.Memory.Read.Proofs.OutputDraw

/-!
# The first draw of the memory read batch with pair reads

With pair reads the register test has six coefficients: $\gamma$ for the three native reads and
$\gamma'$ for the three high reads. When no family compares, the first draw holds $\tau$ and all
six coefficients. A false register claim or a nonzero output residual then survives the draw
with probability at most $a/q$, as in the batch without pair reads.

## Main definitions

* `PairRegisterValues`, `pairDot`: the six register values and their combination.
* `pairRegisterValues`: the true values over the register state with pair writes.
* `pairRegisterTest`: the test of the first draw.
* `pairBeforeOutput`, `pairAfterOutput`: the obligations before and after the first draw.

## Main statements

* `prob_pairDot_eq`: six independent coefficients hide a discrepancy with probability at most
  $1/q$.
* `pairInputLanguage_iff`: the true input claims are the obligations before the first draw.
* `pairOutput_step`: the first draw as a step of the soundness certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive Matrix OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

/-- **The six register values of the pair batch**: the three native reads, then the three high
reads, in the order of the six coefficients. -/
abbrev PairRegisterValues : Type := (Fin 3 → F128) × (Fin 3 → F128)

/-- **The six coefficients applied to six register values**:
$\gamma \cdot u + \gamma' \cdot u'$. -/
def pairDot (γ : PairCoefficients) (u : PairRegisterValues) : F128 :=
  γ.1 ⬝ᵥ u.1 + γ.2 ⬝ᵥ u.2

/-- **Six independent coefficients hide a discrepancy with probability at most $1/q$.** If the
six true values differ from the six claims, then uniform coefficients give equal combinations
with probability at most one over the field size. -/
theorem prob_pairDot_eq (u v : PairRegisterValues) (h : u ≠ v) :
    Pr{let γ ← $ᵗ PairCoefficients}[pairDot γ u = pairDot γ v] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let w := u - v
  have bound := prob_affine_zero (V := PairCoefficients) (fun γ => pairDot γ w) ?_ ?_
  · refine (prEvent_mono _ _ _ fun γ same => ?_).trans bound
    simp only [w, pairDot, Prod.fst_sub, Prod.snd_sub, dotProduct_sub]
    simp only [pairDot] at same
    linear_combination same
  · intro x y t
    simp only [pairDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul]
    ring
  · intro all
    apply h
    have first (i : Fin 3) : w.1 i = 0 := by
      have := all (Pi.single i 1, 0)
      simpa only [pairDot, single_dotProduct, zero_dotProduct, one_mul, add_zero] using this
    have second (i : Fin 3) : w.2 i = 0 := by
      have := all (0, Pi.single i 1)
      simpa only [pairDot, single_dotProduct, zero_dotProduct, one_mul, zero_add] using this
    exact sub_eq_zero.mp (Prod.ext (funext first) (funext second))

/-- **An untouched claim shares the error of the tested claim.** If a false `P` turns into `Q x`
with probability at most `ε`, then a false `P ∧ R` turns into `Q x ∧ R` with the same bound. -/
theorem prEvent_and_keep_le {C : Type} [SampleableType C] {P R : Prop} {Q : C → Prop}
    {ε : ℝ≥0∞} (bound : ¬P → Pr{let x ← $ᵗ C}[Q x] ≤ ε) (bad : ¬(P ∧ R)) :
    Pr{let x ← $ᵗ C}[Q x ∧ R] ≤ ε := by
  by_cases hp : P
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => bad ⟨hp, h.2⟩).trans_le bot_le
  exact (prEvent_mono _ _ _ fun _ h => h.1).trans (bound hp)

/-- **The true six register values at $(p, r_3)$**: the three reads over the register state with
pair writes (`stateRegisterReads` over `pairRegisterState`), then the three high reads
(`trueHighReads`). -/
def pairRegisterValues (config : ReadConfig) (bits : ReadBits config)
    (tag : Fin (2 ^ config.logT) → F128) (high : HighIncrements config.logT)
    (claims : ReadInput config) : PairRegisterValues :=
  (stateRegisterReads config bits (pairRegisterState config bits high) claims.p claims.r₃,
    trueHighReads config bits tag high claims.p claims.r₃)

/-- **The register test of the first draw.** Without a comparison the first draw holds the six
coefficients, and the test compares the combinations. With a comparison the coefficients come
later, so the six values must still be equal. -/
def pairRegisterTest {a : ℕ} :
    (shapes : List ComparisonShape) → PairOutputDraw a shapes → PairRegisterValues →
      PairRegisterValues → Prop
  | [], draw, u, v => pairDot draw.2 u = pairDot draw.2 v
  | _ :: _, _, u, v => u = v

/-- The joint draw costs the larger of the output and register bounds. -/
private theorem pair_output_bound {a : ℕ} (positive : 1 ≤ a) (shapes : List ComparisonShape)
    (P Q : Prop) (u v : PairRegisterValues) (r : Fin (2 ^ a) → F128)
    (bad : ¬(P ∧ Q ∧ u = v ∧ ∀ k, r k = 0)) :
    letI := pairOutputDrawSampleable a shapes
    Pr{let τ ← $ᵗ (PairOutputDraw a shapes)}[
      P ∧ Q ∧ pairRegisterTest shapes τ u v ∧ mleAt (pairOutputPoint shapes τ) r = 0] ≤
      (a : ℝ≥0∞) / Fintype.card F128 := by
  by_cases zero : ∀ k, r k = 0
  · cases shapes with
    | cons s rest =>
      exact (prEvent_eq_zero_of_forall_not _ _ fun _ h =>
        bad ⟨h.1, h.2.1, h.2.2.1, zero⟩).trans_le bot_le
    | nil =>
      by_cases same : u = v
      · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h =>
          bad ⟨h.1, h.2.1, same, zero⟩).trans_le bot_le
      change Pr{let τ ← $ᵗ ((Fin a → F128) × PairCoefficients)}[
        P ∧ Q ∧ pairDot τ.2 u = pairDot τ.2 v ∧ mleAt τ.1 r = 0] ≤ _
      apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
      intro x
      refine (prEvent_mono _ _ _ fun _ h => h.2.2.1).trans ((prob_pairDot_eq u v same).trans ?_)
      rw [← one_div]
      exact ENNReal.div_le_div_right (by exact_mod_cast positive) _
  · have bound := prob_mle_zero r zero
    cases shapes with
    | cons s rest =>
      exact (prEvent_mono _ _ _ fun _ h => h.2.2.2).trans bound
    | nil =>
      rw [← SampleableType.prEvent_uniformSample_fst (β := PairCoefficients)
        (fun x => mleAt x r = 0)] at bound
      exact (prEvent_mono _ _ _ fun _ h => h.2.2.2).trans bound

variable (config : ReadConfig) {oracle : OracleBundle} {plan : PortPlan}
  (hooks : PortHooks config oracle plan) (bits : ReadBits config) (data : oracle.Data)
  (claims : ReadInput config) (memory : Fin (memoryReads plan) → F128)
  (u v : PairRegisterValues)

/-- **The obligations of the pair batch before any draw.** The RAM read, the protection residual,
the folded port reads and the output residual are those of `beforeOutput`. The six true register
values `u` equal the six claims `v`. -/
def pairBeforeOutput : Prop :=
  (PortReadsDisjoint config hooks bits data ∧
    claims.ramReadValue = twoPartValue claims.p claims.r₃ (portRamRead config hooks bits data) ∧
    ∀ k, combinedProtectionResidual config hooks bits data claims.p claims.r₃ k = 0) ∧
  FoldedReadsHold config hooks bits data claims.p memory ∧ u = v ∧
  ∀ k, portOutputResidual config hooks bits data claims.p k = 0

/-- **The obligations after the first draw** $\tau$. The register claims pass the test of the
draw (`pairRegisterTest`), and the output residual vanishes at the point of the draw. -/
def pairAfterOutput (τ : PairOutputDraw config.logKRam (portComparisons plan)) : Prop :=
  (PortReadsDisjoint config hooks bits data ∧
    claims.ramReadValue = twoPartValue claims.p claims.r₃ (portRamRead config hooks bits data) ∧
    ∀ k, combinedProtectionResidual config hooks bits data claims.p claims.r₃ k = 0) ∧
  FoldedReadsHold config hooks bits data claims.p memory ∧
  pairRegisterTest (portComparisons plan) τ u v ∧
  mleAt (pairOutputPoint (portComparisons plan) τ)
    (portOutputResidual config hooks bits data claims.p) = 0

/-- **The true input claims of the pair batch are the obligations before the first draw**, with
the six true values of `pairRegisterValues` and the six claims of the input. -/
theorem pairInputLanguage_iff {oracle : OracleBundle} (bitsOf : oracle.Data → ReadBits config)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) (data : oracle.Data)
    (input : PairReadInput config plan) :
    (input, data) ∈ pairInputLanguage config oracle bitsOf plan hooks reads ↔
      pairBeforeOutput config hooks (bitsOf data) data (input.1.native plan) (input.1.memory plan)
        (pairRegisterValues config (bitsOf data) (reads.tag data) (reads.high data)
          (input.1.native plan))
        (registerClaims (input.1.native plan), input.2) := by
  constructor
  · rintro ⟨h, registers, high⟩
    exact ⟨⟨h.activeReads, h.ramRead, h.protectedWrites⟩, h.portReads,
      Prod.ext registers.symm high.symm, h.outputs⟩
  · rintro ⟨⟨active, ram, protectedWrites⟩, folded, registers, outputs⟩
    exact ⟨⟨⟨rfl, rfl, rfl, ram, active, folded⟩, protectedWrites, outputs⟩,
      (congrArg Prod.fst registers).symm, (congrArg Prod.snd registers).symm⟩

/-- Every first draw keeps true obligations true. -/
theorem pairAfterOutput_keep :
    pairBeforeOutput config hooks bits data claims memory u v →
      ∀ τ, pairAfterOutput config hooks bits data claims memory u v τ := by
  rintro ⟨ram, reads, registers, outputs⟩ τ
  refine ⟨ram, reads, ?_, ?_⟩
  · rw [registers]
    generalize portComparisons plan = shapes at τ ⊢
    cases shapes <;> rfl
  · simp only [mleAt, outputs, mul_zero, Finset.sum_const_zero]

/-- A false obligation survives the first draw with probability at most $a/q$. -/
theorem pairAfterOutput_bound :
    letI := pairOutputDrawSampleable config.logKRam (portComparisons plan)
    ¬pairBeforeOutput config hooks bits data claims memory u v →
      Pr{let τ ← $ᵗ (PairOutputDraw config.logKRam (portComparisons plan))}[
        pairAfterOutput config hooks bits data claims memory u v τ] ≤
        (config.logKRam : ℝ≥0∞) / Fintype.card F128 := by
  intro bad
  exact pair_output_bound (le_trans (by decide : 1 ≤ 5) config.ramBound) (portComparisons plan)
    _ _ u v (portOutputResidual config hooks bits data claims.p) bad

/-- **The first draw of the pair batch as a certificate step.** If every continuation after the
draw $\tau$ carries the obligations of `pairAfterOutput` to `Q`, then the whole step carries the
obligations of `pairBeforeOutput` to `Q`. The premise `cost` fixes the error of the draw at
$a/q$. The side condition `M` still refers to the empty list of round challenges.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairOutput_step (M : List F128 → Prop) {X : Type} {q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges q]
    {k : PairOutputDraw config.logKRam (portComparisons plan) →
      Choreo .oracle (.base oracle) oracle Unit Unit X q}
    {Q : X → Prop}
    {err : ChallengeNode oracleRoles (OracleProtocolSpec.challenge
      (PairOutputDraw config.logKRam (portComparisons plan)) q) → ℝ≥0∞}
    (cost : err ⟨.inl ⟨⟩, rfl⟩ = (config.logKRam : ℝ≥0∞) / Fintype.card F128)
    (next : ∀ τ, Certificate (k τ) data data
      (pairAfterOutput config hooks bits data claims memory u v τ ∧ M []) Q
      (errChild oracleRoles err τ)) :
    letI := pairOutputDrawSampleable config.logKRam (portComparisons plan)
    Certificate (.challenge _ k) data data
      (pairBeforeOutput config hooks bits data claims memory u v ∧ M []) Q err := by
  let _ := pairOutputDrawSampleable config.logKRam (portComparisons plan)
  refine Certificate.challenge _ ?_ ?_ next
  · exact fun h τ => ⟨pairAfterOutput_keep config hooks bits data claims memory u v h.1 τ, h.2⟩
  · rw [cost]
    exact prEvent_and_keep_le (pairAfterOutput_bound config hooks bits data claims memory u v)

end BinaryJoltQed.Piop.Memory.Read
