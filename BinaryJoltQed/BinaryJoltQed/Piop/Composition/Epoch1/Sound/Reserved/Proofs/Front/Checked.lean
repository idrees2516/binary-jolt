import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.PrimePrice
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Front.Prices
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Draw
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.Front
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Arithmetic.Prime
import BinaryJoltQed.Piop.Integer.Proofs.PlannedFront
import BinaryJoltQed.Piop.Ledger.Proofs.Statements

/-!
# The selected reserved front tests the integer equations

The selected reader runs one of four fronts: one level or several, with a fixed or a sampled
prime. A sampled prime is drawn by Rust's sampler at the work meter of the lane cursor. Each
front is round-by-round sound for the integer equations. Its errors are at most the ledger
prices of the front phases, and the reserved ledger charges each of these phases that price.
So the selected front tests the integer equations at the reserved node prices.
A separate lemma covers each of the four fronts, and `front_checked` splits on the case.

## Main results

* `front_checked`: the selected front tests the integer equations of its input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontChecked

open scoped ENNReal
open Interactive Interaction Verifier Hosted Integer Integer.Records Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary)
open Configured.PrimePrice (PricedAt)
open Router.Slots (Checked)
open PathBudget (atNode)

/-- The arithmetic and exponent phases of a plan have distinct identifiers, at any capacities. -/
private theorem front_nodup (caps : Fin Verifier.mClassCount → ℕ) (plan : Spec.BitzPlan) :
    ((arithmeticPhases caps plan ++ exponentPhases plan).map Phase.id).Nodup := by
  simp only [arithmeticPhases]
  rw [List.append_assoc _ (drawPhases .bitzArithmetic 1 ..)]
  refine Ledger.Indexed.nodup (Ledger.Indexed.append (Ledger.Indexed.append
    (Ledger.indexed_batch _ _ _ _ _) (Ledger.indexed_batch _ _ _ _ _) ?_)
    (Ledger.indexed_exponent plan) ?_) <;> grind

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} (k : PackedInput.Input i)

local notation "st" => Integer.Bridge.CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "phases" => arithmeticPhases s.integerCapacity k.a.plan ++ exponentPhases k.a.plan

/-- The selected plan recovers the front's sparse plan at the capacities of the shape. -/
private theorem recovered :
    arithmeticPlan s.integerCapacity k.u.frame.header.integerCount k.a.plan =
      some (FrontPacking.front k.u k.v k.a).sparsePlan := by
  have capacity : k.u.frame.header.integerCapacity = s.integerCapacity := by
    rw [k.frame]
    rfl
  have h := k.a.recovered
  rw [capacity] at h
  exact h

/-- A fixed prime is larger than every row sum. Selection takes the fixed prime only when the
defect width is below its binary logarithm. -/
private theorem lifts (branch : k.a.plan.prime = .fixed) :
    ∀ q hp hl hu, fixedSource k.a.plan.rank = .fixed q hp hl hu →
      2 ^ (st).plan.system.logBound ≤ q := by
  have valid : Spec.bitzPlanAdmitted s.integerCapacity (some k.a.plan) = true :=
    decide_eq_true (k.plan : Spec.selectedPlan s.integerCapacity = some k.a.plan)
  have prime := Integer.Bridge.fixed_prime_iff_of_admitted valid
  have bound : (st).plan.system.logBound = (k.a.plan.toMLayout s.integerCapacity).logBound := by
    rw [← k.a.plan.bound_logBound s.integerCapacity i.header.integerCount, ← k.layout]
    rfl
  intro q hp hl hu eq
  unfold fixedSource at eq
  injection eq with same
  subst same
  rw [bound]
  exact (Nat.pow_lt_pow_right (by decide) (prime.mp branch)).le.trans
    (Nat.pow_log_le_self 2 hp.ne_zero)

/-- One level adds only the exponent checks to the modular prefix. -/
private theorem priced_single {q : OracleProtocolSpec} {names : PhaseMap q}
    {e : ChallengeNode oracleRoles q → ℝ≥0∞}
    (prefixPrice : PricedAt (arithmeticPhases s.integerCapacity k.a.plan) names e) :
    PricedAt (phases) (PhaseMap.single (st) names) ((st).singleError q e) :=
  (FrontPrice.priced_widen prefixPrice fun _ h => List.mem_append_left _ h).append
    (FrontPrice.priced_widen
      (Configured.PrimePrice.exponent (recovered k) (FrontPacking.front k.u k.v k.a).sources).at
      fun _ h => List.mem_append_right _ h)

/-- Several levels add an auxiliary commitment, which has no challenge. -/
private theorem priced_multiple {q : OracleProtocolSpec} {names : PhaseMap q}
    {e : ChallengeNode oracleRoles q → ℝ≥0∞}
    (prefixPrice : PricedAt (arithmeticPhases s.integerCapacity k.a.plan) names e) :
    PricedAt (phases) (PhaseMap.multiple (st) names)
      (configuredError (st).levels (st).sources q e) := by
  unfold PhaseMap.multiple configuredError
  exact (FrontPrice.priced_widen prefixPrice fun _ h => List.mem_append_left _ h).append
    ((Configured.PrimePrice.no_draw rfl).at.append (FrontPrice.priced_widen
      (Configured.PrimePrice.exponent (recovered k) (FrontPacking.front k.u k.v k.a).sources).at
      fun _ h => List.mem_append_right _ h))

/-- A front reader tests the integer equations at the reserved node prices. A false input is
rejected, or the output claims of the reader fail, except with those prices. The four cases
state their conclusions through this predicate. Lean then matches them without unfolding the
front scripts. -/
private def ReaderTests (d : (st).bundle.Data) (r : SparseReport.Reader (st)) : Prop :=
  @Checked (st).bundle r.bundle ((st).Stage × (st).Split) r.moves.spec ⟨r.moves.uniform⟩
    r.first d (((), d) ∈ (st).inputLanguage)
    (fun result e => (result, r.queries.extend e) ∈ (st).outputLanguage)
    (atNode r.moves.uniform (reservedNodes s))

/-- A sound front script whose challenges spell the front phases, each at most at its ledger
price, tests its input at the reserved node prices. -/
private theorem script_checked {B : OracleBundle} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] (queries : FrontOracles B (st))
    (script : Choreo.OracleScript (st).Stage (st).bundle ((st).Stage × (st).Split) B p Unit Unit)
    {R : Set (((st).Stage × (st).Split) × B.Data)} {names : PhaseMap p}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    (sound : (Choreo.oracleVerifier script).rbrSoundness (st).inputLanguage R e)
    (spells : Spells names ((arithmeticPhases s.integerCapacity k.a.plan).map Phase.id ++
      (exponentPhases k.a.plan).map Phase.id))
    (prices : PricedAt (phases) names e) (d : (st).bundle.Data)
    (finish : ∀ result data, (result, queries.extend data) ∈ (st).outputLanguage →
      (result, data) ∈ R) :
    ReaderTests k d (SparseReport.Reader.ofFront queries (script ())) := by
  rw [← List.map_append] at spells
  have cert : Checked (script ()) d (((), d) ∈ (st).inputLanguage)
      (fun result e => (result, queries.extend e) ∈ (st).outputLanguage)
      (atNode (Moves.batch p).uniform (reservedNodes s)) :=
    SparseDraw.checked_raise (Checked.of_sound sound id fun _ => finish _ _)
      (FrontPrice.le_atNode (Moves.batch p).uniform spells prices (front_nodup _ _) _
        (FrontPrice.front_cover k))
  exact CrossingRegistration.rbrTree_change_sampler cert

/-- With one level, an output claim of the single front is a claim of its single language. -/
private theorem single_finish (one : k.a.levels.nonterminalCount = 0) :
    ∀ result data,
      (result, (FrontOracles.single (st) one).extend data) ∈ (st).outputLanguage →
        (result, data) ∈ (st).singleLanguage := fun result data held =>
  (single_language_exact (st) one result data (fun _ => false)).mp
    (by rwa [FrontOracles.single_extend (stage := st) one data] at held)

/-- With several levels, the output claim of the front on the extended data is the same claim
on the data. -/
private theorem multiple_finish (many : ¬k.a.levels.nonterminalCount = 0) :
    ∀ result data,
      (result, (FrontOracles.multiple (st)).extend data) ∈ (st).outputLanguage →
        (result, data) ∈ (st).outputLanguage := fun result data held => by
  rwa [FrontOracles.multiple_extend (stage := st) many data] at held

/-- The auxiliary payload commitment spells no phase, since it draws no challenge. -/
private theorem payload_spells :
    Spells (spec := auxiliaryProtocolSpec (st).levels.Payload (st).levels.payloadInterface)
      (fun _ => none) [] :=
  .oracle (.done _)

/-- One level with a fixed prime tests the integer equations at the reserved prices. -/
private theorem single_fixed (d : (st).bundle.Data) (one : k.a.levels.nonterminalCount = 0)
    (h : k.a.plan.prime = .fixed) : ReaderTests k d (reader) := by
  simp only [SparseReport.selected, dite_eq_left one, h]
  exact script_checked k _ _ (single_front_round_by_round_sound (st) one _ (lifts k h))
    ((ReservedExtraction.FrontCount.fixed_prime_spells k h).append
      (ReservedExtraction.FrontCount.exponent_phase_spells k))
    (priced_single k (Configured.PrimePrice.fixed (recovered k) h).at) d (single_finish k one)

/-- One level with a sampled prime tests the integer equations at the reserved prices. Rust's
sampler draws the prime at the work meter of the packing's lane cursor. The premise
`primeCount` bounds the probability of a bad sampled prime.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
private theorem single_sampled (primeCount : PublishedPrimeCountBound) (d : (st).bundle.Data)
    (one : k.a.levels.nonterminalCount = 0) {c : Fin 5} (h : k.a.plan.prime = .sampled c) :
    ReaderTests k d (reader) := by
  simp only [SparseReport.selected, dite_eq_left one, h]
  let work := sampledWork k.a.plan (st).plan.system k.u.cursor
  exact script_checked k _ _
    (Configured.PrimePrice.published_single_sampled primeCount (st) one k.a.plan.rank c work)
    ((ReservedExtraction.FrontCount.sampled_raw_prime_spells k h work).append
      (ReservedExtraction.FrontCount.exponent_phase_spells k))
    (priced_single k (Configured.PrimePrice.sampled_at primeCount work (recovered k) h)) d
    (single_finish k one)

/-- Several levels with a fixed prime test the integer equations at the reserved prices. -/
private theorem multiple_fixed (d : (st).bundle.Data) (many : ¬k.a.levels.nonterminalCount = 0)
    (h : k.a.plan.prime = .fixed) : ReaderTests k d (reader) := by
  simp only [SparseReport.selected, dite_eq_right many, h]
  exact script_checked k _ _ (Integer.bitzFront_sound_of_large_prime (st) _ (lifts k h))
    ((ReservedExtraction.FrontCount.fixed_prime_spells k h).append
      ((payload_spells k).append (ReservedExtraction.FrontCount.exponent_phase_spells k)))
    (priced_multiple k (Configured.PrimePrice.fixed (recovered k) h).at) d (multiple_finish k many)

/-- Several levels with a sampled prime test the integer equations at the reserved prices.
Rust's sampler draws the prime at the work meter of the packing's lane cursor. The premise
`primeCount` bounds the probability of a bad sampled prime.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
private theorem multiple_sampled (primeCount : PublishedPrimeCountBound) (d : (st).bundle.Data)
    (many : ¬k.a.levels.nonterminalCount = 0) {c : Fin 5} (h : k.a.plan.prime = .sampled c) :
    ReaderTests k d (reader) := by
  simp only [SparseReport.selected, dite_eq_right many, h]
  let work := sampledWork k.a.plan (st).plan.system k.u.cursor
  exact script_checked k _ _
    (Configured.PrimePrice.published_multiple_sampled primeCount (st) k.a.plan.rank c work)
    ((ReservedExtraction.FrontCount.sampled_raw_prime_spells k h work).append
      ((payload_spells k).append (ReservedExtraction.FrontCount.exponent_phase_spells k)))
    (priced_multiple k (Configured.PrimePrice.sampled_at primeCount work (recovered k) h)) d
    (multiple_finish k many)

/-- **The selected front tests the integer equations of its input.** Let the input be false.
The front rejects it or its output claims fail, except with the reserved node prices. The
premise `primeCount` bounds the probability of a bad sampled prime.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem front_checked (primeCount : PublishedPrimeCountBound) (d : (st).bundle.Data) :
    @Checked (st).bundle (reader).bundle ((st).Stage × (st).Split) (reader).moves.spec
      ⟨(reader).moves.uniform⟩ (reader).first d (((), d) ∈ (st).inputLanguage)
      (fun result e => (result, (reader).queries.extend e) ∈ (st).outputLanguage)
      (atNode (reader).moves.uniform (reservedNodes s)) := by
  change ReaderTests k d (reader)
  by_cases one : k.a.levels.nonterminalCount = 0
  · cases h : k.a.plan.prime with
    | fixed => exact single_fixed k d one h
    | sampled c => exact single_sampled k primeCount d one h
  · cases h : k.a.plan.prime with
    | fixed => exact multiple_fixed k d one h
    | sampled c => exact multiple_sampled k primeCount d one h

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontChecked
