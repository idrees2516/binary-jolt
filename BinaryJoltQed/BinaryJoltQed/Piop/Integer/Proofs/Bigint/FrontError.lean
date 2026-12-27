import ArkLib.Interactive.Security.Implications.RoundByRound
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Front

/-!
# The front's error over catalogue classes, added up along a run

`classFront_round_by_round_sound` charges each challenge of the front its own error,
`bitzFrontRoundError`. This file adds these charges along a run of the front. Every run meets
the same challenges, so the sum is the same on every run. It equals `classFrontError` at the
version's dimensions, with equality and not only a bound.

## Main statements

* `ClassLayout.sum_bitzFrontRoundError`: along every run, the challenges' errors add up to
  `classFrontError` at the class layout's dimensions.
-/

namespace BinaryJoltQed.Piop.Integer

open scoped BigOperators ENNReal
open Interactive Interaction PFunctor FreeM

/-! ### Sums of constant errors along small protocols -/

/-- A round of two prover messages and one challenge meets exactly one challenge. -/
private theorem round_path {A B C : Type} {x : ℝ≥0∞}
    (path : Path (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.message B fun _ =>
      OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.message A fun _ =>
        OracleProtocolSpec.message B fun _ => OracleProtocolSpec.challenge C OracleProtocolSpec.done)
        path, x = x := by
  obtain ⟨_, _, _, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- A single challenge is met once. -/
private theorem challenge_path {C : Type} {x : ℝ≥0∞}
    (path : Path (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (OracleProtocolSpec.challenge C OracleProtocolSpec.done)
        path, x = x := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- A joint draw is met once, or not at all when it has no coordinates. In that case its charge
must be zero. -/
private theorem jointDraw_path (count : ℕ) {x : ℝ≥0∞} (hx : count = 0 → x = 0)
    (path : Path (jointDrawProtocolSpecOf count)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (jointDrawProtocolSpecOf count) path, x = x := by
  cases count with
  | zero =>
    rw [hx rfl]
    exact Finset.sum_const_zero
  | succ count =>
    exact challenge_path (C := Fin (count + 1) → WideDraw) path

/-- **Errors along a loop of rounds with the same total.** If every round's errors add up to `e`
on each of its runs, and the tail's to `eTail`, the loop's errors add up to `n * e + eTail`. -/
private theorem sum_repeatNodes_eq {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → (q : OracleProtocolSpec) →
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞) →
    (εTail : ChallengeNode oracleRoles q → ℝ≥0∞) → (e eTail : ℝ≥0∞) →
    (∀ (i : Fin n) path, ∑ c ∈ challengeNodesOn oracleRoles (p i) path, ε i c = e) →
    (∀ path, ∑ c ∈ challengeNodesOn oracleRoles q path, εTail c = eTail) →
    ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (Choreo.repeatProtocolSpec p n q) path,
      Choreo.repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail c = (n : ℝ≥0∞) * e + eTail
  | 0, _, _, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, ε, εTail, e, eTail, hbody, htail, path => by
      have h := sum_repeatNodes_eq n (FreeM.append (p n) fun _ => q)
        (fun i => ε i.castSucc)
        (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (p n) (fun _ => q) (ε (Fin.last n))
          fun _ => εTail)
        e (e + eTail) (fun i => hbody i.castSucc)
        (fun path' => by
          rw [sum_challengeNodesOn_combineDraw]
          exact congrArg₂ (· + ·) (hbody (Fin.last n) _) (htail _))
        path
      refine h.trans ?_
      push_cast
      ring

/-! ### The front modulo the prime -/

/-- The joint draw costs its charge on every run: when it has no coordinates, $m = 0$ and
$E \le 1$, so the charge is zero. -/
private theorem joint_path (system : IntegerSystem) (primeLow : ℕ)
    (path : Path (jointDrawProtocolSpec system)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (jointDrawProtocolSpec system) path,
        ((system.logRecords + if 1 < system.equationCount then 1 else 0 : ℕ) : ℝ≥0∞) *
          wideDrawAtom primeLow =
      ((system.logRecords + if 1 < system.equationCount then 1 else 0 : ℕ) : ℝ≥0∞) *
        wideDrawAtom primeLow := by
  refine jointDraw_path system.jointDrawCount (fun h => ?_) path
  change system.logRecords + (system.equationCount - 1) = 0 at h
  have hRecords : system.logRecords = 0 := by omega
  have hEquations : ¬ 1 < system.equationCount := by omega
  simp [hRecords, hEquations]

/-- After the record rounds: one atom for the claim weights and two per bit round. -/
private theorem query_path (system : IntegerSystem) (primeLow : ℕ)
    (path : Path (queryProtocolSpec system)) :
    ∑ node ∈ challengeNodesOn oracleRoles (queryProtocolSpec system) path,
        combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (claimValuesProtocolSpec system)
          (fun _ => FreeM.append (claimWeightsProtocolSpec system) fun _ =>
            Choreo.repeatProtocolSpec (fun _ => innerRoundProtocolSpec) system.logBits
              bitValueProtocolSpec)
          (fun _ => 0) (fun _ =>
        combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (claimWeightsProtocolSpec system)
          (fun _ => Choreo.repeatProtocolSpec (fun _ => innerRoundProtocolSpec) system.logBits
            bitValueProtocolSpec)
          (fun _ => wideDrawAtom primeLow) fun _ =>
        Choreo.repeatNodes (M := fun _ => ℝ≥0∞) (roles := oracleRoles)
          (p := fun _ => innerRoundProtocolSpec) system.logBits bitValueProtocolSpec
          (fun _ _ => 2 * wideDrawAtom primeLow) fun _ => 0) node =
      ((1 + 2 * system.logBits : ℕ) : ℝ≥0∞) * wideDrawAtom primeLow := by
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ path).trans ?_
  rw [Finset.sum_const_zero, zero_add]
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ _).trans ?_
  rw [challenge_path, sum_repeatNodes_eq (p := fun _ => innerRoundProtocolSpec) system.logBits
    bitValueProtocolSpec (fun _ _ => 2 * wideDrawAtom primeLow) (fun _ => 0)
    (2 * wideDrawAtom primeLow) 0 (fun _ path => round_path (x := 2 * wideDrawAtom primeLow) path)
    (fun _ => Finset.sum_const_zero)]
  push_cast
  ring

/-- **The errors of the front modulo the prime along a run**: the joint draw's charge, two atoms
per record round, one for the claim weights and two per bit round. -/
theorem sum_modularFrontRoundError_path (system : IntegerSystem) (primeLow : ℕ)
    (path : Path (modularFrontProtocolSpec system)) :
    ∑ node ∈ challengeNodesOn oracleRoles (modularFrontProtocolSpec system) path,
        modularFrontRoundError system primeLow node =
      ((system.logRecords + (if 1 < system.equationCount then 1 else 0) + 2 * system.logRecords +
        1 + 2 * system.logBits : ℕ) : ℝ≥0∞) * wideDrawAtom primeLow := by
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ path).trans ?_
  rw [joint_path, sum_repeatNodes_eq (p := fun _ => outerRoundProtocolSpec) system.logRecords
    (queryProtocolSpec system) (fun _ _ => 2 * wideDrawAtom primeLow) _
    (2 * wideDrawAtom primeLow) _ (fun _ path => round_path (x := 2 * wideDrawAtom primeLow) path)
    (query_path system primeLow)]
  generalize (if 1 < system.equationCount then 1 else 0) = k
  push_cast
  ring

/-- The prime choice costs the prime's share on every run. -/
theorem sum_primeError_path (source : PrimeSource) (logBound : ℕ)
    (path : Path (primeProtocolSpec source)) :
    ∑ node ∈ challengeNodesOn oracleRoles (primeProtocolSpec source) path,
        primeError source logBound node = primeShare source logBound := by
  cases source with
  | fixed => exact Finset.sum_empty
  | sampled interval hInterval =>
    exact challenge_path (C := RawDraws) (x := primeShare (.sampled interval hInterval) logBound)
      path

namespace ClassLayout

variable (layout : ClassLayout)

/-- **The front's errors add up to `classFrontError`.** Along every run of the front over a class
layout, the errors that `classFront_round_by_round_sound` charges add up to `classFrontError` at
the version's dimensions. This is an equality: no charge is dropped or counted twice.

Read the left side as the sum, over the challenges met on the run `path`, of each challenge's
error. The premise `admits` is Rust's version check. It makes the layout's $E$ and $D$ the
version's, through `jointCharge_eq_jointDrawDegree` and `logBound_eq_frontDefectBits`.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::new` -/
theorem sum_bitzFrontRoundError (version : BitzVersion) (admits : layout.Admits version)
    (hBound : layout.ResidualBounded) (source : PrimeSource)
    (path : Path (bitzFrontProtocolSpec source (layout.toIntegerSystem hBound))) :
    ∑ node ∈ challengeNodesOn oracleRoles (bitzFrontProtocolSpec source
        (layout.toIntegerSystem hBound)) path,
      bitzFrontRoundError source (layout.toIntegerSystem hBound) node =
        classFrontError version layout.frontClasses layout.logSlots layout.logBits source := by
  refine (sum_challengeNodesOn_combineDraw _ _ _ _ path).trans ?_
  rw [sum_primeError_path, sum_modularFrontRoundError_path, classFrontError,
    ← jointCharge_eq_jointDrawDegree layout version admits hBound,
    ← logBound_eq_frontDefectBits layout version admits]
  rfl

end ClassLayout

end BinaryJoltQed.Piop.Integer
