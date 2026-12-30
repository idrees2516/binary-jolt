import BinaryJoltQed.Piop.Stages.Batch

/-!
# The prefix-mode batch: gathers that leave the batch at a sent exit

In prefix mode a batch runs one native Sum-check over `n = e + t` rounds and, in its first `e`
rounds, the *head*, also the *gathers*: Sum-checks over polynomials in the `e` head variables
only. After the head the prover sends the *exit message*, whose first field is the running claim
`c_native` of the native member alone; the gathers leave the batch there, and the native member
continues alone through the last `t` rounds, the *tail*, from `c_native`. The verifier never
checks the gathers' part of the head's final value: it derives their *residual*
`v_head − c_native` and outputs it as a claim about the gathers for a later stage.

Let `N` be the native polynomial in `n` variables with input claim `v_N`, and `G` the gathers'
polynomial in the `e` head variables with input claim `v_G` (the sum of the gathers' claims, see
the implementation notes). The verifier runs the batch as follows.

1. It draws the native coefficient `β` and the gathers' coefficient `α`. The combined claim is
   `β v_N + α v_G`, the sum over `{0,1}ᵉ` of the *head polynomial*
   `P(y) = β ∑_{z ∈ {0,1}ᵗ} N(y, z) + α G(y)`.
2. The Sum-check over `P` reduces the combined claim to the claim `P(r_h) = v_head` at the head
   point `r_h` of its `e` challenges.
3. The prover sends the exit message `x_exit`; its native claim `c_native` says
   `c_native = β ∑_z N(r_h, z)`. The residual is `ρ = v_head − c_native`, which is `α G(r_h)` when
   both claims are true.
4. The Sum-check over the *tail polynomial* `β N(r_h, ·)` in `t` variables reduces `c_native` to
   the claim `β N(r_h, r_t) = v'` at the tail point `r_t`. The batch point is `r = (r_h, r_t)`.
5. The prover sends the output values; from them the verifier computes the native term `t_N`, the
   value of `N(r)` that they imply, and checks `v' = β t_N`. It passes `r`, `β`, `α`, the exit
   message, the output values and the residual `ρ` to `makeOutput`, which builds the output
   claims.

```
protocol
  input x
  verifier sends challenge c : Fin 2 → F128          -- β = c 0, α = c 1
  run h ← sumcheckWithSchedule (B.headPoly x c) B.headDeg ⟨B.combinedClaim x c⟩
  prover sends ex : B.SentExit
  run t ← sumcheckWithSchedule (B.tailPoly x (c 0) h.point) B.tailDeg ⟨B.nativeClaim ex⟩
  prover sends sent : B.SentOut
  verifier checks "terminal" : t.value = c 0 * B.natTerm x r sent   -- r = (h.point, t.point)
  output B.makeOutput x r (c 0) (c 1) ex sent (h.value - B.nativeClaim ex)
```

The degree of head round `j` is the larger of the native degree `degNat j` and the gathers'
degree `degGath j`; the degree of tail round `k` is the native degree `degNat (e + k)`.

**The exit message.** Its type `SentExit` is a parameter, and `nativeClaim` reads `c_native` from
it. `SentExit := F128` with `nativeClaim := id` is the exit of one field; `SentExit := F128 × F128`
with `nativeClaim := Prod.fst` is the exit `(c_native, c_mem)` of a batch whose exit also carries
a memory claim, which the output claims pass on. The honest exit depends on both coefficients:
`c_native` carries `β`, and Rust weights each gather's memory and increment shares by `α`
(`crates/binary-jolt-prover/src/stages/hosted.rs:346-355` draws `α`, and the exit message is
sent at `crates/binary-jolt-prover/src/stages/hosted.rs:624-643` with the fields of
`crates/binary-jolt-prover/src/stages/hosted.rs:547-556`), so the honest `c_mem` is `α M(r_h)`
for a memory polynomial `M`.
`Examples/PrefixBatchExits.lean` builds both.

## Main definitions

* `PrefixBatch.atTail`, `PrefixBatch.atHead`, `PrefixBatch.tailSum`: a polynomial in `e + t`
  variables with its tail variables fixed, with its head variables fixed, and summed over the
  tail cube.
* `PrefixBatchSpec`: the public data of a prefix batch: rounds, degrees, exit message, input
  claims, native term and output claims.
* `PrefixBatch`: a prefix batch with its polynomials, the honest prover's values and the meaning
  of its input and output claims.
* `PrefixBatchSpec.combinedClaim`, `PrefixBatch.headPoly`, `PrefixBatch.tailPoly`: the combined
  claim and the polynomials of the head and of the tail.
* `PrefixBatch.script`, `PrefixBatch.stage`: the batch as a script and as a stage;
  `PrefixBatch.afterHead` and `PrefixBatch.afterTail` are its parts after each Sum-check.
* `PrefixBatch.transcript`: the transcript of a run.
* `PrefixBatchSpec.rbrError`, `PrefixBatchSpec.errBound`: the error of each challenge and their
  sum.

## Main statements

* `PrefixBatch.eval_atTail`, `PrefixBatch.eval_atHead`, `PrefixBatch.eval_tailSum`,
  `PrefixBatch.cubeSum_tailSum`: the values and the cube sum of the split polynomials.
* `PrefixBatch.degreeOf_atTail_le`, `PrefixBatch.degreeOf_atHead_le`,
  `PrefixBatch.degreeOf_tailSum_le`: fixing variables does not raise the degree in the others.
* `PrefixBatch.stage_errBound`: the error of the stage is
  `(1 + ∑_j max(degNat j, degGath j) + ∑_k degNat (e + k)) / |F|`.
* `PrefixBatch.eval_prefixBatch`: on a full transcript, the verifier's checks are the round checks
  of the head and of the tail and then the terminal check `v' = β t_N`, and its output claims
  carry the residual `v_head − c_native`.

`PrefixBatchCert.lean` proves that the stage is certified (`PrefixBatch.stage_cert`) and adds a
side family (`PrefixBatch.Side`, `PrefixBatch.stageWithSide_cert`).

## Implementation notes

* **What is drawn before the head.** Rust draws one coefficient per native member and then one
  `α` for all gathers (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 723-731,
  and `crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, lines 107-110); a prefix
  batch hosts no member (`Instance::prefix`, lines 54-57). The two draws are adjacent, so they are
  one challenge `c : Fin 2 → F128` here, with `β = c 0` and `α = c 1`; this is the same
  distribution. The model has one native member over all `n` rounds, as `router.slots` has
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs`, lines 105-127,
  returns one input claim). The lane challenges `(c_A, c_B)` of `router.slots` are drawn before
  the batch (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
  line 212), so they are an earlier stage of the block and reach the batch through its input
  claims `In`.
* **The gathers.** Rust adds `α g_j` to the claim for every gather `g_j`
  (`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, lines 108-110), which is
  `α ∑_j g_j`. So the gathers are one polynomial `G = ∑_j G_j` with the claim `v_G = ∑_j g_j`
  here. A false gather claim whose error another gather's cancels is not caught by `α`; the
  instance's input claims must already be the combined sum.
* **The exit and the residual.** Rust reads `c_native` after the head, computes the residual as
  the head's final value plus `c_native`, reads `c_mem` and the increments when the exit shape
  has memory, and sets the running claim to `c_native` before the tail
  (`crates/binary-jolt-verifier/src/sumcheck/stream.rs::reduce_prefix_in`, lines 87-134). In
  characteristic two the sum is the difference `v_head − c_native` written here. The degrees are
  those of `crates/binary-jolt-verifier/src/stages/hosted/prefix.rs::PrefixExit::new`
  (lines 25-52): the larger of the native and the gathers' degree in the head, the native degree
  in the tail. Rust also asks `1 ≤ e < n`; the stage here is certified for every `e` and `t`.
* **The terminal check.** With one native member over all rounds, Rust's weight is the
  coefficient `β` (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 747-753),
  so the check is `v' = β t_N`.

## References

* `crates/binary-jolt-verifier/src/stages/engine/prefix.rs:44-120`: the prefix instance,
  the gathers and the reduction.
* `crates/binary-jolt-verifier/src/stages/hosted/prefix.rs::PrefixExit` (lines 14-63): the exit
  round and the degree schedule.
* `crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::ExitShape` (lines 11-27): the
  fields of the exit message, `c_native` and then `c_mem` and the increments.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM
open Verifier.Transcript (F128)
open scoped ENNReal NNReal

/-! ## A polynomial split at the exit -/

namespace PrefixBatch

variable {e t : ℕ}

/-- The substitution that keeps the head variables and sets the tail variables to `y`. -/
def headSubst (y : Fin t → F128) : Fin (e + t) → MvPolynomial (Fin e) F128 :=
  Fin.append (fun j => MvPolynomial.X j) fun k => MvPolynomial.C (y k)

/-- The substitution that sets the head variables to `r` and keeps the tail variables. -/
def tailSubst (r : Fin e → F128) : Fin (e + t) → MvPolynomial (Fin t) F128 :=
  Fin.append (fun j => MvPolynomial.C (r j)) fun k => MvPolynomial.X k

/-- **The polynomial with its tail variables fixed**: `p(·, y)` in the `e` head variables. -/
def atTail (y : Fin t → F128) (p : MvPolynomial (Fin (e + t)) F128) :
    MvPolynomial (Fin e) F128 :=
  MvPolynomial.aeval (headSubst y) p

/-- **The polynomial with its head variables fixed**: `p(r, ·)` in the `t` tail variables. -/
def atHead (r : Fin e → F128) (p : MvPolynomial (Fin (e + t)) F128) :
    MvPolynomial (Fin t) F128 :=
  MvPolynomial.aeval (tailSubst r) p

/-- **The sum over the tail cube**: `∑_{z ∈ {0,1}ᵗ} p(·, z)` in the `e` head variables. -/
def tailSum (p : MvPolynomial (Fin (e + t)) F128) : MvPolynomial (Fin e) F128 :=
  ∑ b : Fin t → Fin 2, atTail ((![0, 1] : Fin 2 → F128) ∘ b) p

/-- A polynomial after a substitution, at a point, is the polynomial at the substituted values. -/
theorem eval_aeval {σ τ : Type} (r : τ → F128) (g : σ → MvPolynomial τ F128)
    (p : MvPolynomial σ F128) :
    MvPolynomial.eval r (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval r (g i)) p := by
  rw [MvPolynomial.aeval_eq_bind₁]
  exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id F128) r g p

/-- `p(·, y)` at `r` is `p(r, y)`. -/
theorem eval_atTail (r : Fin e → F128) (y : Fin t → F128) (p : MvPolynomial (Fin (e + t)) F128) :
    MvPolynomial.eval r (atTail y p) = MvPolynomial.eval (Fin.append r y) p := by
  rw [atTail, eval_aeval]
  refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
  induction i using Fin.addCases <;>
    simp only [headSubst, Fin.append_left, Fin.append_right, MvPolynomial.eval_X,
      MvPolynomial.eval_C]

/-- `p(r, ·)` at `y` is `p(r, y)`. -/
theorem eval_atHead (r : Fin e → F128) (y : Fin t → F128) (p : MvPolynomial (Fin (e + t)) F128) :
    MvPolynomial.eval y (atHead r p) = MvPolynomial.eval (Fin.append r y) p := by
  rw [atHead, eval_aeval]
  refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
  induction i using Fin.addCases <;>
    simp only [tailSubst, Fin.append_left, Fin.append_right, MvPolynomial.eval_X,
      MvPolynomial.eval_C]

/-- **The tail sum at a head point** is the cube sum of `p(r, ·)`. -/
theorem eval_tailSum (r : Fin e → F128) (p : MvPolynomial (Fin (e + t)) F128) :
    MvPolynomial.eval r (tailSum p) = Hosted.cubeSum (atHead r p) := by
  simp only [tailSum, map_sum, eval_atTail, Hosted.cubeSum, eval_atHead]

/-- A cube point of `e + t` coordinates, as field values, is its head and its tail side by side. -/
private theorem comp_append (a : Fin e → Fin 2) (b : Fin t → Fin 2) :
    (![0, 1] : Fin 2 → F128) ∘ Fin.append a b =
      Fin.append ((![0, 1] : Fin 2 → F128) ∘ a) ((![0, 1] : Fin 2 → F128) ∘ b) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-- **The tail sum has the sum of the polynomial** over the cube: summing over the head cube after
the tail cube is summing over the cube of `e + t` coordinates. -/
theorem cubeSum_tailSum (p : MvPolynomial (Fin (e + t)) F128) :
    Hosted.cubeSum (tailSum p) = Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, tailSum, map_sum, eval_atTail]
  rw [← Fintype.sum_prod_type' (f := fun a b =>
    MvPolynomial.eval (Fin.append ((![0, 1] : Fin 2 → F128) ∘ a) ((![0, 1] : Fin 2 → F128) ∘ b)) p)]
  refine Fintype.sum_equiv (Fin.appendEquiv e t) _ _ fun ab => ?_
  exact congrArg (fun z => MvPolynomial.eval z p) (comp_append ab.1 ab.2).symm

/-- **A substitution that touches `X_j` only through `g i₀`** does not raise the degree: if every
other `g i` has degree zero in `X_j` and `g i₀` has degree at most one, then `p(g)` has degree in
`X_j` at most the degree of `p` in `X_{i₀}`. -/
theorem degreeOf_aeval_le {σ τ : Type} [DecidableEq σ] (p : MvPolynomial σ F128)
    (g : σ → MvPolynomial τ F128) (j : τ) (i₀ : σ) (other : ∀ i, i ≠ i₀ → (g i).degreeOf j = 0)
    (own : (g i₀).degreeOf j ≤ 1) :
    (MvPolynomial.aeval g p).degreeOf j ≤ p.degreeOf i₀ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).degreeOf j
      ≤ ∑ i ∈ s.support, if i = i₀ then s i else 0 := Finset.sum_le_sum fun i _ => ?_
    _ ≤ s i₀ := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp
    _ ≤ p.degreeOf i₀ := MvPolynomial.monomial_le_degreeOf i₀ hs
  refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
  split_ifs with same
  · subst same
    exact (Nat.mul_le_mul_left _ own).trans (Nat.mul_one _).le
  · rw [other i same, Nat.mul_zero]

/-- **Fixing the tail variables does not raise the degree** in a head variable. -/
theorem degreeOf_atTail_le (y : Fin t → F128) (p : MvPolynomial (Fin (e + t)) F128)
    (j : Fin e) : (atTail y p).degreeOf j ≤ p.degreeOf (Fin.castAdd t j) := by
  refine degreeOf_aeval_le p _ j _ (fun i hi => ?_) ?_
  · refine Fin.addCases (fun j' hj' => ?_) (fun k _ => ?_) i hi
    · have ne : j ≠ j' := fun h => hj' (congrArg (Fin.castAdd t) h.symm)
      simp only [headSubst, Fin.append_left, MvPolynomial.degreeOf_X, ne, ite_false]
    · simp only [headSubst, Fin.append_right, MvPolynomial.degreeOf_C]
  · simp only [headSubst, Fin.append_left, MvPolynomial.degreeOf_X, ite_true, le_refl]

/-- **Fixing the head variables does not raise the degree** in a tail variable. -/
theorem degreeOf_atHead_le (r : Fin e → F128) (p : MvPolynomial (Fin (e + t)) F128)
    (k : Fin t) : (atHead r p).degreeOf k ≤ p.degreeOf (Fin.natAdd e k) := by
  refine degreeOf_aeval_le p _ k _ (fun i hi => ?_) ?_
  · refine Fin.addCases (fun j _ => ?_) (fun k' hk' => ?_) i hi
    · simp only [tailSubst, Fin.append_left, MvPolynomial.degreeOf_C]
    · have ne : k ≠ k' := fun h => hk' (congrArg (Fin.natAdd e) h.symm)
      simp only [tailSubst, Fin.append_right, MvPolynomial.degreeOf_X, ne, ite_false]
  · simp only [tailSubst, Fin.append_right, MvPolynomial.degreeOf_X, ite_true, le_refl]

/-- **The tail sum does not raise the degree** in a head variable. -/
theorem degreeOf_tailSum_le (p : MvPolynomial (Fin (e + t)) F128) (j : Fin e) :
    (tailSum p).degreeOf j ≤ p.degreeOf (Fin.castAdd t j) :=
  (MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun _ _ => degreeOf_atTail_le _ p j)

end PrefixBatch

/-! ## The prefix batch -/

/-- **The public data of a prefix batch**, from input claims of type `In` to output claims of type
`Out`. The native member runs over all `exit + tail` rounds; the gathers run over the first `exit`
rounds and leave at the exit message.
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::Mode::Prefix` (lines 13-24) -/
structure PrefixBatchSpec (In Out : Type) where
  /-- The number `e` of head rounds, before the exit message: Rust's `PrefixExit::exit`. -/
  exit : ℕ
  /-- The number `t` of tail rounds, after the exit message, in which the native member runs
  alone. -/
  tail : ℕ
  /-- The degree of the native polynomial in the variable of each round. -/
  degNat : Fin (exit + tail) → ℕ
  /-- The degree of the gathers' polynomial in the variable of each head round. -/
  degGath : Fin exit → ℕ
  /-- Every native degree is at least one, so every round has degree at least one. -/
  degNat_pos : ∀ j, 1 ≤ degNat j
  /-- The exit message: `c_native`, then whatever else the exit carries. -/
  SentExit : Type
  /-- The native claim `c_native` of the exit message: the running claim of the tail. -/
  nativeClaim : SentExit → F128
  /-- The values the prover sends after the tail. -/
  SentOut : Type
  /-- The native input claim `v_N`. -/
  natClaim : In → F128
  /-- The gathers' input claim `v_G`, the sum of the gathers' claims. -/
  gathClaim : In → F128
  /-- The native term `t_N`: the value of the native polynomial at the batch point that the sent
  values imply, without the coefficient `β`. -/
  natTerm : In → (Fin (exit + tail) → F128) → SentOut → F128
  /-- The output claims, from the input claims, the batch point `r`, the coefficients `β` and
  `α`, the exit message, the sent values and the residual `v_head − c_native`. -/
  makeOutput : In → (Fin (exit + tail) → F128) → F128 → F128 → SentExit → SentOut → F128 → Out

/-- **A prefix batch** over the committed data `O`: its public data, the native polynomial `N`,
the gathers' polynomial `G`, the values the honest prover sends, and what the input and output
claims say about the data. -/
structure PrefixBatch (O : OracleBundle) (In Out : Type) extends PrefixBatchSpec In Out where
  /-- The native polynomial `N` in all rounds. -/
  natSummand : In → O.Data → MvPolynomial (Fin (exit + tail)) F128
  /-- The gathers' polynomial `G` in the head rounds. -/
  gathSummand : In → O.Data → MvPolynomial (Fin exit) F128
  /-- The honest exit message, from the input claims, the head point, `β` and `α`: `c_native`
  carries `β`, and the gathers' shares after it carry `α`
  (`crates/binary-jolt-prover/src/stages/hosted.rs:624-643`). -/
  honestExit : In → (Fin exit → F128) → F128 → F128 → O.Data → SentExit
  /-- The honest values after the tail, from the input claims and the batch point. -/
  honestOut : In → (Fin (exit + tail) → F128) → O.Data → SentOut
  /-- The input claims are true of the committed data. -/
  Pre : In → O.Data → Prop
  /-- The output claims are true of the committed data. -/
  Post : Out → O.Data → Prop

namespace PrefixBatchSpec

variable {In Out : Type} (B : PrefixBatchSpec In Out)

/-- The degree of head round `j`: the larger of the native and the gathers' degree. -/
def headDeg (j : Fin B.exit) : ℕ :=
  max (B.degNat (Fin.castAdd B.tail j)) (B.degGath j)

/-- The degree of tail round `k`: the native degree. -/
def tailDeg (k : Fin B.tail) : ℕ :=
  B.degNat (Fin.natAdd B.exit k)

theorem headDeg_pos (j : Fin B.exit) : 1 ≤ B.headDeg j :=
  (B.degNat_pos _).trans (le_max_left _ _)

theorem tailDeg_pos (k : Fin B.tail) : 1 ≤ B.tailDeg k :=
  B.degNat_pos _

/-- The messages and challenges of the head rounds. -/
abbrev headSpec : OracleProtocolSpec :=
  Hosted.scheduledSumcheckProtocolSpec (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit

/-- The messages and challenges of the tail rounds. -/
abbrev tailSpec : OracleProtocolSpec :=
  Hosted.scheduledSumcheckProtocolSpec (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail

/-- The tail rounds, then the sent values. -/
abbrev tailThenSentSpec : OracleProtocolSpec :=
  B.tailSpec.append fun _ => OracleProtocolSpec.message B.SentOut fun _ => .done

/-- The exit message, the tail rounds and the sent values. -/
abbrev exitThenTailSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message B.SentExit fun _ => B.tailThenSentSpec

/-- The messages and challenges after the coefficients. -/
abbrev afterDrawSpec : OracleProtocolSpec :=
  B.headSpec.append fun _ => B.exitThenTailSpec

/-- **The messages and challenges of a prefix batch**: the coefficients `(β, α)`, the head
rounds, the exit message, the tail rounds, the sent values. -/
abbrev spec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 2 → F128) B.afterDrawSpec

/-- **The combined claim** `β v_N + α v_G`, with `β = c 0` and `α = c 1`. -/
def combinedClaim (x : In) (c : Fin 2 → F128) : F128 :=
  c 0 * B.natClaim x + c 1 * B.gathClaim x

/-- The errors of the tail rounds and the sent values: `deg / |F|` at each tail round. -/
def tailThenSentError : ChallengeNode oracleRoles B.tailThenSentSpec → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles B.tailSpec _
    (Hosted.scheduledRbrError (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail)
    fun _ _ => 0

/-- The errors after the exit message: those of the tail rounds. -/
def exitThenTailError : ChallengeNode oracleRoles B.exitThenTailSpec → ℝ≥0∞
  | ⟨.inl _, _⟩ => 0
  | ⟨.inr ⟨_, c⟩, h⟩ => B.tailThenSentError ⟨c, h⟩

/-- The errors after the coefficients: those of the head rounds, then of the tail rounds. -/
def afterDrawError : ChallengeNode oracleRoles B.afterDrawSpec → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles B.headSpec _
    (Hosted.scheduledRbrError (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit)
    fun _ => B.exitThenTailError

/-- **The error of each challenge**: `1 / |F|` at the coefficients, `max(degNat j, degGath j)/|F|`
at head round `j` and `degNat (e + k) / |F|` at tail round `k`. -/
def rbrError : ChallengeNode oracleRoles B.spec → ℝ≥0∞
  | ⟨.inl _, _⟩ => (Fintype.card F128 : ℝ≥0∞)⁻¹
  | ⟨.inr ⟨_, c⟩, h⟩ => B.afterDrawError ⟨c, h⟩

/-- **The total error of a prefix batch**: `1 / |F|` plus the degree of every round over `|F|`. -/
def errBound : ℝ≥0∞ :=
  (Fintype.card F128 : ℝ≥0∞)⁻¹ +
    (∑ j : Fin B.exit, (((B.headDeg j : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) +
      ∑ k : Fin B.tail, (((B.tailDeg k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞))

end PrefixBatchSpec

namespace PrefixBatch

open PrefixBatchSpec

variable {O : OracleBundle} {In Out : Type} (B : PrefixBatch O In Out)

/-- **The head polynomial** `P = β ∑_z N(·, z) + α G` in the head variables. -/
def headPoly (x : In) (c : Fin 2 → F128) (d : O.Data) : MvPolynomial (Fin B.exit) F128 :=
  MvPolynomial.C (c 0) * tailSum (B.natSummand x d) + MvPolynomial.C (c 1) * B.gathSummand x d

/-- **The tail polynomial** `β N(r_h, ·)` in the tail variables. -/
def tailPoly (x : In) (β : F128) (r : Fin B.exit → F128) (d : O.Data) :
    MvPolynomial (Fin B.tail) F128 :=
  MvPolynomial.C β * atHead r (B.natSummand x d)

/-- **The end of the batch after the tail**, at the head claim `h`, the exit message `ex` and the
tail claim `t`: the prover sends the values `sent`, the verifier checks `v' = β t_N` at the batch
point `r = (r_h, r_t)` and outputs the output claims with the residual `v_head − c_native`. -/
def afterTail (x : In) (c : Fin 2 → F128) (h : EvalClaim B.exit) (ex : B.SentExit)
    (t : EvalClaim B.tail) :
    Choreo .oracle (.base O) O Unit Unit Out
      (OracleProtocolSpec.message B.SentOut fun _ => .done) :=
  Choreo.send B.SentOut
    (fun _ d => pure ⟨B.honestOut x (Fin.append h.point t.point) d, ()⟩) fun sent =>
    checkThenOutput "terminal"
      (decide (t.value = c 0 * B.natTerm x (Fin.append h.point t.point) sent))
      (B.makeOutput x (Fin.append h.point t.point) (c 0) (c 1) ex sent
        (h.value - B.nativeClaim ex))

/-- **The batch after the head**, at the head claim `h`: the prover sends the exit message `ex`,
and the tail Sum-check over `β N(r_h, ·)` reduces `c_native` to the tail claim. -/
def afterHead (x : In) (c : Fin 2 → F128) (h : EvalClaim B.exit) :
    Choreo .oracle (.base O) O Unit Unit Out B.exitThenTailSpec :=
  Choreo.send B.SentExit (fun _ d => pure ⟨B.honestExit x h.point (c 0) (c 1) d, ()⟩)
    fun ex =>
    (sumcheckWithSchedule (B.tailPoly x (c 0) h.point) B.tailDeg ⟨B.nativeClaim ex⟩).bind
      (B.afterTail x c h ex)

/-- **The prefix batch.** The verifier draws `c = (β, α)`; the head Sum-check over the head
polynomial reduces the combined claim to `P(r_h) = v_head`, named `h`; the prover sends the exit
message `ex`; the tail Sum-check over `β N(r_h, ·)` reduces `c_native` to `β N(r_h, r_t) = v'`,
named `t`; the prover sends the values `sent`; the verifier checks `v' = β t_N` and outputs the
output claims with the residual `v_head − c_native` (`afterHead`, `afterTail`). -/
def script : Choreo.OracleScript In O Out O B.spec Unit Unit := fun x =>
  Choreo.challenge (Fin 2 → F128) fun c =>
    (sumcheckWithSchedule (B.headPoly x c) B.headDeg ⟨B.combinedClaim x c⟩).bind
      (B.afterHead x c)

/-- **The prefix batch as a stage**, from the input claims `B.Pre` to the output claims `B.Post`,
run by `B.script`, with the errors `rbrError` and the total `errBound`. `PrefixBatch.stage_cert`
certifies it when the polynomials satisfy `PrefixBatch.MemberFacts`. -/
def stage : Stage O In Out where
  spec := B.spec
  script := B.script
  Pre := B.Pre
  Post := B.Post
  err := B.rbrError
  errBound := B.errBound

/-- **The error of a prefix batch in closed form**:
`(1 + ∑_j max(degNat j, degGath j) + ∑_k degNat (e + k)) / |F|`, the coefficients charging
`1 / |F|`, head round `j` its degree and tail round `k` the native degree. -/
theorem stage_errBound :
    B.stage.errBound =
      (1 + ∑ j : Fin B.exit, (max (B.degNat (Fin.castAdd B.tail j)) (B.degGath j) : ℝ≥0∞) +
        ∑ k : Fin B.tail, (B.degNat (Fin.natAdd B.exit k) : ℝ≥0∞)) / Fintype.card F128 := by
  have q : (Fintype.card F128 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [stage, PrefixBatchSpec.errBound, headDeg, tailDeg, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul, add_mul, one_mul, add_assoc]


/-- **The transcript of a prefix batch**: the coefficients `c = (β, α)`, the transcript of the
head rounds, the exit message `ex`, the transcript of the tail rounds and the sent values. -/
def transcript (c : Fin 2 → F128) (head : OracleTranscript B.headSpec) (ex : B.SentExit)
    (tail : OracleTranscript B.tailSpec) (sent : B.SentOut) : OracleTranscript B.spec :=
  ⟨c, Generic.Transcript.append _ (fun _ => _) head
    ⟨ex, Generic.Transcript.append _ (fun _ => _) tail ⟨sent, ⟨⟩⟩⟩⟩

/-- **The verifier's checks**, in transcript order. On the coefficients `c = (β, α)`, the head
rounds, the exit message `ex`, the tail rounds and the sent values, let `r_h` and `v_head` be the
point and the final value of the head rounds decoded from the combined claim `β v_N + α v_G`, and
`r_t` and `v'` those of the tail rounds decoded from `c_native`, the native claim of `ex`. The
verifier makes the round checks of the head, then those of the tail, then the terminal check
`v' = β t_N` at the batch point `r = (r_h, r_t)`. It outputs the output claims at `r` with the
residual `v_head − c_native`, and keeps the committed data. The exit message adds no check: the
verifier never checks the gathers' part of `v_head`, which leaves the batch in the residual. Rust
reads the exit between the head and the tail rounds with no check and sets the residual to the
head's final value plus `c_native`
(`crates/binary-jolt-verifier/src/sumcheck/stream.rs:96-123`). -/
theorem eval_prefixBatch (x : In) (d : O.Data) (c : Fin 2 → F128)
    (head : OracleTranscript B.headSpec) (ex : B.SentExit) (tail : OracleTranscript B.tailSpec)
    (sent : B.SentOut) :
    (B.stage.script x).eval d (B.transcript c head ex tail sent) =
      let hr := decodeRounds (Finset.univ.sup B.headDeg) (degreeLeft B.headDeg) B.exit
        (B.combinedClaim x c) head
      let rh := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.headDeg) B.exit hr
      let vHead := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.headDeg) B.exit
        (B.combinedClaim x c) hr
      let tr := decodeRounds (Finset.univ.sup B.tailDeg) (degreeLeft B.tailDeg) B.tail
        (B.nativeClaim ex) tail
      let rt := Sumcheck.sumcheckChallenges F128 (Finset.univ.sup B.tailDeg) B.tail tr
      let v' := Sumcheck.sumcheckTarget F128 (Finset.univ.sup B.tailDeg) B.tail
        (B.nativeClaim ex) tr
      (roundChecks (Finset.univ.sup B.headDeg) B.exit (B.combinedClaim x c) hr ++
          (roundChecks (Finset.univ.sup B.tailDeg) B.tail (B.nativeClaim ex) tr ++
            [⟨"terminal", decide (v' = c 0 * B.natTerm x (Fin.append rh rt) sent)⟩]),
        B.makeOutput x (Fin.append rh rt) (c 0) (c 1) ex sent (vHead - B.nativeClaim ex), d) := by
  erw [Choreo.eval.eq_6, Choreo.eval_bind, eval_sumcheckWithSchedule]
  dsimp -zeta only
  erw [Choreo.eval.eq_3, Choreo.eval_bind, eval_sumcheckWithSchedule]
  rfl

end PrefixBatch

end BinaryJoltQed.Piop.Stages
