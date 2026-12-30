import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.SheetFoldCert

/-!
# The prologue of `spartan.outer` as draws in sequence

Before the batch of `spartan.outer` on RV64IM the verifier draws the challenges of the sparse
checks, block by block in opcode order (comparison, decoder, sign extension), then the auxiliary
coefficients `γ` (`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825`, `draw_in`, and
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:409-448`). The draws are, per
block, `τ, ξ, α, β` for a comparison (division and remainder), `c_Q, c_G` for a decoder (`REM`,
`REMW`) and `τ, ξ` for a sign extension (W words), then `γ`, one coefficient per nonterminal level
of the exponent schedule. The prover sends nothing in the prologue; Rust reads one grinding nonce
before it (`stream.rs:397-400`), which the stages do not model. Each draw is a one-draw stage that
turns a claim `Before` about the committed data into a claim `After` at the drawn challenge,
beside claims that it does not touch: the verifier checks nothing, and soundness asks that a false
`Before` give a true `After` only at few challenges.

A `DrawStep` is such a draw, given for every type of carried claims, with its certificate and its
error, and with the hosted group of the outer batch that reads its challenge (no member for a
sign extension, whose claim is a zero claim on the destination bits that no member hosts). The
prologue of `n` steps runs them in order on the claims `x` beside the vector of all draws, each
step writing its challenge into its slot (`prologueFrom`). Its error is the sum of the steps'
errors (`prologueFrom_errBound`).

## Main definitions

* `DrawStep`: one draw of the prologue and the hosted group that reads it.
* `PrologueState`, `prologueHolds`, `prologueStart`: the claims beside the draws, the claims after
  `k` steps, and the state before the first step.
* `claimsBesideDraw`, `setDraw`: the claims beside the draw of step `i`, and the state after
  it, with the challenge in its slot.
* `prologueFrom`: the last `m` steps in sequence.
* `prologueDrawError`: the error of step `i`.
* `prologueUnhosted`: the claims after the draws that no hosted member reads.

## Main statements

* `prologueFrom_cert`, `prologueFrom_pre`, `prologueFrom_post`: the steps in sequence are
  certified, from the claims before the first step to every claim after its draw.
* `prologueHolds_start`, `prologueHolds_iff`, `prologueHolds_write`: the claims before the
  first step, before step `i` and after step `i`.
* `prologueFrom_errBound`: the error is the sum of the steps' errors.
* `prologueHolds_iff_unhosted`: the claims after every draw are the hosted groups' input claims
  beside `prologueUnhosted`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open scoped ENNReal

/-- **One draw of the prologue of `spartan.outer`.** The verifier draws a challenge of type
`Challenge` and checks nothing; the prover sends nothing. For every type `S` of claims, read as
claims `f s : X` beside other claims `Carry`, the stage is certified from `Before (f s) ∧ Carry s`
to `After (f s) c ∧ Carry s` with error `loss`. The group is the hosted group of the outer batch
that reads the claims and the challenge; the claim after the draw gives its input claim. -/
structure DrawStep (O : OracleBundle) (X : Type) where
  /-- The type of the challenge that the verifier draws. -/
  Challenge : Type
  /-- The value of the step's slot before its draw. No claim reads it: the claims before the
  draw do not mention the challenge. -/
  initial : Challenge
  /-- The claim before the draw. -/
  Before : X → O.Data → Prop
  /-- The claim at the drawn challenge. -/
  After : X → Challenge → O.Data → Prop
  /-- The error of the draw. -/
  loss : ℝ≥0∞
  /-- The draw over claims `S`, read through `f`, beside the claims `Carry`. -/
  stage : ∀ {S : Type}, (S → X) → (S → O.Data → Prop) → Stage O S (WithValue S Challenge)
  /-- The input claims of the draw. -/
  pre : ∀ {S : Type} (f : S → X) (Carry : S → O.Data → Prop) s d,
    (stage f Carry).Pre s d ↔ Before (f s) d ∧ Carry s d
  /-- The output claims of the draw. -/
  post : ∀ {S : Type} (f : S → X) (Carry : S → O.Data → Prop) y d,
    (stage f Carry).Post y d ↔ After (f y.claims) y.value d ∧ Carry y.claims d
  /-- The draw is certified. -/
  cert : ∀ {S : Type} (f : S → X) (Carry : S → O.Data → Prop), (stage f Carry).Cert
  /-- The error of the draw is `loss`. -/
  errBound : ∀ {S : Type} (f : S → X) (Carry : S → O.Data → Prop),
    (stage f Carry).errBound = loss
  /-- The output claims of the hosted group. -/
  Out : Type
  /-- The hosted group that reads the claims and the challenge. -/
  group : HostedGroup O (X × Challenge) Out
  /-- The group satisfies its member facts. -/
  facts : group.MemberFacts
  /-- The group defers no member. -/
  undeferred : group.deferred = none
  /-- The part of the claim after the draw that no hosted member reads: `True` when the group
  reads the whole claim, the claim itself when no member hosts it. -/
  Unhosted : X → Challenge → O.Data → Prop
  /-- The claim after the draw is the group's input claim beside its unhosted part. -/
  after_iff : ∀ x c d, After x c d ↔ group.Pre (x, c) d ∧ Unhosted x c d

/-- The claim after the draw gives the group's input claim. -/
theorem DrawStep.group_pre {O : OracleBundle} {X : Type} (s : DrawStep O X) (x : X)
    (c : s.Challenge) (d : O.Data) (h : s.After x c d) : s.group.Pre (x, c) d :=
  ((s.after_iff x c d).mp h).1

variable {O : OracleBundle} {X : Type} {n : ℕ} (steps : Fin n → DrawStep O X)
  (Rest : X → O.Data → Prop)

/-- **The claims of the prologue beside its draws**: the claims `x`, and the challenge of each
step in its slot. -/
abbrev PrologueState : Type :=
  X × ((i : Fin n) → (steps i).Challenge)

/-- **The state before the first draw**: the claims `x` and every slot at its initial value. -/
def prologueStart (x : X) : PrologueState steps :=
  (x, fun i => (steps i).initial)

/-- **The claims after `k` steps**: the claim after the draw of each step before `k` at the
challenge in its slot, the claim before the draw of each later step, and `Rest`. -/
def prologueHolds (k : ℕ) (s : PrologueState steps) (d : O.Data) : Prop :=
  (∀ i : Fin n, i.val < k → (steps i).After s.1 (s.2 i) d) ∧
    (∀ i : Fin n, k ≤ i.val → (steps i).Before s.1 d) ∧ Rest s.1 d

/-- **The claims after the prologue that no hosted member reads**: the unhosted part of each
step's claim after its draw, at the challenge in its slot, and `Rest`. After the batch of
`spartan.outer` these are the only claims of the prologue still to be discharged; the hosted
groups reduce the rest to their output claims. -/
def prologueUnhosted (s : PrologueState steps) (d : O.Data) : Prop :=
  (∀ i : Fin n, (steps i).Unhosted s.1 (s.2 i) d) ∧ Rest s.1 d

/-- **The claims after every draw are the hosted groups' input claims beside the kept claims.**
The claims after `n` steps hold exactly when every step's group has true input claims at its
challenge and `prologueUnhosted` holds. -/
theorem prologueHolds_iff_unhosted (s : PrologueState steps) (d : O.Data) :
    prologueHolds steps Rest n s d ↔
      (∀ i, (steps i).group.Pre (s.1, s.2 i) d) ∧ prologueUnhosted steps Rest s d := by
  refine ⟨fun ⟨a, _, r⟩ => ⟨fun i => ((steps i).after_iff _ _ d |>.mp (a i i.isLt)).1,
    fun i => ((steps i).after_iff _ _ d |>.mp (a i i.isLt)).2, r⟩, fun ⟨g, u, r⟩ =>
    ⟨fun i _ => ((steps i).after_iff _ _ d).mpr ⟨g i, u i⟩,
      fun i h => absurd i.isLt (Nat.not_lt.mpr h), r⟩⟩

/-- **The claims beside the draw of step `i`**: those of `prologueHolds i` other than the claim
before step `i`. -/
def claimsBesideDraw (i : Fin n) (s : PrologueState steps) (d : O.Data) : Prop :=
  (∀ j : Fin n, j.val < i.val → (steps j).After s.1 (s.2 j) d) ∧
    (∀ j : Fin n, i.val < j.val → (steps j).Before s.1 d) ∧ Rest s.1 d

/-- The state after step `i`: its challenge written into its slot. -/
def setDraw (i : Fin n) (y : WithValue (PrologueState steps) (steps i).Challenge) :
    PrologueState steps :=
  (y.claims.1, Function.update y.claims.2 i y.value)

/-- **The last `m` steps in sequence**, steps `n − m` to `n − 1`; with no step the stage passes
the claims on. The first of the last `m + 1` steps is step `n − 1 − m`, the step `m` places from
the end (`Fin.rev`). -/
def prologueFrom : (m : ℕ) → m ≤ n → Stage O (PrologueState steps) (PrologueState steps)
  | 0, _ => passStage (prologueHolds steps Rest n)
  | m + 1, h =>
    ((steps (Fin.rev ⟨m, h⟩)).stage Prod.fst (claimsBesideDraw steps Rest (Fin.rev ⟨m, h⟩))).seq
      (prologueFrom m (Nat.le_of_succ_le h)) (setDraw steps (Fin.rev ⟨m, h⟩))

/-- **The claims before step `i`** are the claim before its draw beside the claims that the
draw carries (`claimsBesideDraw`). -/
theorem prologueHolds_iff (i : Fin n) (s : PrologueState steps) (d : O.Data) :
    prologueHolds steps Rest i.val s d ↔
      (steps i).Before s.1 d ∧ claimsBesideDraw steps Rest i s d := by
  refine ⟨fun ⟨a, b, r⟩ => ⟨b i le_rfl, a, fun j hj => b j hj.le, r⟩,
    fun ⟨bi, a, b, r⟩ => ⟨a, fun j hj => ?_, r⟩⟩
  rcases hj.lt_or_eq with hj | hj
  · exact b j hj
  · exact (Fin.ext hj : i = j) ▸ bi

/-- **The claims after step `i`**, once its challenge is in its slot, are the claim after its
draw at that challenge beside the claims that the draw carried. -/
theorem prologueHolds_write (i : Fin n) (y : WithValue (PrologueState steps) (steps i).Challenge)
    (d : O.Data) :
    prologueHolds steps Rest (i.val + 1) (setDraw steps i y) d ↔
      (steps i).After y.claims.1 y.value d ∧ claimsBesideDraw steps Rest i y.claims d := by
  have other (j : Fin n) (hj : j ≠ i) : (setDraw steps i y).2 j = y.claims.2 j :=
    Function.update_of_ne hj _ _
  have same : (setDraw steps i y).2 i = y.value := Function.update_self _ _ _
  refine ⟨fun ⟨a, b, r⟩ => ⟨same ▸ a i (Nat.lt_succ_self _), fun j hj => ?_,
    fun j hj => b j hj, r⟩,
    fun ⟨ai, a, b, r⟩ => ⟨fun j hj => ?_, fun j hj => b j hj, r⟩⟩
  · have := a j (by omega)
    rwa [other j (Fin.ne_of_lt hj)] at this
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [other j (Fin.ne_of_lt hj)]
      exact a j hj
    · obtain rfl : j = i := Fin.ext hj
      rw [same]
      exact ai

/-- **The input claims of the last `m` steps** are the claims after the first `n − m` steps. -/
theorem prologueFrom_pre : ∀ (m : ℕ) (h : m ≤ n) s d,
    (prologueFrom steps Rest m h).Pre s d ↔ prologueHolds steps Rest (n - m) s d
  | 0, _, _, _ => Iff.rfl
  | m + 1, h, s, d => ((steps _).pre _ _ s d).trans
    (prologueHolds_iff steps Rest (Fin.rev ⟨m, h⟩) s d).symm

/-- **The output claims of the last `m` steps** are the claims after all `n` steps. -/
theorem prologueFrom_post : ∀ (m : ℕ) (h : m ≤ n) s d,
    (prologueFrom steps Rest m h).Post s d ↔ prologueHolds steps Rest n s d
  | 0, _, _, _ => Iff.rfl
  | m + 1, h, s, d => prologueFrom_post m (Nat.le_of_succ_le h) s d

/-- **The steps in sequence are certified.** Each step is certified, and the claims after step
`i`, its claim at the challenge beside its carried claims, are the claims after `i + 1` steps
once the challenge is in its slot. -/
theorem prologueFrom_cert : ∀ (m : ℕ) (h : m ≤ n), (prologueFrom steps Rest m h).Cert
  | 0, _ => passStage_cert _
  | m + 1, h => by
    refine Stage.Cert.seq ((steps _).cert _ _) (prologueFrom_cert m (Nat.le_of_succ_le h))
      fun y d => ?_
    rw [(steps _).post, prologueFrom_pre]
    have e : n - m = (n - (m + 1)) + 1 := by omega
    rw [e]
    exact (prologueHolds_write steps Rest (Fin.rev ⟨m, h⟩) y d).symm

/-- The error of step `i`, `0` past the last step. -/
def prologueDrawError (i : ℕ) : ℝ≥0∞ :=
  if h : i < n then (steps ⟨i, h⟩).loss else 0

/-- **The error of the last `m` steps** is the sum of their errors. -/
theorem prologueFrom_errBound_Ico : ∀ (m : ℕ) (h : m ≤ n),
    (prologueFrom steps Rest m h).errBound = ∑ i ∈ Finset.Ico (n - m) n, prologueDrawError steps i
  | 0, _ => by rw [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]; rfl
  | m + 1, h => by
    have lt : n - (m + 1) < n := by omega
    change ((steps ⟨n - (m + 1), lt⟩).stage _ _).errBound +
      (prologueFrom steps Rest m (Nat.le_of_succ_le h)).errBound = _
    rw [(steps _).errBound, prologueFrom_errBound_Ico m, Finset.sum_eq_sum_Ico_succ_bot lt,
      prologueDrawError, dite_eq_left lt, show n - (m + 1) + 1 = n - m by omega]

/-- **The error of the prologue is the sum of the steps' errors.** -/
theorem prologueFrom_errBound :
    (prologueFrom steps Rest n le_rfl).errBound = ∑ i, (steps i).loss := by
  rw [prologueFrom_errBound_Ico, Nat.sub_self, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

/-- **The claims before the first step**: every step's claim before its draw, and `Rest`. -/
theorem prologueHolds_start (x : X) (d : O.Data) :
    prologueHolds steps Rest 0 (prologueStart steps x) d ↔
      (∀ i, (steps i).Before x d) ∧ Rest x d :=
  ⟨fun ⟨_, b, r⟩ => ⟨fun i => b i (Nat.zero_le _), r⟩,
    fun ⟨b, r⟩ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun i _ => b i, r⟩⟩

end BinaryJoltQed.Piop.Stages
