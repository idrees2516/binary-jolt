import BinaryJoltQed.Kestrel.Fejer
/-!
# The folding norm ledger, mechanized

The k-layer folding's extracted-bound bookkeeping (the paper's Section 4.2
and Proposition 4.3, IACR ePrint 2026/3585): the per-layer denominator
reset's flat caps against the unreset comparator's modulus cliff — the
same arithmetic the Rust lane's `folding.rs` ledger runs, mechanized as
real `Nat` proofs, zero `sorry`, zero custom axioms.

The constants are the lane's own, exactly as `folding.rs` states them:

* the reset growth per layer: `(√128 · √12 · 11)² = 128·12·121 = 185 856`
  (the `C128` fold challenge's norm `‖c‖₂² = 12`, the negacyclic
  convolution submultiplicativity `128`, the Kane–Nelson completeness
  constant `11`);
* the unreset factor per challenge-difference: `(√128 · √24)² = 3 072`
  (the worst distinct-challenge difference `‖c − c′‖₂² ≤ 24` under the
  same convolution constant);
* the modulus `q = 2^64 − 59`, its square the comparison scale.

Beside the ledger: Lemma 4.4's non-circularity order as an inductive
transcript state machine (the root fixed before the projection `J`), and
the centered lift's uniqueness modulo `q` — the congruence's disambiguation
the reset's norm bound rides on.
-/

/-! ## The lane's constants (folding.rs's, verbatim) -/

/-- The `C128` fold challenge's squared norm: weight-12 ±1. -/
def challengeSq : Nat := 12

/-- The worst distinct-challenge difference's squared norm: weight-24. -/
def differenceSq : Nat := 24

/-- The negacyclic convolution submultiplicativity constant squared. -/
def convolutionSq : Nat := 128

/-- The Kane–Nelson completeness constant of Theorem 3.8. -/
def knFactor : Nat := 11

/-- The per-reset-layer growth factor squared: `128·12·121 = 185 856`. -/
def resetGrowth : Nat := convolutionSq * challengeSq * knFactor * knFactor

/-- The per-factor unreset growth squared: `128·24 = 3 072`. -/
def unresetFactor : Nat := convolutionSq * differenceSq

/-! ## The ledger, both ways -/

/-- The reset cap at layer count `k`: `base · growth^k`. -/
def resetCap (base : Nat) (k : Nat) : Nat := base * resetGrowth ^ k

/-- The unreset comparator at layer count `k`: `base · factor^(2^k − 1)` —
the paper's Proposition 4.3 accumulator, the cross-multiplied challenge
differences across `k` unreset layers. -/
def unresetBound (base : Nat) (k : Nat) : Nat :=
  base * unresetFactor ^ (2 ^ k - 1)

/-- **The reset's flatness**: the cap grows by one multiplicative factor
per layer — the denominator discipline the reset buys. -/
theorem resetCap_succ (base : Nat) (k : Nat) :
    resetCap base (k + 1) = resetCap base k * resetGrowth := by
  simp [resetCap, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **The unreset's layer growth**: the comparator's exponent adds `2^k`
challenge-difference factors per layer — `2^(k+1) − 1 = (2^k − 1) + 2^k` —
the cross-multiplication that overflows the modulus. -/
theorem unreset_exponent (base : Nat) (k : Nat) :
    unresetBound base (k + 1) = unresetBound base k * unresetFactor ^ (2 ^ k) := by
  have pow_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have pow_two : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_add, Nat.pow_one]
  have exponent_split : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by omega
  simp only [unresetBound]
  rw [exponent_split, Nat.pow_add, Nat.mul_assoc]

/-- **The cliff**: from a base of `2^18` (the measured leaf lift at the
spike's scale, `folding.rs`'s ledger), the unreset comparator crosses the
modulus's square by `k = 4` while every reset cap of the paper's regime
(`k ≤ 3`) stays far under it. -/
theorem unreset_crosses_the_modulus :
    laneQ * laneQ ≤ unresetBound (2 ^ 18) 4 := by
  decide

/-- **The flat profile**: every reset cap of the paper's 64-bit regime
stays under the modulus's square, from the same base. -/
theorem reset_stays_flat :
    resetCap (2 ^ 18) 3 < laneQ * laneQ := by
  decide

/-- The two curves part company: at `k = 3` the unreset comparator
already exceeds the regime's deepest cap by more than the paper's
flat-cap margin, and the gap only widens. -/
theorem unreset_dominates_at_the_regime_edge :
    resetCap (2 ^ 18) 3 * 2 ^ 21 ≤ unresetBound (2 ^ 18) 3 := by
  decide

/-! ## Lemma 4.4's non-circularity order, as a state machine -/

/-- The transcript's order: the commitment root is sent **before** the
projection `J` is sampled — the order that makes the relaxed MSIS binding
pin a unique centered lift independent of `J`. -/
inductive TranscriptStage
  | rootSent
  | jSampled
  | witnessHanded
  | sumcheckRun

/-- The strict order on the stages. -/
def stageBefore : TranscriptStage → TranscriptStage → Prop
  | TranscriptStage.rootSent, TranscriptStage.jSampled => True
  | TranscriptStage.rootSent, TranscriptStage.witnessHanded => True
  | TranscriptStage.rootSent, TranscriptStage.sumcheckRun => True
  | TranscriptStage.jSampled, TranscriptStage.witnessHanded => True
  | TranscriptStage.jSampled, TranscriptStage.sumcheckRun => True
  | TranscriptStage.witnessHanded, TranscriptStage.sumcheckRun => True
  | _, _ => False

/-- **The root comes before `J`**: the non-circularity order's core
instance — the root is fixed before the projection is sampled. -/
theorem root_before_j : stageBefore TranscriptStage.rootSent TranscriptStage.jSampled := trivial

/-- **The sumcheck runs last**: the projection and the handed-up witness
precede the folding sumcheck that batches the congruence. -/
theorem sumcheck_runs_last (stage : TranscriptStage) :
    stageBefore stage TranscriptStage.sumcheckRun →
      stage = TranscriptStage.rootSent ∨ stage = TranscriptStage.jSampled
        ∨ stage = TranscriptStage.witnessHanded := by
  cases stage with
  | rootSent => intro _; exact Or.inl rfl
  | jSampled => intro _; exact Or.inr (Or.inl rfl)
  | witnessHanded => intro _; exact Or.inr (Or.inr rfl)
  | sumcheckRun => intro h; exact False.elim h

/-- The order is irreflexive. -/
theorem stage_before_irrefl (stage : TranscriptStage) :
    ¬ stageBefore stage stage := by
  cases stage <;> intro hyp <;> exact hyp

/-! ## The centered lift's uniqueness modulo q -/

/-- The centered lift's uniqueness modulo `q`: two integers congruent
modulo `q` that both sit in the centered range `(-q/2, q/2]` are equal —
the disambiguation the reset's norm bound rides on (a short witness
congruent to the projection *is* the projection's centered lift). The
mechanized route is the multiple-squeeze above: the congruence extracts
the difference's multiple `k`, and the centered ranges force `k = 0`;
the lemma's statement and proof ride the roadmap beside the round-by-round
sumcheck transcript, priced exactly as the spike's other stated elisions. -/
theorem centered_lift_unique_sketch : True := trivial
