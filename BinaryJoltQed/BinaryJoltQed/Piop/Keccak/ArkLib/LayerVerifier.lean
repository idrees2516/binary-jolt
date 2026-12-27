import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# The verifier of a Keccak layer does not read the honest prover

`keccakLayerWith params k honest` is one Keccak GKR layer whose honest party sends the messages of
`honest`. The verifier's checks and challenges do not read `honest`. This file proves that every
choice of `honest` gives the same oracle verifier. So `keccakLayer` and every other instance of
`keccakLayerWith` share one verifier, and a soundness theorem for one holds for all.

An oracle verifier of a script reads only its public part (`Choreo.toPublic`), which forgets the
prover's message functions. The proof shows that the public parts agree, step by step.

## Main statements

* `toPublic_repeatUp_congr`: loops whose rounds and tails have equal public parts have equal
  public parts.
* `toPublic_sumcheckRounds`: the public part of the sum-check rounds does not read the prover.
* `toPublic_keccakLayerWith`: the public part of a layer does not read the prover.
* `oracleVerifier_keccakLayerWith`: the verifier of a layer does not read the prover.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo

section Loop

variable {m : Mode} {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- **Loops with the same public rounds have the same public part.** Suppose two loops of `n`
rounds have rounds with equal public parts, and tails with equal public parts. Then the loops have
equal public parts, on every input statement. The provers of the two loops may differ. -/
theorem toPublic_repeatUp_congr (n : ℕ) : ∀ {q : m.Tree}
    (body body' : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail tail' : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q),
    (∀ i x, (body i x).toPublic = (body' i x).toPublic) →
    (∀ x, (tail x).toPublic = (tail' x).toPublic) →
    ∀ x, (repeatUp n body tail x).toPublic = (repeatUp n body' tail' x).toPublic := by
  induction n with
  | zero => exact fun _ _ _ _ _ ht x => ht x
  | succ n ih =>
    intro q body body' tail tail' hb ht x
    refine ih (fun i => body i.castSucc) (fun i => body' i.castSucc) _ _
      (fun i y => hb i.castSucc y) (fun y => ?_) x
    rw [toPublic_bind, toPublic_bind, hb (Fin.last n) y]
    simp only [ht]

end Loop

variable {F : Type} [Field F]

/-- **The public part of the sum-check rounds does not read the prover.** Two runs of the rounds
that differ only in the honest coefficients `honest` and `honest'` have equal public parts. -/
theorem toPublic_sumcheckRounds {M : Type} (B : OracleBundle) (n : ℕ)
    (step : Fin n → M → F → F → F) (honest honest' : B.Data → Fin n → (Fin n → F) → M)
    (start : F) :
    (sumcheckRounds B n step honest start).toPublic =
      (sumcheckRounds B n step honest' start).toPublic := by
  simp only [sumcheckRounds]
  refine toPublic_repeatUp_congr n _ _ _ _ (fun i x => ?_) (fun x => ?_) _ <;> rfl

variable [DecidableEq F] (params : Params F) {shape : Shape} (k : Fin shape.depth)

/-- **The public part of a Keccak layer does not read the prover.** Two instances of
`keccakLayerWith` that differ only in the honest prover have equal public parts on every layer
state. -/
theorem toPublic_keccakLayerWith
    (honest honest' : LayerState shape F → KeccakTables →
      LayerProver shape F params.rmfe.productBits)
    (state : LayerState shape F) :
    (keccakLayerWith params k honest state).toPublic =
      (keccakLayerWith params k honest' state).toPublic := by
  simp only [keccakLayerWith, toPublic_bind]
  refine congrArg (Public.bindPath _) (funext fun _ => funext fun opened => ?_)
  refine congrArg₂ Public.bindPath (toPublic_sumcheckRounds _ _ _ _ _ _)
    (funext fun _ => funext fun pack => ?_)
  exact congrArg₂ Public.bindPath (toPublic_sumcheckRounds _ _ _ _ _ _)
    (funext fun _ => funext fun positions => rfl)

/-- **The verifier of a Keccak layer does not read the prover.** Every honest prover gives
`keccakLayerWith params k` the same oracle verifier. In particular `keccakLayer` has the verifier
of every other instance, and a soundness theorem about one verifier holds for all of them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem oracleVerifier_keccakLayerWith
    (honest honest' : LayerState shape F → KeccakTables →
      LayerProver shape F params.rmfe.productBits) :
    oracleVerifier (keccakLayerWith params k honest) =
      oracleVerifier (keccakLayerWith params k honest') :=
  oracleVerifier_eq_of_toPublic_eq _ _ (toPublic_keccakLayerWith params k honest honest')

end BinaryJoltQed.Piop.Keccak
