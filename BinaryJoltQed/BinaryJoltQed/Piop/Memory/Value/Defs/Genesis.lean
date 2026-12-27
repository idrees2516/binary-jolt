import BinaryJoltQed.Piop.Memory.Value.Defs.Records

/-!
# The genesis term of the value evaluation

The value evaluation compares the RAM at the end of the trace with the RAM at the start. The
genesis term is the evaluation of the starting RAM at the RAM point $(a_{\rm ram}, p)$. Rust adds
three scalars at that point.

* The public input evaluation, which the verifier computes from the input words.
* The advice evaluation $e$, when the proof carries advice. The advice reduction
  (`Piop/Memory/Advice`) checks $e$.
* The image evaluation. For a public program the verifier computes it from the image words. For a
  committed program it is the claim that the image batch (`Piop/Memory/Image`) checks.

Rust selects the image source by the program mode and rejects a mismatch. A proof that continues
from an earlier chunk replaces the whole term by a snapshot evaluation; continuations are not
modeled here.

## Main definitions

* `ImageSource`, `ImageSource.valueAt`: the two sources of the image evaluation.
* `genesisTerm`: the sum of the three scalars.
* `genesisAt`: the genesis term from the public input words, an image source and the optional
  advice evaluation.

## Main statements

* `mleAt_lift_xor`: evaluations of word arrays add over bitwise sum.
* `genesisAt_public`: for a public program without advice, the genesis term is the public
  initial-memory evaluation `initialMemoryAt`, the term of the value batch today.

The relations to the bit tables of the advice and the image are in
`Piop/Memory/Value/Proofs/Genesis.lean`.

## References

* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`.
* `value/val_evaluation.rs::RamValEvaluation::with_advice_eval`, `with_advice_eval`.
* `claims/val_evaluation.rs::RamValEvaluationSymbolic::input_expression`, `input_expression`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt)

/-! ## The genesis term -/

/-- **The source of the image evaluation** on a RAM of $2^a$ words. Rust selects it by the
program mode.
* `publicImage words`: a public program. The verifier evaluates the image words itself.
* `checkedClaim claim`: a committed program. The value is the claim of the image batch, which
  Rust uses only after checking that its point is the point of the value batch.

`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`;
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::checked_ram_initial_image` -/
inductive ImageSource (logKRam : ℕ) where
  /-- A public program, with its image words. -/
  | publicImage (words : Fin (2 ^ logKRam) → BitVec 64)
  /-- A committed program, with the claim of the image batch. -/
  | checkedClaim (claim : F128)

/-- **The image evaluation** at the RAM point $(a_{\rm ram}, p)$: the evaluation of the public
image words, or the checked claim of the image batch.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators` -/
def ImageSource.valueAt {logKRam : ℕ} : ImageSource logKRam → (Fin logKRam → F128) →
    (Fin 6 → F128) → F128
  | .publicImage words, aRam, p => mleAt aRam fun k => lift (words k) p
  | .checkedClaim claim, _, _ => claim

/-- **The genesis term**: the public input evaluation, plus the advice evaluation when there is
advice, plus the image evaluation. Rust adds the advice to the input evaluation
(`with_advice_eval`), and the relation adds the image opening to that sum (`input_expression`).
`advice` is `none` without advice and `some e` with it.
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::with_advice_eval`;
`claims/val_evaluation.rs::RamValEvaluationSymbolic::input_expression` -/
def genesisTerm (input : F128) (advice : Option F128) (image : F128) : F128 :=
  input + advice.getD 0 + image

/-- **The genesis term at the RAM point** $(a_{\rm ram}, p)$ of the value batch: the evaluation
of the public input words, the optional advice evaluation, and the image evaluation of `image`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators` -/
def genesisAt {logKRam : ℕ} (inputWords : Fin (2 ^ logKRam) → BitVec 64) (advice : Option F128)
    (image : ImageSource logKRam) (aRam : Fin logKRam → F128) (p : Fin 6 → F128) : F128 :=
  genesisTerm (mleAt aRam fun k => lift (inputWords k) p) advice (image.valueAt aRam p)

/-! ## Bitwise sums -/

/-- The word lift is additive over bitwise sum: in characteristic two, a set bit of both words
gives $1 + 1 = 0$, as their bitwise sum does. -/
private theorem lift_xor (a b : BitVec 64) (p : Fin 6 → F128) :
    lift (a ^^^ b) p = lift a p + lift b p := by
  simp only [lift, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;>
    simp [CharTwo.add_self_eq_zero]

/-- **Evaluations add over bitwise sum.** The evaluation of the bitwise sum of two word arrays is
the sum of their evaluations. Admission keeps the input, the image and the advice on disjoint
words, so their bitwise sum is the RAM that holds all three. -/
theorem mleAt_lift_xor {n : ℕ} (x y : Fin (2 ^ n) → BitVec 64) (aRam : Fin n → F128)
    (p : Fin 6 → F128) :
    (mleAt aRam fun k => lift (x k ^^^ y k) p) =
      (mleAt aRam fun k => lift (x k) p) + mleAt aRam fun k => lift (y k) p := by
  simp only [mleAt, lift_xor, ← Finset.sum_add_distrib, ← mul_add]

/-- **The public case is today's term.** For a public program without advice, whose initial RAM
is the bitwise sum of the image words and the input words, the genesis term is the public
initial-memory evaluation `initialMemoryAt`. -/
theorem genesisAt_public (config : ValueConfig) (inputWords imageWords : Fin (2 ^ config.logKRam) →
    BitVec 64) (hRam : ∀ k, config.pub.initialRam k = imageWords k ^^^ inputWords k)
    (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128) :
    genesisAt inputWords none (.publicImage imageWords) aRam p = initialMemoryAt config aRam p := by
  simp only [genesisAt, genesisTerm, ImageSource.valueAt, Option.getD_none, add_zero,
    initialMemoryAt, hRam, mleAt_lift_xor]
  exact add_comm _ _

end BinaryJoltQed.Piop.Memory.Value
