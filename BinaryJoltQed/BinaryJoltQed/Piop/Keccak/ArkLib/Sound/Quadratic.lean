import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Steps
import BinaryJoltQed.Piop.Keccak.Proofs.Opening.Tail
import BinaryJoltQed.Piop.Keccak.Proofs.Sumcheck
import BinaryJoltQed.Piop.Keccak.Proofs.Terminal

/-!
# One round of the quadratic sum-checks of the tail

The tail runs three sum-checks whose summands have degree at most two in each variable: the
middle slot, the four low instance bits and the slot bits. Each round sends two coefficients
and the verifier rebuilds the round polynomial with `quadRound`.

The claim after `k` rounds at the bound coordinates `r` is `QuadHolds f k r v`. It says that
`v` is the sum of `f` over the Boolean values of the coordinates that remain. A false claim
becomes true after one round for at most two challenges, since two distinct quadratics agree at
most twice.

## Main results

* `quadHolds_zero`, `quadHolds_end`: the claim before the first and after the last round.
* `quad_round`: one round makes a false claim true for at most a `2 / |F|` share of challenges.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [Field F] {n : ℕ}

/-- **The claim after `k` quadratic rounds.** The value `v` is the sum of `f` over the Boolean
values of the last `n - k` coordinates, with the first `k` at the challenges `r`. -/
def QuadHolds (f : (Fin n → F) → F) (k : ℕ) (r : Fin n → F) (v : F) : Prop :=
  v = ∑ b : Fin (2 ^ (n - k)), f (mixPoint k r b.val)

/-- Before any round the claim is the sum of `f` over the whole Boolean cube. -/
theorem quadHolds_zero (f : (Fin n → F) → F) (r : Fin n → F) (v : F) :
    QuadHolds f 0 r v ↔ v = ∑ b : Fin (2 ^ n), f (bitPoint F n b.val) := by
  have h (b : ℕ) : mixPoint 0 r b = bitPoint F n b := by
    funext i
    simp [mixPoint, bitPoint]
  change v = ∑ b : Fin (2 ^ n), f (mixPoint 0 r b.val) ↔ _
  simp only [h]

/-- After the last round the claim is the value of `f` at the challenges. -/
theorem quadHolds_end (f : (Fin n → F) → F) (r : Fin n → F) (v : F) :
    QuadHolds f n r v ↔ v = f r := by
  unfold QuadHolds
  rw [Fin.sum_univ_eq_sum_range (fun b => f (mixPoint n r b)), Nat.sub_self, pow_zero,
    Finset.sum_range_one, mix_full]

/-- The sum before round `k` is the sum after it at challenge zero plus the sum at one. -/
theorem quad_endpoints (f : (Fin n → F) → F) (k : Fin n) (r : Fin n → F) :
    ∑ b : Fin (2 ^ (n - k.val)), f (mixPoint k.val r b.val) =
      (∑ b : Fin (2 ^ (n - (k.val + 1))),
        f (mixPoint (k.val + 1) (Function.update r k 0) b.val)) +
      ∑ b : Fin (2 ^ (n - (k.val + 1))), f (mixPoint (k.val + 1) (Function.update r k 1) b.val) := by
  rw [split_suffix k (fun b => f (mixPoint k.val r b))]
  simp only [mixPoint_bit, Bool.false_eq_true, ↓reduceIte]

variable [Fintype F] [CharP F 2]

/-- **One quadratic round.** Let `f` have degree at most two in each variable. If the claim
before round `k` is false, the claim after it is true for at most a `2 / |F|` share of
challenges, whatever the two coefficients `c` are. -/
theorem quad_round {f : (Fin n → F) → F} (hf : TailQuadratic f) (k : Fin n) (r : Fin n → F)
    (v : F) (hx : ¬ QuadHolds f k r v) (c : Fin 2 → F) :
    uniformProb Finset.univ
        (fun x => QuadHolds f (k.val + 1) (Function.update r k x) (quadRound c x v)) ≤
      fieldShare F 2 := by
  have hq (b : Fin (2 ^ (n - (k.val + 1)))) : ∃ a₀ a₁ a₂ : F, ∀ x,
      f (mixPoint (k.val + 1) (Function.update r k x) b.val) = a₀ + a₁ * x + a₂ * x ^ 2 := by
    obtain ⟨a₀, a₁, a₂, h⟩ := hf (mixPoint (k.val + 1) r b.val) k
    exact ⟨a₀, a₁, a₂, fun x => by rw [mixPoint_update, h]⟩
  choose a₀ a₁ a₂ hq using hq
  have hsum (x : F) : ∑ b : Fin (2 ^ (n - (k.val + 1))),
      f (mixPoint (k.val + 1) (Function.update r k x) b.val) =
        (∑ b, a₀ b) + (∑ b, a₁ b) * x + (∑ b, a₂ b) * x ^ 2 := by
    simp only [hq, Finset.sum_add_distrib, Finset.sum_mul]
  have hv : v ≠ (∑ b, a₀ b) + ((∑ b, a₀ b) + (∑ b, a₁ b) + (∑ b, a₂ b)) := fun h =>
    hx (by unfold QuadHolds; rw [quad_endpoints, hsum, hsum, h]; ring)
  refine (uniformProb_mono fun x h => ?_).trans ((tailRound_collision c _ _ _ v hv).trans_eq ?_)
  · exact Eq.trans h (hsum x)
  · rw [fieldShare_eq, Nat.cast_ofNat]

/-- One quadratic round with a side condition `P` that the round leaves unchanged. -/
theorem quad_round_side {f : (Fin n → F) → F} (hf : TailQuadratic f) (P : Prop) (k : Fin n)
    (r : Fin n → F) (v : F) (hx : ¬ (QuadHolds f k r v ∧ P)) (c : Fin 2 → F) :
    uniformProb Finset.univ
        (fun x => QuadHolds f (k.val + 1) (Function.update r k x) (quadRound c x v) ∧ P) ≤
      fieldShare F 2 := by
  by_cases hp : P
  · exact (uniformProb_mono fun _ h => h.1).trans (quad_round hf k r v (fun h => hx ⟨h, hp⟩) c)
  · exact uniformProb_le_of_forall_not (fun _ h => hp h.2) _

end BinaryJoltQed.Piop.Keccak
