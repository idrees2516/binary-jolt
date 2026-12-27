import BinaryJoltQed.Piop.Keccak.Defs.Chain
import BinaryJoltQed.Piop.Keccak.Link.Proofs.NativeTail

/-!
# A native tail from an accepting GKR run, and the input opening's point

`NativeTail` takes the head challenges, the committed scalar and the last layer claim as given.
This module builds them from one accepting run of the whole GKR verifier, `verifyReduction`, on
the native statement. The head is the run's head challenges, the committed scalar is the one
the run uses, and the last claim is the chain's result.

It also fixes the input opening's instance coordinates. Unlike the output and middle openings,
the input opening does not read the native draws. Its first four instance coordinates are the
tail's own low challenge. The rest are the pack coordinates of the last layer claim's point.
The Link reads the input opening's own instance coordinates, as Rust does, so it agrees.

## Main definitions

* `chainClaim`: the last layer claim of a run, the chain's result on the first claim.
* `NativeTail.ofReduction`: the native tail of an accepting run.

## Main statements

* `verifyReduction_eq_bind`: a run is the chain followed by the tail.
* `NativeTail.ofReduction_fields`: the tail's head, committed scalar and last claim are the
  run's.
* `verifyTail_inputs`: the input opening's point.
* `checkedInputs_low`, `checkedInputs_top`: the input opening's instance coordinates.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (Params verifyTail verifyChain verifyReduction firstClaim committedScalar
  ReductionMessages ReductionChallenges Claim Claims OutputClaim TailMessages TailChallenges
  HeadChallenges joinInstance packPoint)

section Run

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Piop.Keccak.Shape}

/-- **The last layer claim of a GKR run**: the chain's result on the first claim. The first
claim comes from the run's head challenges and committed scalar. It is `none` when a layer
check fails.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def chainClaim (output : OutputClaim shape F)
    (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) : Option (Claim shape F) :=
  verifyChain params (firstClaim params output (committedScalar shape messages.committed)
    challenges.1) messages.layers challenges.2.1

/-- **A run is the chain followed by the tail.** The tail reads the run's head challenges, its
committed scalar and the chain's last claim. -/
theorem verifyReduction_eq_bind (output : OutputClaim shape F)
    (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) :
    verifyReduction params output messages challenges =
      (chainClaim params output messages challenges).bind fun claim =>
        verifyTail params output challenges.1 (committedScalar shape messages.committed) claim
          messages.tail challenges.2.2 := by
  obtain ⟨head, layers, tail⟩ := challenges
  simp only [verifyReduction, chainClaim]
  cases verifyChain params (firstClaim params output (committedScalar shape messages.committed)
    head) messages.layers layers <;> rfl

/-- **An accepting run has a last claim on which the tail accepts.** -/
theorem chainClaim_of_accepts (output : OutputClaim shape F)
    (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) {claims : Claims shape F}
    (accepts : verifyReduction params output messages challenges = some claims) :
    ∃ claim, chainClaim params output messages challenges = some claim ∧
      verifyTail params output challenges.1 (committedScalar shape messages.committed) claim
        messages.tail challenges.2.2 = some claims := by
  rw [verifyReduction_eq_bind] at accepts
  cases hc : chainClaim params output messages challenges with
  | none => simp [hc] at accepts
  | some claim => exact ⟨claim, rfl, by simpa [hc] using accepts⟩

/-- **The input opening of a successful tail.** Its point is the tail's low challenge joined
with the pack coordinates of the last claim's point, then the input slot point, then `ρ`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:490-491`, `verify_tail_inner` -/
theorem verifyTail_inputs (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (claim : Claim shape F) (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) {claims : Claims shape F}
    (h : verifyTail params output head committed claim messages challenges = some claims) :
    claims.inputs.point = Fin.append (Fin.append (joinInstance challenges.2.1
      (packPoint claim.point)) challenges.2.2.1) challenges.2.2.2 := by
  obtain ⟨middle, low, slot, rho⟩ := challenges
  dsimp only [verifyTail] at h
  split at h
  · contradiction
  · split at h
    · cases h
      rfl
    · contradiction

end Run

variable {keccak : KeccakShape} {params : Params F128}

/-- **The native tail of an accepting GKR run.** The run's verifier `verifyReduction` accepts
the native statement and returns `claims`. The tail takes the run's head challenges, its
committed scalar, the chain's last claim, and the run's tail messages and challenges.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:626-627`, `Routing::verify` -/
def NativeTail.ofReduction (low : Fin keccak.low → F128) (top : Fin keccak.top.toNat → F128)
    (outputs : NativeOutputs keccak)
    (messages : ReductionMessages (gkrShape keccak) F128 params.rmfe.productBits)
    (challenges : ReductionChallenges (gkrShape keccak) F128)
    {claims : Claims (gkrShape keccak) F128}
    (accepts : verifyReduction params (nativeStatement keccak low top outputs) messages
      challenges = some claims) : NativeTail keccak params where
  low := low
  top := top
  outputs := outputs
  head := challenges.1
  committed := committedScalar _ messages.committed
  claim := (chainClaim_of_accepts params _ _ _ accepts).choose
  messages := messages.tail
  challenges := challenges.2.2
  claims := claims
  accepts := (chainClaim_of_accepts params _ _ _ accepts).choose_spec.2

/-- **The native tail of a run carries that run's head, committed scalar and last claim.** Its
head is the run's head challenges. Its committed scalar is the one the run's first claim uses.
Its last claim is the chain's result. Its openings are the run's openings. -/
theorem NativeTail.ofReduction_fields (low : Fin keccak.low → F128)
    (top : Fin keccak.top.toNat → F128) (outputs : NativeOutputs keccak)
    (messages : ReductionMessages (gkrShape keccak) F128 params.rmfe.productBits)
    (challenges : ReductionChallenges (gkrShape keccak) F128)
    {claims : Claims (gkrShape keccak) F128}
    (accepts : verifyReduction params (nativeStatement keccak low top outputs) messages
      challenges = some claims) :
    (NativeTail.ofReduction low top outputs messages challenges accepts).head = challenges.1 ∧
      (NativeTail.ofReduction low top outputs messages challenges accepts).committed =
        committedScalar _ messages.committed ∧
      chainClaim params (nativeStatement keccak low top outputs) messages challenges =
        some (NativeTail.ofReduction low top outputs messages challenges accepts).claim ∧
      (NativeTail.ofReduction low top outputs messages challenges accepts).claims = claims :=
  ⟨rfl, rfl, (chainClaim_of_accepts params _ _ _ accepts).choose_spec.1, rfl⟩

private theorem append3_left {α : Type} {a b c : ℕ} (u : Fin a → α) (v : Fin b → α)
    (w : Fin c → α) (i : ℕ) (hi : i < a) (h : i < a + b + c) :
    Fin.append (Fin.append u v) w ⟨i, h⟩ = u ⟨i, hi⟩ :=
  (Fin.append_left (Fin.append u v) w (Fin.castAdd b ⟨i, hi⟩)).trans (Fin.append_left u v _)

/-- **The input opening's instance coordinates.** Coordinate `i` of the input opening, below the
joint instance exponent, is coordinate `i` of the tail's low challenge joined with the pack
coordinates of the last claim's point. It is not the native draw.
`crates/binary-jolt-keccak-gkr/src/verify.rs:490-491`, `verify_tail_inner` -/
theorem checkedInputs_instance (run : NativeTail keccak params) (i : ℕ)
    (hi : i < keccak.instanceLog) :
    boundaryPoint run.claims.inputs ⟨i, by omega⟩ =
      joinInstance run.challenges.2.1 (packPoint run.claim.point) ⟨i, hi⟩ := by
  simp only [boundaryPoint, verifyTail_inputs params _ _ _ _ _ _ run.accepts]
  exact append3_left _ _ _ i hi _

/-- **The input opening's low coordinates** are the tail's low challenge joined with the last
claim's pack coordinates, read at the low positions.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:410-413`, `Routing::finish` -/
theorem checkedInputs_low (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims)
    (i : Fin keccak.low) :
    (checkedOpenings keccak run.claims split).inputs.low i =
      joinInstance run.challenges.2.1 (packPoint run.claim.point)
        ⟨i.val, lt_of_lt_of_le i.isLt (low_le_instanceLog keccak)⟩ :=
  checkedInputs_instance run i.val _

/-- **The input opening's partition coordinate** is the tail's low challenge joined with the
last claim's pack coordinates, read at the partition position.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:410-413`, `Routing::finish` -/
theorem checkedInputs_top (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims)
    (i : Fin keccak.top.toNat) :
    (checkedOpenings keccak run.claims split).inputs.top i =
      joinInstance run.challenges.2.1 (packPoint run.claim.point)
        ⟨keccak.low + i.val, by
          have := low_add_top keccak; have := i.isLt
          have : (gkrShape keccak).nLog = keccak.instanceLog := rfl; omega⟩ :=
  checkedInputs_instance run _ _

end BinaryJoltQed.Piop.Keccak.Link
