import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Host.Mirrors
import BinaryJoltQed.Piop.Memory.Image.Proofs.Security

/-!
# The image batch and the claim it returns

The image batch starts with the prover's claim $v$ of the image value at the point $(a, r)$.
A later batch uses $v$ in its own claim. So the useful statement is relative to that claim.

Let `carried point v data` be the claim of the later batch when the image value at `point` is
$v$. If it holds with the true value before the batch, then after the batch it holds with the
returned value $v$, up to the errors of the image reduction. The output also carries the point,
and the 128 partial claims that the static opening checks.

## Main definitions

* `imageBatchInput`, `imageCarriedClaim`: the inputs of the batch and of the image reduction.
* `imageCarriedHonest`, `imageCarriedOutput`: the honest and the checked outputs.

## Main statements

* `imageReduction_output`, `imageBatch_output`: every run returns the input point and the
  committed data unchanged. The reduction also returns its input claim.
* `imageReduction_carried_secure`, `imageBatch_secure`: completeness and soundness with a carried
  claim, in the form of `Hosted.Secure`.
* `imageBatch_complete`, `imageBatch_round_by_round_sound`, `imageBatch_knowledge_sound`: the
  ArkLib statements. An honest run returns the true value at the input point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Image

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor Hosted
open BinaryJoltQed.Verifier.Transcript
open Bytecode.HostComposition

variable {O : OracleBundle} {shape : ImageShape}

/-! ### Languages -/

/-- **The point of an output**: its RAM address point $a$ and its word-bit point $r$. -/
def ImageOutput.point (output : ImageOutput shape) : ImagePoint shape :=
  ⟨output.addressPoint, output.bitPoint⟩

/-- **The inputs of the image batch.** The carried claim holds at the point with the true image
value (`imageClaimValue`).

How to read the Lean: `carried point v data` is the claim of a later batch when the image value
at `point` is $v$. For example, the memory value claim with $v$ as the initial image. -/
def imageBatchInput (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) : Set (ImagePoint shape × O.Data) :=
  {input | carried input.1 (imageClaimValue view input.1 input.2) input.2}

/-- **The inputs of the image reduction with a carried claim**: the input claim is the true value,
and the carried claim holds with it. -/
def imageCarriedClaim (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) :
    Set ((ImagePoint shape × F128) × O.Data) :=
  {input | input.1.2 = imageClaimValue view input.1.1 input.2 ∧
    carried input.1.1 input.1.2 input.2}

/-- **The honest outputs with a carried claim.** The output claim is the true value at the output
point. The carried claim holds with it, and the reported column values are true. -/
def imageCarriedHonest (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) : Set (ImageOutput shape × O.Data) :=
  {output | output.1.claim = imageClaimValue view output.1.point output.2 ∧
    carried output.1.point output.1.claim output.2 ∧ output ∈ imageHonestOutput view}

/-- **The checked outputs with a carried claim.** The carried claim holds at the output point with
the output claim, and the 128 partial claims are true. The static opening checks the partials. -/
def imageCarriedOutput (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) : Set (ImageOutput shape × O.Data) :=
  {output | carried output.1.point output.1.claim output.2 ∧ output ∈ imagePartialOutput view}

/-- **The round-by-round error of the image batch**: $0$ for the prover's claim, then the errors
of the image reduction (`imageRoundError`). -/
def imageBatchError (shape : ImageShape) :
    ChallengeNode oracleRoles (imageBatchProtocolSpec shape) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.done)
    (fun _ => imageProtocolSpec shape) (fun _ => 0) fun _ => imageRoundError shape

/-! ### What every run returns -/

/-- **The image reduction returns its input.** On every input, oracle data and transcript, the
output point is the input point, the output claim is the input claim, and the data is unchanged.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
theorem imageReduction_output (view : ImageView O shape) (input : ImagePoint shape × F128)
    (data : O.Data) (tr : OracleTranscript (imageProtocolSpec shape)) :
    ((imageReduction view input).eval data tr).2.1.point = input.1 ∧
      ((imageReduction view input).eval data tr).2.1.claim = input.2 ∧
      ((imageReduction view input).eval data tr).2.2 = data := by
  let host := hostProtocolSpec (imageNativeShape shape) []
  rw [← Generic.Transcript.append_split host (fun _ => columnProtocolSpec) tr]
  unfold imageReduction
  erw [Choreo.eval_bind]
  have hd := Bytecode.host_data (imageNative view input.1) noMembers (fun _ => input.2) data
    (Generic.Transcript.split host (fun _ => columnProtocolSpec) tr).1
  generalize (Generic.Transcript.split host (fun _ => columnProtocolSpec) tr).2 = tr₂
  obtain ⟨columnPoint, ⟨⟩⟩ := tr₂
  revert hd
  generalize (hostProtocol (imageNative view input.1) noMembers (fun _ => input.2)).eval data
    (Generic.Transcript.split host (fun _ => columnProtocolSpec) tr).1 = H
  obtain ⟨cs, hostOut, d⟩ := H
  intro hd
  dsimp only at hd
  subst hd
  exact ⟨rfl, rfl, rfl⟩

/-- **The image batch returns its input point.** On every input point, oracle data and
transcript, the output point is the input point, and the data is unchanged.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageBatch_output (view : ImageView O shape) (point : ImagePoint shape) (data : O.Data)
    (tr : OracleTranscript (imageBatchProtocolSpec shape)) :
    ((imageBatch view point).eval data tr).2.1.point = point ∧
      ((imageBatch view point).eval data tr).2.2 = data := by
  obtain ⟨claim, rest⟩ := tr
  have h := imageReduction_output view (point, claim) data rest
  exact ⟨h.1, h.2.2⟩

/-! ### Security with a carried claim -/

/-- **The image reduction carries a claim.** For every carried claim:
* completeness: from a true input claim with which the carried claim holds, the honest run
  returns the same point and claim, and the column values are true (`imageCarriedHonest`);
* soundness: from a false input, the verifier accepts with the carried claim at the output and
  true partials only after a bad challenge, with the errors of `imageRoundError`.

A false input either has a false claim, which `imageReduction_secure` covers, or fails the carried
claim, which the output repeats unchanged (`imageReduction_output`). -/
theorem imageReduction_carried_secure (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) :
    Secure (deferralCount ([] : List MemberShape) ≤ 1) (imageReduction view)
      (imageCarriedClaim view carried) (imageCarriedHonest view carried)
      (imageCarriedOutput view carried) (imageRoundError shape) := by
  have base := imageReduction_secure (O := O) view
  refine ⟨fun hok => ?_, ?_⟩
  · rintro x w ⟨hclaim, hcarried⟩ obs hobs
    obtain ⟨hacc, hout⟩ := base.complete hok x w hclaim obs hobs
    have hrun :=
      Choreo.jointRunAux_claim_eq_evalClaim (imageReduction view x.1) w x.2 true obs hobs
    have key : obs.2.1.1.1.point = x.1.1 ∧ obs.2.1.1.1.claim = x.1.2 ∧ obs.2.1.1.2 = x.2 := by
      rw [hrun]
      exact imageReduction_output view x.1 x.2 obs.1
    obtain ⟨hp, hc, hd⟩ := key
    refine ⟨hacc, ?_⟩
    show obs.2.1.1.1.claim = imageClaimValue view obs.2.1.1.1.point obs.2.1.1.2 ∧
      carried obs.2.1.1.1.point obs.2.1.1.1.claim obs.2.1.1.2 ∧
      obs.2.1.1 ∈ imageHonestOutput view
    rw [hp, hc, hd]
    exact ⟨hclaim, hcarried, hout⟩
  · refine verifier_of_soundAt fun x d => ?_
    have h := soundAt_of_verifier base.sound x d
    by_cases hc : carried x.1 x.2 d
    · exact h.mono (fun hx => ⟨hx, hc⟩) fun tr hv => ⟨hv.1, hv.2.2⟩
    · refine SoundAt.direct fun tr hv => (hc ?_).elim
      have hcar : carried ((imageReduction view x).eval d tr).2.1.point
          ((imageReduction view x).eval d tr).2.1.claim
          ((imageReduction view x).eval d tr).2.2 := hv.2.1
      obtain ⟨hp, hcl, hd⟩ := imageReduction_output view x d tr
      rw [hp, hcl, hd] at hcar
      exact hcar

/-- **The image batch carries a claim**, in the composable form of `Hosted.Secure`. For every
carried claim:
* completeness: if the carried claim holds with the true value, the honest prover sends that
  value, the verifier accepts, and the output holds `imageCarriedHonest`;
* soundness: if the carried claim fails with the true value, the verifier accepts with the carried
  claim at the sent value and true partials only after a bad challenge.

So a later batch may replace the true image value by the returned claim, at the cost of
`imageBatchError`. The side condition `deferralCount [] ≤ 1` holds, since there is no member.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageBatch_secure (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) :
    Secure (deferralCount ([] : List MemberShape) ≤ 1) (imageBatch view)
      (imageBatchInput view carried) (imageCarriedHonest view carried)
      (imageCarriedOutput view carried) (imageBatchError shape) := by
  refine Secure.send (mid := imageCarriedClaim view carried) (imageClaimValue view)
    (fun _ _ hx => ⟨rfl, hx⟩) (fun x y d h => ?_) (imageReduction_carried_secure view carried)
  obtain ⟨hy, h⟩ := h
  dsimp only at hy h
  show carried x (imageClaimValue view x d) d
  rw [← hy]
  exact h

/-- **Completeness of the image batch with error 0.** If the carried claim holds with the true
value, the honest prover makes the verifier accept. The output claim is then the true value at
the input point (`imageBatch_output`), and the column values are true. -/
theorem imageBatch_complete (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (imageBatchProtocolSpec shape))) :
    (Choreo.oracleReduction (imageBatch view)).completeness oracle
      {pair | pair.1 ∈ imageBatchInput view carried}
      {pair | pair.1 ∈ imageCarriedHonest view carried} 0 := by
  exact ((imageBatch_secure view carried).complete (by decide)).completeness oracle

/-- **Round-by-round soundness of the image batch.** The verifier with uniform challenges is
round-by-round sound from the carried claim at the true value (`imageBatchInput`) to the carried
claim at the returned value with true partials (`imageCarriedOutput`). The errors are those of
`imageBatchError`: $1/q$ for the batching coefficient, $2/q$ for each of the $m$ rounds and $1/q$
for the column point. -/
theorem imageBatch_round_by_round_sound (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) :
    (Choreo.oracleVerifier (imageBatch view)).rbrSoundness (imageBatchInput view carried)
      (imageCarriedOutput view carried) (imageBatchError shape) := by
  exact (imageBatch_secure view carried).sound

/-- **Round-by-round knowledge soundness of the image batch**, with the errors of
`imageBatch_round_by_round_sound`. The auxiliary witness is empty (`Unit`): the image table is
attached as oracle data, so nothing is left to extract. -/
theorem imageBatch_knowledge_sound (view : ImageView O shape)
    (carried : ImagePoint shape → F128 → O.Data → Prop) :
    (Choreo.oracleVerifier (imageBatch view)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ imageBatchInput view carried)
      (fun _ _ output (_ : Unit) => output ∈ imageCarriedOutput view carried)
      (imageBatchError shape) := by
  exact Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (imageBatch_round_by_round_sound view carried)

end BinaryJoltQed.Piop.Memory.Image
