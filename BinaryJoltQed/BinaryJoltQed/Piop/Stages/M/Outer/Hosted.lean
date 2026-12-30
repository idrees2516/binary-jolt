import BinaryJoltQed.Piop.Stages.M.Outer.Cert
import BinaryJoltQed.Piop.Stages.M.Outer.Sparse

/-!
# The hosted `spartan.outer` of RV64IM, after its draws

On RV64IM with a reserved M table the verifier runs `spartan.outer` in three parts
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:409-479`):

1. the sparse prologue (`sparsePrologueStage`): for each reserved M block in opcode order the
   comparison draws `τ, ξ, α, β`, the decoder coefficients `c_Q, c_G` and the sign-extension
   draws `τ, ξ`;
2. the auxiliary coefficients `γ` (`auxDrawStage`), when the front committed the auxiliary
   payload;
3. this stage, `spartanOuterHostedStage`: the draw of the native point `τ ∈ F^{6+t}`
   (`crates/binary-jolt-verifier/src/verifier/outer.rs:133`), then the batch of the native member
   with the hosted members, in Rust's order: the comparison and decoder members of the blocks,
   then the auxiliary member (`crates/binary-jolt-verifier/src/verifier/outer.rs:222-241`).
   Rust then hosts one product member per field-family record table (`outer.rs:232-239`); the
   stage models a configuration with no such table, as `hostedOuterStage` does.

The input of the third part (`HostedOuterInput`) is the front's claims `x` with the draws of the
first two parts. Its input claims are the lane residual's vanishing, the hosted members' input
claims at the draws (`SparseHosted`) and the combined auxiliary claim at `γ`. Its output
(`HostedOuterOutput`) is the native claims `(ρ₁, r₁, az, bz, cz)`, the sparse endpoint values at
their members' points and the auxiliary partials at the auxiliary member's point. The claims of
the prologue that no member reads, the zero claims of the sign extensions (`SparseUnhosted`),
are not claims of this stage. A composition that runs this stage after the two draws and carries
those claims beside it is future work.

## Main definitions

* `HostedOuterInput`, `hostedOuterInputOf`, `HostedOuterOutput`: the stage's input and output.
* `hostedOuterGroup`, `spartanOuterHostedBatch`: the hosted members and the merged batch.
* `HostedOuterPre`, `HostedOuterPost`: the stage's input and output claims.
* `spartanOuterHostedStage`, `spartanOuterHostedTranscript`: the stage and its transcript.

## Main statements

* `eval_spartanOuterHosted`: the verifier draws `τ`, makes the batch's round checks and its
  terminal check, and outputs the claims at the batch point.
* `hostedOuterPre_iff`, `hostedOuterPost_iff`: its input and output claims are those of the
  draw of `τ` and of the batch.
* `spartanOuterHostedStage_cert`, `spartanOuterHostedStage_errBound`: it is certified, at
  `(6 + t) / |F|` for `τ` plus the batch's error, with no term for the two draws before it
  (`hostedOuterStage_errBound` is the bound with the prologue inside the stage).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} {X : Type}

/-! ## The stage -/

variable (steps : List (SparseDraw O X)) {logBits : ℕ} (levels : ExponentSchedule logBits)

/-- **The input of the hosted `spartan.outer`**: the front's claims, the draws of the sparse
prologue and the auxiliary coefficients `γ`. -/
structure HostedOuterInput where
  /-- The front's claims. -/
  claims : X
  /-- The draws of the sparse prologue, one per step. -/
  sparseDraws : SparseDraws steps
  /-- The auxiliary coefficients `γ`, one per nonterminal level. -/
  auxDraws : Fin levels.nonterminalCount → F128

/-- **The input of the hosted `spartan.outer`** from the output of the draw of `γ`, run on the
output of the sparse prologue. -/
def hostedOuterInputOf
    (y : WithValue (WithValue X (SparseDraws steps)) (Fin levels.nonterminalCount → F128)) :
    HostedOuterInput steps levels :=
  ⟨y.claims.claims, y.claims.value, y.value⟩

variable (admitted : Admitted) in
/-- **The output of the hosted `spartan.outer`**: the native claims, the sparse endpoint values,
and the auxiliary point and partials. -/
structure HostedOuterOutput where
  /-- The native output claims `(ρ₁, r₁, az, bz, cz)`. -/
  lane : SpartanOuterOutput admitted
  /-- The output claims of the comparison and decoder members, block by block. -/
  sparseEndpoints : SparseOut steps
  /-- The auxiliary member's point and partials. -/
  auxEndpoint : AuxOpeningClaim levels

variable (claims : X → AuxClaims levels) (payloadOf : O.Data → levels.Payload)

/-- **The hosted members**: the steps' groups in order, then the auxiliary member at `γ`. -/
def hostedOuterGroup :
    HostedGroup O (HostedOuterInput steps levels) (SparseOut steps × AuxOpeningClaim levels) :=
  ((hostExtend ((sparseGroup steps).comap fun i : HostedOuterInput steps levels =>
      ⟨i.claims, i.sparseDraws⟩).toBatch
    (auxHostGroup levels (fun i : HostedOuterInput steps levels => claims i.claims) payloadOf
      HostedOuterInput.auxDraws)).toGroup).comap fun i => (i, i)

/-- **The hosted members of `spartan.outer` satisfy the member facts and defer nothing**: the
sparse group and the auxiliary member do, and so does their tail-aligned extension. -/
theorem hostedOuterGroup_facts : (hostedOuterGroup steps levels claims payloadOf).MemberFacts ∧
    (hostedOuterGroup steps levels claims payloadOf).deferred = none := by
  obtain ⟨facts, none⟩ := sparseGroup_facts steps
  exact ⟨((hostExtend_memberFacts
    (facts.comap fun i : HostedOuterInput steps levels => ⟨i.claims, i.sparseDraws⟩)
    (auxHostMemberFacts levels (fun i : HostedOuterInput steps levels => claims i.claims)
      payloadOf HostedOuterInput.auxDraws) (.inl none)).toGroup).comap fun i => (i, i),
    (hostExtend_deferred_eq_none _ _).mpr ⟨none, rfl⟩⟩

/-- The combined auxiliary claim at `γ` is the auxiliary member's input claim: with one level
both hold, the claim by `auxCombined_eq_of_single`. -/
theorem auxHostGroup_pre_iff {In : Type} (cl : In → AuxClaims levels)
    (gammas : In → Fin levels.nonterminalCount → F128) (x : In) (d : O.Data) :
    auxCombined levels (cl x) (gammas x) = auxTrueSum levels (cl x) (gammas x) (payloadOf d) ↔
      (auxHostGroup levels cl payloadOf gammas).Pre x d :=
  ⟨fun h _ => h, fun h => if single : levels.nonterminalCount = 0 then
    auxCombined_eq_of_single levels single _ _ _ else h single⟩

variable {admitted : Admitted} (bitsOf : O.Data → BitTable admitted)
  (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode) (route : Tables.RouteTensor)

/-- **The batch of the hosted `spartan.outer`**: the native batch of `6 + t` rounds extended by
the hosted members, tail-aligned in `max (6 + t) n_h` rounds
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule`, lines 156-169). -/
abbrev spartanOuterHostedBatch :=
  hostExtend (outerBatch admitted bitsOf rows route)
    (hostedOuterGroup steps levels claims payloadOf)

/-- **The input claims of the hosted `spartan.outer`**: the lane residual vanishes, the hosted
members' input claims hold at the sparse draws, and the combined auxiliary claim holds at `γ`. -/
def HostedOuterPre (i : HostedOuterInput steps levels) (d : O.Data) : Prop :=
  OuterResidualVanishes (bitsOf d) rows route ∧ SparseHosted steps i.claims i.sparseDraws d ∧
    auxCombined levels (claims i.claims) i.auxDraws =
      auxTrueSum levels (claims i.claims) i.auxDraws (payloadOf d)

/-- **The output claims of the hosted `spartan.outer`**: the native values are `A`, `B′`, `C″` at
`(ρ₁, r₁)`, the sparse endpoint values are the honest ones at their members' points, and the
auxiliary partials are the honest ones at the auxiliary point. -/
def HostedOuterPost (y : HostedOuterOutput steps levels admitted) (d : O.Data) : Prop :=
  y.lane.values = outerTrueValues (bitsOf d) y.lane.ρ₁ y.lane.r₁ rows route ∧
    SparseEndpoints steps y.sparseEndpoints d ∧
    ∀ m, y.auxEndpoint.partials m = auxPartial levels (payloadOf d) y.auxEndpoint.point

/-- **The hosted `spartan.outer` of RV64IM, after its draws.** The verifier draws `τ ∈ F^{6+t}`
and then one batching coefficient `β_m` per member. The members are the native claim
`∑_{i,j} eq(τ, (i, j)) (A B′ + C″)[i, j] = 0` and the hosted members: the comparison and decoder
members of the blocks at the sparse draws, then the auxiliary member at `γ`. The prover sends
the round polynomials `gᵢ` of the batched Sum-check over `N = max (6 + t) n_h` rounds, then at the
batch point the native values `az, bz, cz` and the members' endpoint values. The verifier checks
`gᵢ(0) + gᵢ(1)` against each round's target and the terminal check
(`eval_spartanOuterHosted`).

The input claim (`HostedOuterPre`) is the vanishing of the lane residual, the hosted members'
input claims at the sparse draws and the combined auxiliary claim at `γ`; the output claim
(`HostedOuterPost`) is that the native values are those of `A, B′, C″` at `(ρ₁, r₁)` and the
sparse endpoint values and auxiliary partials are the honest ones at their points.
`crates/binary-jolt-verifier/src/verifier/outer.rs:126-136`,
`crates/binary-jolt-verifier/src/verifier/outer.rs:222-241` -/
def spartanOuterHostedStage :
    Stage O (HostedOuterInput steps levels) (HostedOuterOutput steps levels admitted) :=
  ((outerTauStage bitsOf rows route (hostedOuterGroup steps levels claims payloadOf).Pre).seq
      (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).stage
      fun y => (⟨⟨⟩, y.value⟩, y.claims)).mapOut (fun z => ⟨z.1, z.2.1, z.2.2⟩)
    (HostedOuterPre steps levels claims payloadOf bitsOf rows route)
    (HostedOuterPost steps levels payloadOf bitsOf rows route)

/-- **The input claims of the hosted `spartan.outer` are those of the draw of `τ`**: the
vanishing residual beside the hosted members' input claims. -/
theorem hostedOuterPre_iff (i : HostedOuterInput steps levels) (d : O.Data) :
    HostedOuterPre steps levels claims payloadOf bitsOf rows route i d ↔
      OuterResidualVanishes (bitsOf d) rows route ∧
        (hostedOuterGroup steps levels claims payloadOf).Pre i d :=
  and_congr Iff.rfl (and_congr (sparseGroup_pre steps ⟨i.claims, i.sparseDraws⟩ d).symm
    (auxHostGroup_pre_iff levels payloadOf (fun i : HostedOuterInput steps levels =>
      claims i.claims) HostedOuterInput.auxDraws i d))

/-- **The output claims of the batch are those of the hosted `spartan.outer`**, read as one
record. -/
theorem hostedOuterPost_iff
    (y : SpartanOuterOutput admitted × (SparseOut steps × AuxOpeningClaim levels)) (d : O.Data) :
    (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).Post y d ↔
      HostedOuterPost steps levels payloadOf bitsOf rows route ⟨y.1, y.2.1, y.2.2⟩ d :=
  and_congr Iff.rfl (and_congr (sparseGroup_post steps y.2.1 d) Iff.rfl)

/-- The draw of `τ` then the batch is certified: the claim after the draw is the batch's input
claim. -/
theorem outerTauThenHosted_cert :
    ((outerTauStage bitsOf rows route (hostedOuterGroup steps levels claims payloadOf).Pre).seq
      (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).stage
      fun y => (⟨⟨⟩, y.value⟩, y.claims)).Cert :=
  (outerTauStage_cert bitsOf rows route _).seq
    ((spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).stage_cert
      (hostExtend_memberFacts (outerBatch_memberFacts admitted bitsOf rows route)
        (hostedOuterGroup_facts steps levels claims payloadOf).1 (.inl rfl)))
    fun _ _ => Iff.rfl

/-- **The hosted `spartan.outer` is certified.** The draw of `τ` is certified from the vanishing
residual, and the batch from the member facts of the native member and the hosted members. -/
theorem spartanOuterHostedStage_cert :
    (spartanOuterHostedStage steps levels claims payloadOf bitsOf rows route).Cert :=
  (outerTauThenHosted_cert steps levels claims payloadOf bitsOf rows route).mapOut
    (hostedOuterPre_iff steps levels claims payloadOf bitsOf rows route)
    (hostedOuterPost_iff steps levels claims payloadOf bitsOf rows route)

/-- **The error of the hosted `spartan.outer` after its draws**: `(6 + t) / |F|` at `τ`, and the
batch's `(1 + ∑_j deg_j) / |F|` over its `N = max (6 + t) n_h` rounds, where `deg_j` is the larger
of the native degree (`3` on the last `6 + t` rounds, `1` before) and the padded degree of the
hosted members `hostedOuterGroup`. It has no term for the sparse prologue or the draw of `γ`. -/
theorem spartanOuterHostedStage_errBound :
    (spartanOuterHostedStage steps levels claims payloadOf bitsOf rows route).errBound =
      ((6 + admitted.logT : ℕ) : ℝ≥0∞) / Fintype.card F128 +
        (1 + ∑ j : Fin (max (6 + admitted.logT) (hostedOuterGroup steps levels claims
            payloadOf).rounds),
          ((max (paddedDegree _ (outerBatch admitted bitsOf rows route).degree j)
            (paddedDegree _ (hostedOuterGroup steps levels claims payloadOf).degree j) : ℕ) :
              ℝ≥0∞)) / Fintype.card F128 := by
  change _ + (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).errBound = _
  rw [hostExtend_errBound]
  rfl

/-- **The transcript of the hosted `spartan.outer`**: the point `τ`, then the batch's
coefficients `β`, rounds and sent values. -/
def spartanOuterHostedTranscript (τ : Fin (6 + admitted.logT) → F128)
    (β : (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).Member → F128)
    (rounds : OracleTranscript
      (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).roundsSpec)
    (sent : (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).SentOut) :
    OracleTranscript
      (spartanOuterHostedStage steps levels claims payloadOf bitsOf rows route).spec :=
  Stage.mapOutTranscript _ (Stage.seqTranscript _ _ ⟨τ, ⟨⟩⟩
    ((spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).transcript
      β rounds sent))

/-- **The verifier of the hosted `spartan.outer`.** On the point `τ` and the batch's coefficients
`β`, rounds and sent values, with the batch input `x = (τ, i)`, let `gᵢ, rᵢ` be the rounds decoded
from the combined claim `∑_m β_m v_m`, `r` the batch point and `v' = g_{N−1}(r_{N−1})`. The
verifier makes the round checks `gᵢ(0) + gᵢ(1) = targetᵢ` and the terminal check
`v' = ∑_m β_m s_m(r) t_m`, over the native member and the hosted members, none of which defers;
it outputs the native claims, the sparse endpoints and the auxiliary point and partials at `r`, and
keeps the committed data. Rust: `crates/binary-jolt-verifier/src/verifier/outer.rs:126-136` for
the draw of `τ` and `crates/binary-jolt-verifier/src/stages/engine.rs:598-628` for the batch. -/
theorem eval_spartanOuterHosted (i : HostedOuterInput steps levels) (d : O.Data)
    (τ : Fin (6 + admitted.logT) → F128)
    (β : (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).Member → F128)
    (rounds : OracleTranscript
      (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).roundsSpec)
    (sent : (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).SentOut) :
    ((spartanOuterHostedStage steps levels claims payloadOf bitsOf rows route).script i).eval d
        (spartanOuterHostedTranscript steps levels claims payloadOf bitsOf rows route τ β rounds
          sent) =
      let B := spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route
      let x : WithValue SpartanOuterInput _ × _ := (⟨⟨⟩, τ⟩, i)
      let claim := B.combinedClaim x β
      let tr := B.decode claim rounds
      let r := B.point tr
      let v' := B.finalValue claim tr
      let expected := ∑ m, β m * (B.window m).idleScale r * B.term x (B.points x r) sent m
      let z := B.makeOutput x (B.points x r) β sent none
      (B.roundChecks claim tr ++ [⟨"terminal", decide (v' = expected)⟩], ⟨z.1, z.2.1, z.2.2⟩,
        d) := by
  have none : (spartanOuterHostedBatch steps levels claims payloadOf bitsOf rows route).deferred =
      none := (hostExtend_deferred_eq_none _ _).mpr
    ⟨rfl, (hostedOuterGroup_facts steps levels claims payloadOf).2⟩
  refine (Stage.eval_mapOut _ _ _ _ i d _).trans ?_
  dsimp only
  erw [Stage.eval_seq]
  dsimp only
  erw [eval_outerTau]
  dsimp only
  erw [Batch.eval_stage]
  simp only [none, List.nil_append, ne_eq, not_true_eq_false, false_or, Option.map_none,
    reduceCtorEq, ite_false]

end BinaryJoltQed.Piop.Stages
