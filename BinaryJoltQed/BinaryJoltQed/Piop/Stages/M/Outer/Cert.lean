import BinaryJoltQed.Piop.Stages.M.Outer.AuxHost
import BinaryJoltQed.Piop.Stages.Beside
import BinaryJoltQed.Piop.Stages.Keeps
import BinaryJoltQed.Piop.Stages.M.Outer.Batch
import BinaryJoltQed.Piop.Stages.M.Outer.ComparisonCert
import BinaryJoltQed.Piop.Stages.M.Outer.DecoderCert
import BinaryJoltQed.Piop.Stages.OracleStage
import BinaryJoltQed.Piop.Stages.Spartan.OuterCert

/-!
# The certificate of the hosted `spartan.outer` of RV64IM

On RV64IM with a reserved M table `spartan.outer` is, in Rust's order
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:409-479`):

1. the sparse prologue: for each reserved M block in opcode order, the comparison draws
   `τ, ξ, α, β`, the decoder coefficients and the sign-extension draws `τ, ξ`
   (`crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825`);
2. the auxiliary coefficients `γ`, when the front committed the auxiliary payload
   (`stream.rs:437-449`);
3. the draw of the native point `τ ∈ F^{6+t}` (`Outer::draw`,
   `crates/binary-jolt-verifier/src/verifier/outer.rs:133`);
4. the batch with the native member and the hosted members (`hostedOuterBatch`);
5. the sparse endpoints and the pending auxiliary claim, which the verifier registers from the
   batch's output (`stream.rs:456-479`): here they are the output claims of the hosted groups.

Steps 1 and 2 are the `DrawStep`s of `comparisonStep`, `decoderStep`, `signExtStep` and
`auxStep`, run by `prologueFrom`; the claims that a step does not read pass beside it, and the
claim that the lane residual vanishes passes through the prologue to the draw of `τ`. The claims
of the prologue that the batch does not read, the zero claims of the sign extensions and the
carried claims `Rest`, pass beside the batch (`Stage.besideKept`).

The stage is stated over any oracle bundle `O`, read through the maps from its data to the bit
table, the records and the payload; on RV64IM it runs over the trace beside the auxiliary
payload, the bundle the integer front ends with. Its lane witness is routed from the public rows
`rows` by the lane route tensor `route`, which the stage takes as arguments: Rust builds both
from the configuration, and the RV64IM `Variant` selectors differ from RV64I's
(`crates/binary-jolt-verifier/src/public/routes/template.rs:311-345`). `Rv64imContext.outerStage`
passes the RV64IM ones.

## Scope

`hostedBatchBesideUnhosted` keeps only `prologueUnhosted steps Rest` beside the hosted batch: the
zero claims of the sign extensions, which no member hosts, and `Rest`. The comparison, decoder and
auxiliary claims are the hosted members' input claims, which the batch reduces to their endpoint
claims (`prologueHolds_iff_unhosted`).

## Main definitions

* `comparisonStep`, `decoderStep`, `signExtStep`, `auxStep`: the draws of the prologue.
* `outerTauStage`: the draw of `τ` beside carried claims.
* `vanishingResidualBeside`: the claims that pass through the prologue, the vanishing of the lane
  residual beside `Rest`.
* `hostedBatchBesideUnhosted`: the hosted batch beside the claims of the prologue that no member
  reads.
* `hostedOuterStage`, `hostedOuterOStage`: the hosted `spartan.outer`.

## Main statements

* `eval_outerTau`, `outerTauStage_cert`: the verifier of the draw of `τ` outputs `τ` and checks
  nothing, and the draw is certified with error `(6 + t) / |F|`.
* `auxDrawStage_pre`, `auxDrawStage_post`: the claims before and after the draw of `γ`.
* `hostedOuterStage_cert`, `hostedOuterOStage_cert`: the stage is certified.
* `hostedOuterStage_pre`, `hostedOuterStage_post`: its input and output claims.
* `hostedOuterStage_errBound`: its error, the sum of the prologue's errors, `(6 + t) / |F|` and
  the hosted batch's error.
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

/-! ## The draws of the prologue -/

/-- **The comparison draw of a division block** as a step of the prologue: `τ, ξ, α, β`, from
records that pass the comparison to the comparison claim at the draws, with error `(m + 7)/|F|`
(`comparisonDrawStage_cert`). Its group is the comparison member, whose input claim is the whole
claim after the draw, so nothing is left unhosted.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:739-769` -/
def comparisonStep (block : M.ComparisonBlock O) : DrawStep O X where
  Challenge := block.Draws
  initial := 0
  Before _ d := block.Passes d
  After _ c d := block.ClaimHolds d c
  loss := ((block.logCapacity + 7 : ℕ) : ℝ≥0∞) / Fintype.card F128
  stage _ Carry := M.comparisonDrawStage block Carry
  pre _ _ _ _ := Iff.rfl
  post _ _ _ _ := Iff.rfl
  cert _ Carry := M.comparisonDrawStage_cert block Carry
  errBound _ _ := rfl
  Out := block.Output
  group := block.comparisonGroup.comap Prod.snd
  facts := block.comparisonMemberFacts.comap _
  undeferred := rfl
  Unhosted _ _ _ := True
  after_iff _ _ _ := ⟨fun h => ⟨h, trivial⟩, And.left⟩

/-- **The decoder draw of a `REM` or `REMW` block** as a step of the prologue: the coefficients
`c_Q, c_G`, from true pieces `proj x` to the true input claim of the decoder member, with error
`1 / |F|` (`decoderDrawStage_cert`). Its group is the decoder member, whose input claim is the
combined claim at the coefficients, so nothing is left unhosted.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-802` -/
def decoderStep (B : DecoderBlock O) (proj : X → DecoderInput) : DrawStep O X where
  Challenge := Fin 2 → F128
  initial := 0
  Before x d := (proj x).Holds B d
  After x c d := B.SumHolds ⟨proj x, c⟩ d
  loss := (Fintype.card F128 : ℝ≥0∞)⁻¹
  stage f Carry := decoderDrawStage B (proj ∘ f) Carry
  pre _ _ _ _ := Iff.rfl
  post _ _ _ _ := Iff.rfl
  cert _ _ := decoderDrawStage_cert B _ _
  errBound _ _ := rfl
  Out := DecoderOutput B
  group := (decoderGroup B).comap fun p => ⟨proj p.1, p.2⟩
  facts := (decoderMemberFacts B).comap _
  undeferred := rfl
  Unhosted _ _ _ := True
  after_iff _ _ _ := ⟨fun h => ⟨h, trivial⟩, And.left⟩

/-- **The sign-extension draw of a W block** as a step of the prologue: `τ, ξ`, from
sign-extended destination words to the zero claim on `RdOut`, with error `(m + 6)/|F|`
(`signExtDrawStage_cert`). No member hosts the claim: its group is empty and the zero claim is
unhosted. Rust registers it as a native endpoint beside the members' endpoints
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:832-843`).
`crates/binary-jolt-verifier/src/bitz/sparse.rs:806-816` -/
def signExtStep (block : M.SignExtBlock O) : DrawStep O X where
  Challenge := block.Draws
  initial := 0
  Before _ d := block.Extended d
  After _ c d := block.claim d c = 0
  loss := ((block.logCapacity + 6 : ℕ) : ℝ≥0∞) / Fintype.card F128
  stage _ Carry := M.signExtDrawStage block Carry
  pre _ _ _ _ := Iff.rfl
  post _ _ _ _ := Iff.rfl
  cert _ Carry := M.signExtDrawStage_cert block Carry
  errBound _ _ := rfl
  Out := Unit
  group := HostedGroup.empty
  facts := HostedGroup.empty_memberFacts
  undeferred := rfl
  Unhosted _ c d := block.claim d c = 0
  after_iff _ _ _ := ⟨fun h => ⟨trivial, h⟩, And.right⟩

section Aux

variable {logBits : ℕ} (levels : ExponentSchedule logBits) (claims : X → AuxClaims levels)
  (payloadOf : O.Data → levels.Payload)

/-- **The input claims of the draw of `γ`**: the auxiliary claims hold beside `Carry`. -/
theorem auxDrawStage_pre {S : Type} (cl : S → AuxClaims levels) (Carry : S → O.Data → Prop)
    (s : S) (d : O.Data) : (auxDrawStage levels cl payloadOf Carry).Pre s d ↔
      AuxClaimsHold levels (cl s) (payloadOf d) ∧ Carry s d := by
  unfold auxDrawStage
  split <;> exact Iff.rfl

/-- **The output claims of the draw of `γ`**: the combined claim at `γ` is true beside `Carry`.
-/
theorem auxDrawStage_post {S : Type} (cl : S → AuxClaims levels) (Carry : S → O.Data → Prop)
    (y : WithValue S (Fin levels.nonterminalCount → F128)) (d : O.Data) :
    (auxDrawStage levels cl payloadOf Carry).Post y d ↔
      auxCombined levels (cl y.claims) y.value =
        auxTrueSum levels (cl y.claims) y.value (payloadOf d) ∧ Carry y.claims d := by
  unfold auxDrawStage
  split <;> exact Iff.rfl

/-- With one level the combined claim is true at every `γ`: both sides are empty sums. -/
theorem auxCombined_eq_of_single (single : levels.nonterminalCount = 0) (cl : AuxClaims levels)
    (γ : Fin levels.nonterminalCount → F128) (payload : levels.Payload) :
    auxCombined levels cl γ = auxTrueSum levels cl γ payload := by
  have : IsEmpty (Fin levels.nonterminalCount) := by rw [single]; infer_instance
  simp only [auxCombined, auxTrueSum, Finset.univ_eq_empty, Finset.sum_empty]

/-- **The draw of the auxiliary coefficients `γ`** as a step of the prologue, from true claims on
the auxiliary tables to the true combined claim, with error `1 / |F|`, and none with one level
(`auxDrawStage_cert`). Its group is the auxiliary member, whose input claim is the combined claim;
with one level it has no member and the combined claim holds at every `γ`
(`auxCombined_eq_of_single`), so nothing is left unhosted.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs:217-240` -/
def auxStep : DrawStep O X where
  Challenge := Fin levels.nonterminalCount → F128
  initial := 0
  Before x d := AuxClaimsHold levels (claims x) (payloadOf d)
  After x γ d := auxCombined levels (claims x) γ = auxTrueSum levels (claims x) γ (payloadOf d)
  loss := if levels.nonterminalCount = 0 then 0 else (Fintype.card F128 : ℝ≥0∞)⁻¹
  stage f Carry := auxDrawStage levels (claims ∘ f) payloadOf Carry
  pre f Carry s d := auxDrawStage_pre levels payloadOf (claims ∘ f) Carry s d
  post f Carry y d := auxDrawStage_post levels payloadOf (claims ∘ f) Carry y d
  cert _ _ := auxDrawStage_cert levels _ _ _
  errBound _ _ := auxDrawStage_errBound levels _ _ _
  Out := AuxOpeningClaim levels
  group := auxHostGroup levels (claims ∘ Prod.fst) payloadOf Prod.snd
  facts := auxHostMemberFacts levels _ _ _
  undeferred := rfl
  Unhosted _ _ _ := True
  after_iff _ γ _ := ⟨fun h => ⟨fun _ => h, trivial⟩, fun ⟨h, _⟩ =>
    if single : levels.nonterminalCount = 0 then auxCombined_eq_of_single levels single _ γ _
    else h single⟩

end Aux

/-! ## The draw of `τ` -/

variable {admitted : Admitted} (bitsOf : O.Data → BitTable admitted)
  (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode) (route : Tables.RouteTensor)

/-- **The draw of `τ` beside carried claims `Carry`**: from a vanishing lane residual to the
Sum-check claim at `τ`, with error `(6 + t) / |F|`, as `outerDraw`.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` (lines 69-86) -/
def outerTauStage {S : Type} (Carry : S → O.Data → Prop) :
    Stage O S (WithValue S (Fin (6 + admitted.logT) → F128)) :=
  drawStage (Fin (6 + admitted.logT) → F128)
    (fun s d => OuterResidualVanishes (bitsOf d) rows route ∧ Carry s d)
    (fun y d => OuterSumcheckClaim y.value (bitsOf d) rows route ∧ Carry y.claims d)
    (((6 + admitted.logT : ℕ) : ℝ≥0∞) / Fintype.card F128)

/-- **The draw of `τ` is certified**: a vanishing residual gives a zero Sum-check claim at every
`τ`, and a nonzero residual sums to zero at a uniform `τ` with probability at most
`(6 + t) / |F|` (`prob_outerSumcheckClaim_le`); a false `Carry` stays false. -/
theorem outerTauStage_cert {S : Type} (Carry : S → O.Data → Prop) :
    (outerTauStage bitsOf rows route Carry).Cert := by
  refine drawStage_cert (fun x d τ h => ⟨?_, h.2⟩) fun x d bad => ?_
  · change twoPartValue _ _ _ = 0
    simp only [twoPartValue,
      show outerResidual (bitsOf d) rows route = fun _ _ => 0 from funext₂ h.1, mul_zero,
      Finset.sum_const_zero]
  · by_cases carry : Carry x d
    · exact (prEvent_mono _ _ _ fun _ h => h.1).trans
        (prob_outerSumcheckClaim_le (bitsOf d) fun h => bad ⟨h, carry⟩)
    · exact (prEvent_mono _ _ (fun _ => False) fun _ h => carry h.2).trans (by simp)

/-- **The verifier of the draw of `τ`**: it draws `τ ∈ F^{6 + t}`, checks nothing, and outputs
the claims with `τ`; the committed data does not change.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` -/
theorem eval_outerTau {S : Type} (Carry : S → O.Data → Prop) (x : S) (d : O.Data)
    (τ : Fin (6 + admitted.logT) → F128) :
    ((outerTauStage bitsOf rows route Carry).script x).eval d ⟨τ, ⟨⟩⟩ = ([], ⟨x, τ⟩, d) :=
  rfl

/-! ## The stage -/

variable {n : ℕ} (steps : Fin n → DrawStep O X) (Rest : X → O.Data → Prop)

/-- The carried claims of the prologue: the lane residual vanishes, beside `Rest`. -/
def vanishingResidualBeside (x : X) (d : O.Data) : Prop :=
  OuterResidualVanishes (bitsOf d) rows route ∧ Rest x d

/-- **The hosted batch beside the prologue's unhosted claims**: the batch reads the claims after
the comparison, decoder and auxiliary draws as its hosted members' input claims and reduces them to
their output claims; it passes the prologue's state to its output, so the claims that no member
reads (`prologueUnhosted`: the zero claims of the sign extensions and `Rest`) pass beside it. Rust
hosts one member per comparison and decoder block, whose input claims are `0` and the combined
decoder claim (`crates/binary-jolt-verifier/src/bitz/sparse.rs:762-803`, read by
`SparseHost::input` at lines 553-555), then the auxiliary member
(`crates/binary-jolt-verifier/src/verifier/outer.rs:222-241`); the sign-extension claims have no
member and are registered as native endpoints
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:806-816` and 839-841). -/
def hostedBatchBesideUnhosted :
    Stage O (WithValue SpartanOuterInput (Fin (6 + admitted.logT) → F128) × PrologueState steps)
      (SpartanOuterOutput admitted × (PrologueState steps × JoinOut n fun i => (steps i).Out)) :=
  (hostedOuterBatch steps (outerBatch admitted bitsOf rows route)).stage.besideKept Prod.snd
    (fun y => y.2.1) (prologueUnhosted steps Rest)

/-- **The hosted `spartan.outer` of RV64IM.** It reduces the vanishing of the lane residual, and
the sparse and auxiliary claims of the integer front, to claims at one batch point.

1. *The prologue* (`prologueFrom`): the verifier draws, block by block in opcode order, the
   comparison challenges `τ, ξ, α, β`, the decoder coefficients `c_Q, c_G` and the sign-extension
   challenges `τ, ξ`, then the auxiliary coefficients `γ`. The prover sends nothing here except
   the grinding nonce, which the stage does not model
   (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:410-443`).
2. *The draw of `τ ∈ F^{6+t}`* (`outerTauStage`): the verifier draws `τ` and checks nothing.
3. *The batch* (`hostedBatchBesideUnhosted`): the verifier draws one coefficient `β_m` per member.
   The members are the native claim `∑_{i,j} eq(τ, (i, j)) (A B′ + C″)[i, j] = 0` and the hosted
   members (the comparison and decoder members of the blocks, then the auxiliary member). The prover
   sends the round polynomials of the batched Sum-check, then at the batch point `(ρ₁, r₁)` the
   native values `az, bz, cz` of `A, B′, C″` and the members' endpoint values. The verifier checks
   every round sum and the terminal check.

*Claims.* The input is the claims `x` with every slot at its initial value (`prologueStart`); the
input claim is every step's claim before its draw, the vanishing of the lane residual and `Rest`
(`hostedOuterStage_pre`). The output is the native claims `(ρ₁, r₁, az, bz, cz)`, the prologue's
claims and draws, and the output claims of every hosted group: the sparse endpoint values at their
members' points and the auxiliary partials at the auxiliary member's point
(`hostedOuterStage_post`). The claims of the prologue that no member reads (`prologueUnhosted`: the
zero claims of the sign extensions and `Rest`) pass beside the batch. The native member reads the
lane witness that `route` routes from the bit table and the public rows `rows`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:409-487` -/
def hostedOuterStage :
    Stage O (PrologueState steps)
      (SpartanOuterOutput admitted × (PrologueState steps × JoinOut n fun i => (steps i).Out)) :=
  (prologueFrom steps (vanishingResidualBeside bitsOf rows route Rest) n le_rfl).seq
    ((outerTauStage bitsOf rows route (prologueHolds steps Rest n)).seq
      (hostedBatchBesideUnhosted bitsOf rows route steps Rest)
      fun y => (⟨⟨⟩, y.value⟩, y.claims)) id

/-- The claims after the prologue with `vanishingResidualBeside` are the vanishing residual beside
the claims after the prologue with `Rest`. -/
theorem prologueHolds_vanishingResidualBeside (s : PrologueState steps) (d : O.Data) :
    prologueHolds steps (vanishingResidualBeside bitsOf rows route Rest) n s d ↔
      OuterResidualVanishes (bitsOf d) rows route ∧ prologueHolds steps Rest n s d :=
  ⟨fun ⟨a, b, v, r⟩ => ⟨v, a, b, r⟩, fun ⟨v, a, b, r⟩ => ⟨a, b, v, r⟩⟩

/-- **The hosted `spartan.outer` is certified.** The prologue is certified step by step, the draw of
`τ` from the vanishing residual it carries, and the hosted batch from its member facts. At the seam
the claims after the draws are exactly the hosted groups' input claims beside the unhosted claims
(`prologueHolds_iff_unhosted`): the batch reduces the former and passes the latter beside it. -/
theorem hostedOuterStage_cert : (hostedOuterStage bitsOf rows route steps Rest).Cert := by
  refine (prologueFrom_cert steps _ n le_rfl).seq
    ((outerTauStage_cert bitsOf rows route _).seq
      (((hostedOuterBatch steps _).stage_cert (hostedOuterBatch_memberFacts steps _
        (outerBatch_memberFacts admitted bitsOf rows route))).besideKept
          (Batch.stage_keeps _ fun _ _ _ _ _ => rfl) _) fun y d => ?_) fun s d => ?_
  · refine ⟨fun ⟨claim, hold⟩ => ?_, fun ⟨⟨claim, group⟩, kept⟩ => ⟨claim, ?_⟩⟩
    · obtain ⟨group, kept⟩ := (prologueHolds_iff_unhosted steps Rest y.claims d).mp hold
      exact ⟨⟨claim, (prologueGroup_pre_iff steps y.claims d).mpr group⟩, kept⟩
    · exact (prologueHolds_iff_unhosted steps Rest y.claims d).mpr
        ⟨(prologueGroup_pre_iff steps y.claims d).mp group, kept⟩
  · exact (prologueFrom_post steps _ n le_rfl s d).trans
      (prologueHolds_vanishingResidualBeside bitsOf rows route steps Rest s d)

/-- **The input claims of the hosted `spartan.outer`** at the start of the prologue: every step's
claim before its draw (the comparisons pass, the decoder pieces and the auxiliary claims are
true, the destination words are sign-extended), the lane residual vanishes, and `Rest`. -/
theorem hostedOuterStage_pre (x : X) (d : O.Data) :
    (hostedOuterStage bitsOf rows route steps Rest).Pre (prologueStart steps x) d ↔
      (∀ i, (steps i).Before x d) ∧ OuterResidualVanishes (bitsOf d) rows route ∧ Rest x d := by
  refine (prologueFrom_pre steps _ n le_rfl _ d).trans ?_
  rw [Nat.sub_self]
  exact prologueHolds_start steps _ x d

/-- **The output claims of the hosted `spartan.outer`**: the native values are `A`, `B′`, `C″` at
`(ρ₁, r₁)`; the output claims of every step's group hold (the sparse endpoint values and the
auxiliary partials are the honest ones at their points); the unhosted claim of every step holds at
its challenge, which is the zero claim of each sign extension and nothing for the other steps; and
`Rest`. The comparison, decoder and auxiliary claims are not output claims: the hosted groups
reduce them to their endpoint claims. Stated on the triple of the native output claims `native`,
the prologue state `s` and the groups' outputs `outs`, which every output of the stage is. -/
theorem hostedOuterStage_post (native : SpartanOuterOutput admitted) (s : PrologueState steps)
    (outs : JoinOut n fun i => (steps i).Out) (d : O.Data) :
    (hostedOuterStage bitsOf rows route steps Rest).Post (native, s, outs) d ↔
      (native.values = outerTrueValues (bitsOf d) native.ρ₁ native.r₁ rows route ∧
        ∀ i, (steps i).group.Post (outs.get i) d) ∧ prologueUnhosted steps Rest s d :=
  and_congr (and_congr Iff.rfl (prologueGroup_post steps s outs d)) Iff.rfl

/-- **The error of the hosted `spartan.outer`**: the sum of the prologue's errors, `(6 + t) / |F|`
at `τ`, and the hosted batch's `(1 + ∑_j deg_j) / |F|` over its `N = max (6 + t) n_h` rounds,
where `deg_j` is the larger of the native degree `3` on the last `6 + t` rounds (`1` before) and
the padded degree of the hosted groups `prologueGroup steps`. This bound includes the prologue;
the stage after the draws has `spartanOuterHostedStage_errBound`, without it.

Rust draws the sparse prologue and the auxiliary coefficients as one phase, under one grinding
check priced by the largest loss of the phase: `max(1, m + 7, m + 6)` over the blocks
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:391-423`). Here each draw is its own stage and
the bound charges every draw: `∑ (m + 7) / |F|` over the comparisons, `1 / |F|` per decoder,
`∑ (m + 6) / |F|` over the sign extensions and `1 / |F|` for `γ` with two levels or more. This sum
is at least Rust's largest loss and at most the number of draws times it, so the Lean bound is
looser than Rust's accounting by at most that factor; the grinding bits that Rust adds are not
modelled. -/
theorem hostedOuterStage_errBound : (hostedOuterStage bitsOf rows route steps Rest).errBound =
    ∑ i, (steps i).loss + (((6 + admitted.logT : ℕ) : ℝ≥0∞) / Fintype.card F128 +
      (1 + ∑ j : Fin (max (6 + admitted.logT) (prologueGroup steps).rounds),
        ((max (paddedDegree _ (outerBatch admitted bitsOf rows route).degree j)
          (paddedDegree _ (prologueGroup steps).degree j) : ℕ) : ℝ≥0∞)) /
        Fintype.card F128) := by
  change (prologueFrom steps _ n le_rfl).errBound +
    (_ + (hostedOuterBatch steps (outerBatch admitted bitsOf rows route)).errBound) = _
  rw [prologueFrom_errBound, hostedOuterBatch, hostExtend_errBound]
  rfl

/-- **The hosted `spartan.outer` as an oracle stage**: it commits nothing, so its output oracles
are its input oracles, whatever they are; on RV64IM they are the trace beside the auxiliary
payload. -/
abbrev hostedOuterOStage :
    OStage O O (PrologueState steps)
      (SpartanOuterOutput admitted × (PrologueState steps × JoinOut n fun i => (steps i).Out)) :=
  OStage.ofStage (hostedOuterStage bitsOf rows route steps Rest)

/-- **The hosted `spartan.outer` as an oracle stage is certified.** -/
theorem hostedOuterOStage_cert : (hostedOuterOStage bitsOf rows route steps Rest).Cert :=
  (hostedOuterStage_cert bitsOf rows route steps Rest).toOStage

end BinaryJoltQed.Piop.Stages
