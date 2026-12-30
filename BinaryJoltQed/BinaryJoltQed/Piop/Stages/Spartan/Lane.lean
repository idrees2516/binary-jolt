import BinaryJoltQed.Piop.Stages.Spartan.Outer

/-!
# `spartan.outer` over a lane witness

The constraint sum-check of `Spartan/Outer.lean` reads the committed data only through the routed
witness `Z[c, j]` of the lane relation, `c < 448` and `j < T = 2^t`: the lane factors `A`, `B′`,
`C″` are fixed linear readings of `Z` (`Tables.laneA`, `Tables.laneB`, `Tables.laneC`), and the
residual is `A B′ + C″`. A configuration changes the stage only through the routes and sources
that build `Z`; the draw of `τ ∈ F^{6+t}`, the `6 + t` rounds of degree three, the sent values
`az`, `bz`, `cz` and the terminal check `v' = β · eq(τ, r) · (az bz + cz)` stay the same while
the batch hosts the lane member alone. This file states the stage for any family of lane
witnesses `laneOf : O.Data → Fin 448 → Fin (2^t) → F128`, one per committed data.

Rust hosts further members in this batch only for an integer front (M or Xbigint) or a product
family (`GfMultiply`, `CarrylessMultiply`)
(`crates/binary-jolt-verifier/src/verifier/outer.rs::OuterShape`, lines 39-46;
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`, lines 23-32); a configuration with
none of these runs exactly this stage.

## Main definitions

* `LaneOuterOutput`: the output claims, the point `(ρ₁, r₁)` and the sent values.
* `LaneResidualVanishes`, `LaneSumcheckClaim`, `laneTrueValues`: the input zero-check, the
  Sum-check claim after the draw of `τ`, and the true values.
* `laneEqTable`, `laneSummand`: the table `eq(τ, ·)` and the member's polynomial.
* `laneOuterDraw`, `laneOuterBatch`, `laneOuterStage`: the draw, the batch and the stage.
* `laneOuterTranscript`: a transcript of the stage, from `τ`, `β`, the rounds and the sent values.

## Main statements

* `laneOuterStage_pre`, `laneOuterStage_post`, `laneOuterStage_errBound`: the claims and the
  error `(4t + 25) / |F|`.
* `eval_laneOuter`: the verifier's checks, the round checks from the claim `0` and the terminal
  check `v' = β · eq(τ, r) · (az · bz + cz)`.
* `spartanOuterStage_pre_iff_lane`, `spartanOuterStage_post_iff_lane`,
  `spartanOuterStage_errBound_eq_lane`: the stage `spartanOuterStage` over a bit table is this
  stage at the routed witness `outerLaneWitness`, in its claims and its error, for any public
  rows and route tensor (RV64I's by default).

`Spartan/LaneCert.lean` certifies the stage (`laneOuterStage_cert`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {t : ℕ}

/-! ## The claims -/

variable (t) in
/-- **The output claims of `spartan.outer`** over a trace of `2^t` cycles: the point `(ρ₁, r₁)`
and the sent values `az`, `bz`, `cz`, which claim the lane factors there.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::Output` (lines 18-26) -/
structure LaneOuterOutput where
  /-- `ρ₁`, the six row coordinates of the batch point, low first. -/
  ρ₁ : Fin 6 → F128
  /-- `r₁`, the `t` cycle coordinates after the row coordinates, low first. -/
  r₁ : Fin t → F128
  /-- The sent values `az`, `bz`, `cz`. -/
  values : SpartanOuterValues

/-- **The input claim**: the lane residual of the witness `Z` vanishes at every row and cycle,
`A[i, j] B′[i, j] + C″[i, j] = 0` for `i < 64` and `j < 2^t`. -/
def LaneResidualVanishes (Z : Fin 448 → Fin (2 ^ t) → F128) : Prop :=
  ∀ i j, Tables.laneResidual Encoding.theta Z i j = 0

/-- **The Sum-check claim after the draw of `τ`**: the lane residual read at `τ` is zero,
`∑_{i,j} eq(τ_{0..5}, i) eq(τ_{6..}, j) (A B′ + C″)[i, j] = 0`. -/
def LaneSumcheckClaim (τ : Fin (6 + t) → F128) (Z : Fin 448 → Fin (2 ^ t) → F128) : Prop :=
  twoPartValue (fun i => τ (Fin.castAdd t i)) (fun i => τ (Fin.natAdd 6 i))
    (Tables.laneResidual Encoding.theta Z) = 0

/-- **The true values** of the output claims at `(ρ, r)`: `A(ρ, r)`, `B′(ρ, r)`, `C″(ρ, r)` of
the witness `Z`, what the honest prover sends. -/
def laneTrueValues (Z : Fin 448 → Fin (2 ^ t) → F128) (ρ : Fin 6 → F128) (r : Fin t → F128) :
    SpartanOuterValues :=
  ⟨twoPartValue ρ r (Tables.laneA Z), twoPartValue ρ r (Tables.laneB Encoding.theta Z),
    twoPartValue ρ r (Tables.laneC Encoding.theta Z)⟩

/-! ## The member -/

/-- **The weight table** `eq(τ, (i, j)) = eq(τ_{0..5}, i) · eq(τ_{6..}, j)`. -/
def laneEqTable (τ : Fin (6 + t) → F128) : Fin (2 ^ 6) → Fin (2 ^ t) → F128 :=
  fun i j => eq (fun k => τ (Fin.castAdd t k)) (Protocol.bits i) *
    eq (fun k => τ (Fin.natAdd 6 k)) (Protocol.bits j)

/-- **The polynomial of the member** in the `6 + t` row and cycle variables,
`eq(τ, ·) A B′ + eq(τ, ·) C″`, of degree at most three in each variable. -/
def laneSummand (τ : Fin (6 + t) → F128) (Z : Fin 448 → Fin (2 ^ t) → F128) :
    MvPolynomial (Fin (6 + t)) F128 :=
  twoPartProd [laneEqTable τ, Tables.laneA Z, Tables.laneB Encoding.theta Z] +
    twoPartProd [laneEqTable τ, Tables.laneC Encoding.theta Z]

/-! ## The draw, the batch and the stage -/

variable (t)
variable {O : OracleBundle} (laneOf : O.Data → Fin 448 → Fin (2 ^ t) → F128)

/-- **The draw of `τ`**, from the zero-check `LaneResidualVanishes` to the Sum-check claim
`LaneSumcheckClaim`, with error `(6 + t) / |F|`. The grinding nonce that Rust reads and checks
before `τ` is omitted.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` (lines 69-86) -/
def laneOuterDraw : Stage O SpartanOuterInput (WithValue SpartanOuterInput (Fin (6 + t) → F128)) :=
  drawStage (Fin (6 + t) → F128) (fun _ d => LaneResidualVanishes (laneOf d))
    (fun x d => LaneSumcheckClaim x.value (laneOf d)) (((6 + t : ℕ) : ℝ≥0∞) / Fintype.card F128)

/-- **The outer batch**: one member on all `6 + t` rounds of degree three, with claim `0`,
polynomial `laneSummand` and term `eq(τ, r) (az bz + cz)`.
`crates/binary-jolt-verifier/src/stages/spartan/lane/spartan_outer.rs::expected_output`
(line 118) -/
def laneOuterBatch : Batch O (WithValue SpartanOuterInput (Fin (6 + t) → F128))
    (LaneOuterOutput t) where
  Member := Unit
  rounds := 6 + t
  window _ := .full
  degree _ := 3
  degree_pos _ := by omega
  deferred := none
  Points := Fin (6 + t) → F128
  SentOut := SpartanOuterValues
  points _ r := r
  claim _ _ := 0
  term x r v _ := eq x.value r * (v.az * v.bz + v.cz)
  makeOutput _ r _ v _ := ⟨fun i => r (Fin.castAdd t i), fun i => r (Fin.natAdd 6 i), v⟩
  summand x d _ := laneSummand x.value (laneOf d)
  honestSent _ r d :=
    laneTrueValues (laneOf d) (fun i => r (Fin.castAdd t i)) fun i => r (Fin.natAdd 6 i)
  Pre x d := LaneSumcheckClaim x.value (laneOf d)
  Post y d := y.values = laneTrueValues (laneOf d) y.ρ₁ y.r₁

/-- **`spartan.outer` over the lane witness `laneOf`**: the draw of `τ`, then the batch, from the
claim that the lane residual vanishes to the claims that `az`, `bz`, `cz` are `A`, `B′`, `C″` at
`(ρ₁, r₁)`. The steps are those of `spartanOuterStage`. -/
def laneOuterStage : Stage O SpartanOuterInput (LaneOuterOutput t) :=
  (laneOuterDraw t laneOf).seq (laneOuterBatch t laneOf).stage id

/-- **The input claim**: the lane residual of `laneOf d` vanishes. -/
theorem laneOuterStage_pre (x : SpartanOuterInput) (d : O.Data) :
    (laneOuterStage t laneOf).Pre x d ↔ LaneResidualVanishes (laneOf d) :=
  Iff.rfl

/-- **The output claims**: `az`, `bz`, `cz` are `A`, `B′`, `C″` of `laneOf d` at `(ρ₁, r₁)`. -/
theorem laneOuterStage_post (y : LaneOuterOutput t) (d : O.Data) :
    (laneOuterStage t laneOf).Post y d ↔ y.values = laneTrueValues (laneOf d) y.ρ₁ y.r₁ :=
  Iff.rfl

/-- **The error of `spartan.outer`** is `(4t + 25) / |F|`: `(6 + t) / |F|` at `τ`, `1 / |F|` at
`β` and `3 / |F|` at each of the `6 + t` rounds of degree three. -/
theorem laneOuterStage_errBound :
    (laneOuterStage t laneOf).errBound = (4 * t + 25 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (laneOuterBatch t laneOf).degree j = 3 := rfl
  have rounds : (laneOuterBatch t laneOf).rounds = 6 + t := rfl
  simp only [laneOuterStage, Stage.seq, laneOuterDraw, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-! ## The verifier's checks -/

/-- **The transcript of `spartan.outer` over a lane witness**, in transcript order: the point
`τ`, the batching coefficient `β`, the rounds and the sent values `az`, `bz`, `cz`. -/
def laneOuterTranscript (τ : Fin (6 + t) → F128) (β : Unit → F128)
    (rounds : OracleTranscript (laneOuterBatch t laneOf).roundsSpec)
    (sent : SpartanOuterValues) : OracleTranscript (laneOuterStage t laneOf).spec :=
  (laneOuterDraw t laneOf).seqTranscript (input := id) (laneOuterBatch t laneOf).stage
    ⟨τ, ⟨⟩⟩ ((laneOuterBatch t laneOf).transcript β rounds sent)

/-- **The verifier's checks of `spartan.outer` over a lane witness**, in transcript order, the
same as over a bit table (`eval_spartanOuter`): on the draws `τ` and `β`, the rounds and the sent
values, the round checks of the rounds decoded from the claim `0`, which give the point `r` and
the final value `v'`, then the terminal check `v' = β · eq(τ, r) · (az · bz + cz)`. The stage
outputs `ρ₁ = r_{0..5}`, `r₁ = r_{6..}` and the sent values. The witness enters no check: it is
read only by the output claims.
`crates/binary-jolt-verifier/src/stages/spartan/lane/spartan_outer.rs::expected_output`
(line 118) -/
theorem eval_laneOuter (x : SpartanOuterInput) (d : O.Data) (τ : Fin (6 + t) → F128)
    (β : Unit → F128) (rounds : OracleTranscript (laneOuterBatch t laneOf).roundsSpec)
    (sent : SpartanOuterValues) :
    ((laneOuterStage t laneOf).script x).eval d (laneOuterTranscript t laneOf τ β rounds sent) =
      let B := laneOuterBatch t laneOf
      let tr := B.decode 0 rounds
      let r := B.point tr
      (B.roundChecks 0 tr ++
          [⟨"terminal", decide (B.finalValue 0 tr =
            β () * (eq τ r * (sent.az * sent.bz + sent.cz)))⟩],
        ⟨fun i => r (Fin.castAdd t i), fun i => r (Fin.natAdd 6 i), sent⟩, d) := by
  have claim (y m) : (laneOuterBatch t laneOf).claim y m = 0 := rfl
  have window (m) : (laneOuterBatch t laneOf).window m = MemberWindow.full := rfl
  have sum (f : (laneOuterBatch t laneOf).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  dsimp -zeta only [laneOuterStage, laneOuterDraw, laneOuterTranscript]
  refine (eval_drawStage_seq (laneOuterBatch t laneOf) _ x d τ β rounds sent).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    claim, window, MemberWindow.idleScale_full, sum, mul_zero, mul_one,
    show (laneOuterBatch t laneOf).deferred = none from rfl, reduceCtorEq,
    ite_false, ne_eq, not_true_eq_false, false_or, Option.map_none]
  rfl

/-! ## The stage over a bit table -/

variable {admitted : Admitted} (bitsOf : O.Data → BitTable admitted)
  (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
  (route : Tables.RouteTensor :=
    Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat)

/-- The output claims over the admitted dimensions as output claims over `t = log T`. -/
def SpartanOuterOutput.toLane (y : SpartanOuterOutput admitted) : LaneOuterOutput admitted.logT :=
  ⟨y.ρ₁, y.r₁, y.values⟩

/-- **The input claim over a bit table is the lane input claim** at the witness
`outerLaneWitness` that `route` routes from the bit table and `rows`; with the defaults, the
RV64I witness. -/
theorem spartanOuterStage_pre_iff_lane (x : SpartanOuterInput) (d : O.Data) :
    (spartanOuterStage admitted bitsOf rows route).Pre x d ↔
      (laneOuterStage admitted.logT fun d => outerLaneWitness (bitsOf d) rows route).Pre x d :=
  Iff.rfl

/-- **The output claims over a bit table are the lane output claims** at the routed witness. -/
theorem spartanOuterStage_post_iff_lane (y : SpartanOuterOutput admitted) (d : O.Data) :
    (spartanOuterStage admitted bitsOf rows route).Post y d ↔
      (laneOuterStage admitted.logT fun d => outerLaneWitness (bitsOf d) rows route).Post
        y.toLane d :=
  Iff.rfl

/-- **The error over a bit table is the lane error.** -/
theorem spartanOuterStage_errBound_eq_lane :
    (spartanOuterStage admitted bitsOf rows route).errBound =
      (laneOuterStage admitted.logT fun d => outerLaneWitness (bitsOf d) rows route).errBound := by
  rw [spartanOuterStage_errBound admitted bitsOf rows route, laneOuterStage_errBound]

end BinaryJoltQed.Piop.Stages
