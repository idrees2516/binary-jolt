import BinaryJoltQed.Piop.Chains.Defs.Tick

/-!
# A shared tick whose product point and coefficients are one challenge

Rust's Keccak opening ends with the draw of the product point. The two batching coefficients
follow with no message between. Rust's grinding schedule prices the three field elements as one
row. The tick `tick` draws the point at the end of the second opening and the coefficients as a
second challenge. This file states the tick with the two draws merged into one challenge.

The second layer's opening is split (`SplitOpening`): a body, then a last draw of a point, then
a map to the Sum-check claim with no further move. The merged tick runs the first opening, the
body, the merged challenge, and then the same batched rounds, reports and closings as `tick`.

## Main definitions

* `SplitOpening`: an opening whose last move is the draw of a point.
* `oneDrawSpec`, `drawThen`: one challenge, then a map of the input and the challenge.
* `MergedChallenge`, `mergedCombine`, `mergedDraw`: the point and the coefficients as one draw.
* `mergedTick`, `mergedTickSpec`, `mergedTickError`: the shared tick with the merged draw.

## Where the merged tick is used

The full schedule runs `mergedChains` through `sharedTicksStep`
(`Piop/Composition/Full/Defs/Schedule/SharedTicks.lean`), so each of its shared ticks is a
`mergedTick` with the Keccak layer's split opening (`keccakSplitLayer`).
`mergedTickSpec_exactlyPricedBy` prices it, and
`Piop/Keccak/Chains/Proofs/MergedPairedErrorBound.lean` bounds its error. The merged tick reuses the batched
rounds, reports and closings of `tick`. `tick` and `chains` are not on the full schedule; they
keep their own soundness, price and error statements, and
`Piop/Keccak/Chains/Proofs/SplitOpening.lean` compares the merged tick's error with theirs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor CoreDefinitions Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### One draw -/

/-- The messages and challenges of one draw from `C`, with nothing after it. -/
abbrev oneDrawSpec (C : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge C OracleProtocolSpec.done

/-- **One draw, then a map.** The verifier draws `c` from `C`. The output is `f x c`. There is no
message and no check. -/
def drawThen {X Y C : Type} (f : X → C → Y) : Step O X Y (oneDrawSpec C) :=
  protocol
    input x, oracles data
    verifier sends challenge c : C
    output f x c, oracles data

/-! ### An opening split at its last draw -/

/-- **An opening whose last move is a draw.** It reduces a statement of type `Y` to a claim of
type `Claim` in three parts.
1. The body `body` runs the opening up to its last draw. Its output is `Mid`.
2. The verifier draws a point from `Point`.
3. The map `finish` forms the claim from the body's output and the point.
Rust's Keccak opening is of this form. The body sends the product coefficients and checks their
projection. The point is the product point `s`.
`crates/binary-jolt-keccak-gkr/src/verify.rs::layer_prologue` -/
structure SplitOpening (O : OracleBundle) (Y Claim : Type) where
  /-- What the verifier knows after the body. -/
  Mid : Type
  /-- The messages and challenges of the body. -/
  bodySpec : OracleProtocolSpec
  /-- The challenges of the body are uniform. -/
  [bodyUniform : Choreo.HasUniformChallenges bodySpec]
  /-- The opening up to its last draw. -/
  body : Step O Y Mid bodySpec
  /-- The round-by-round error of the body at each challenge. -/
  bodyError : ChallengeNode oracleRoles bodySpec → ℝ≥0∞
  /-- The set the last draw takes its point from. -/
  Point : Type
  /-- The point set is finite. -/
  [pointFintype : Fintype Point]
  /-- The point is drawn uniformly. -/
  [pointSampleable : SampleableType Point]
  /-- The claim from the body's output and the point. -/
  finish : Mid → Point → Claim
  /-- The round-by-round error of the last draw. -/
  pointError : ℝ≥0∞

attribute [instance] SplitOpening.bodyUniform SplitOpening.pointFintype
  SplitOpening.pointSampleable

/-- **What a split opening must provide**, for the language `input` before it, the language `mid`
after its body, and the claims `claims` after its point.
* `body`: the body reduces `input` to `mid`, under every side condition `extra`, as in
  `Layer.Sound`.
* `finish_mem`: from `mid`, every point gives a claim in `claims`. This is completeness.
* `point_le`: from outside `mid`, a uniform point gives a claim in `claims` with probability at
  most `pointError`. This is the soundness of the last draw.

Read `Pr{let s ← $ᵗ w.Point}[P s]` as the probability that a uniform point `s` satisfies `P`. -/
structure SplitOpening.Sound {C : Type} (w : SplitOpening O Y C) (input : Set (Y × O.Data))
    (mid : Set (w.Mid × O.Data)) (claims : Set (C × O.Data)) : Prop where
  /-- The body is secure from `input` to `mid`. -/
  body : ∀ extra : O.Data → Prop, Secure True w.body (restrict input extra)
    (restrict mid extra) (restrict mid extra) w.bodyError
  /-- From `mid`, every point gives a claim in `claims`. -/
  finish_mem : ∀ m d, (m, d) ∈ mid → ∀ s, (w.finish m s, d) ∈ claims
  /-- From outside `mid`, the point lands in `claims` with probability at most `pointError`. -/
  point_le : ∀ m d, (m, d) ∉ mid → Pr{let s ← $ᵗ w.Point}[(w.finish m s, d) ∈ claims] ≤
    w.pointError

/-- **The challenge of the merged draw**: the point of the second opening, then the two batching
coefficients. Rust draws them in this order with no message between.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
abbrev MergedChallenge {C : Type} (w : SplitOpening O Y C) : Type :=
  w.Point × (Fin 2 → F128)

/-! ### The merged tick -/

/-- **The statements after the merged draw.** The first layer's claim `c.1` stays. The second
layer's claim is `finish` at the point `r.1`. The combined claim is the coefficients `r.2`
against the two claimed sums, as in `drawCoefficients`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` (`prelude`) -/
def mergedCombine (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    (c : u.Claim × w.Mid) (r : MergedChallenge w) : u.Claim × v.Claim × Combined :=
  (c.1, w.finish c.2 r.1,
    r.2 ⬝ᵥ ![u.claimedSum c.1, v.claimedSum (w.finish c.2 r.1)], r.2, fun _ => ())

/-- **The merged draw.** The verifier draws the point and the two coefficients as one challenge.
It forms the second layer's claim and the combined claim (`mergedCombine`). -/
def mergedDraw (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    Step O (u.Claim × w.Mid) (u.Claim × v.Claim × Combined) (oneDrawSpec (MergedChallenge w)) :=
  drawThen (mergedCombine u v w)

/-- The messages and challenges from the merged draw on. -/
abbrev mergedBatchSpec (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    OracleProtocolSpec :=
  FreeM.append (oneDrawSpec (MergedChallenge w)) fun _ => tickSumcheckSpec u v

/-- The merged draw, the batched rounds, the reports and the closings. -/
def mergedBatch (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    Step O (u.Claim × w.Mid) (X × Y) (mergedBatchSpec u v w) :=
  fun c => (mergedDraw u v w c).bind fun z => tickSumcheck u v z.1 z.2.1 z.2.2

/-- **The messages and challenges of the merged tick**, in order: the first layer's opening, the
body of the second opening, the merged draw, and then `tickSumcheckSpec` as in `tick`. -/
abbrev mergedTickSpec (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    OracleProtocolSpec :=
  FreeM.append u.openSpec fun _ => FreeM.append w.bodySpec fun _ => mergedBatchSpec u v w

/-- **A shared tick with the point and the coefficients drawn as one challenge.**
1. The first layer opens.
2. The body of the second opening runs. For Keccak it sends the product values and checks them.
3. The verifier draws the point and the two coefficients as one challenge (`mergedDraw`).
4. The batched rounds, the reports and the closings run as in `tick` (`tickSumcheck`).

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`,
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
def mergedTick (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    Step O (X × Y) (X × Y) (mergedTickSpec u v w) :=
  fun x => (u.opening x.1).bind fun cu => (w.body x.2).bind fun m => mergedBatch u v w (cu, m)

/-- **The round-by-round error from the batched rounds on.** It is the tail of `tickError`.
Round `j` costs $d_j/|\mathbb{F}|$. The reports cost nothing. The closings cost their errors. -/
def tickSumcheckError (u : Layer O X) (v : Layer O Y) :
    ChallengeNode oracleRoles (tickSumcheckSpec u v) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickRoundsSpec u v)
    (fun _ => tickAfterSpec u v)
    (scheduledRbrError (tickBound u v) (degreeLeftOf (tickSchedule u v)) (tickRounds u v))
    fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickReportsSpec u v)
    (fun _ => tickClosingSpec u v) (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.closeSpec (fun _ => v.closeSpec)
    u.closeError fun _ => v.closeError

/-- **The round-by-round error of the merged tick.** Each line is one level of the nesting.
1. The first layer's opening: `u.openError`.
2. The body of the second opening: `w.bodyError`.
3. The merged draw: `w.pointError + 1/|F|`, the point's error plus the coefficients' error.
4. The batched rounds, the reports and the closings: `tickSumcheckError`.

`tickError` puts the point's error and $1/|\mathbb{F}|$ on two nodes. Here they sit on one node.
So the sum along every path is the same when `v.openError` is the body's plus the point's. -/
def mergedTickError (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    ChallengeNode oracleRoles (mergedTickSpec u v w) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.openSpec
    (fun _ => FreeM.append w.bodySpec fun _ => mergedBatchSpec u v w) u.openError fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles w.bodySpec (fun _ => mergedBatchSpec u v w)
    w.bodyError fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oneDrawSpec (MergedChallenge w))
    (fun _ => tickSumcheckSpec u v)
    (fun _ => w.pointError + (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ => tickSumcheckError u v

/-- The challenges of the merged tick are uniform. -/
instance mergedTickSpec.uniform (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim) :
    Choreo.HasUniformChallenges (mergedTickSpec u v w) :=
  inferInstance

end BinaryJoltQed.Piop.Chains
