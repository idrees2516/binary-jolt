import BinaryJoltQed.Piop.Chains.Defs.Layer

/-!
# One shared tick of two layer sum-checks

A shared tick (`tick`) batches one layer of each stream into a single Sum-check. It runs, in
order: the opening of the first layer, the opening of the second layer, a draw of two batching
coefficients, the batched rounds, the reports of both layers, the terminal check, the closing of
the first layer and the closing of the second layer.

Both layers use the first rounds of the tick, and the shorter one is padded by zero extension
(`tickPolynomial`). The degree of a round is the larger of the two layers' degrees in that round
(`tickSchedule`).

The Keccak opening draws its product point. The two batching coefficients follow as plain
samples from the whole field. The grinding nonces of the shared rounds are a Fiat-Shamir matter
and are not modelled here.

## Main definitions

* `tickPolynomial`, `tickSchedule`, `tickExpected`: the batched summand of a shared tick, its
  degrees, and the value the terminal check expects.
* `firstPoint`, `secondPoint`: each layer's part of the tick's point.
* `tick`, `tickSpec`, `tickError`: one shared tick.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor CoreDefinitions Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### The batched summand of a shared tick -/

/-- The number of rounds of a shared tick: the larger of the two layers' rounds.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
def tickRounds (u : Layer O X) (v : Layer O Y) : ℕ :=
  max u.rounds v.rounds

/-- The first layer's rounds fit in the tick's rounds. -/
theorem rounds_le_tickRounds_left (u : Layer O X) (v : Layer O Y) : u.rounds ≤ tickRounds u v :=
  le_max_left _ _

/-- The second layer's rounds fit in the tick's rounds. -/
theorem rounds_le_tickRounds_right (u : Layer O X) (v : Layer O Y) : v.rounds ≤ tickRounds u v :=
  le_max_right _ _

/-- The first `n` coordinates of a point with `total ≥ n` coordinates. A layer in a shared tick
uses the first rounds of the tick, so its point is this head of the tick's point.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` (`bitz_point`) -/
def headPoint {total : ℕ} (n : ℕ) (fits : n ≤ total) (point : Fin total → F128) :
    Fin n → F128 :=
  fun j => point (Fin.castLE fits j)

/-- A polynomial in `n` variables as a polynomial in `total ≥ n` variables: variable `j` stays
variable `j`. -/
def headEmbed {n total : ℕ} (fits : n ≤ total) (P : MvPolynomial (Fin n) F128) :
    MvPolynomial (Fin total) F128 :=
  rename (Fin.castLE fits) P

/-- **The tail selector**: the product of $1 - X_j$ over the variables $j \ge n$. On the
Boolean cube it is $1$ when those coordinates are $0$, and $0$ otherwise. It pads a layer with
`n` rounds by zero extension, so the layer's sum over the tick's cube is its own sum. -/
def tailSelector (total n : ℕ) : MvPolynomial (Fin total) F128 :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin total => n ≤ (j : ℕ)), (1 - MvPolynomial.X j)

/-- **The tail scale**: the tail selector at a point, the product of $1 - r_j$ over $j \ge n$.
`jolt-sumcheck/src/batch.rs::BatchPrelude::member_output_scale` -/
def tailScale {total : ℕ} (n : ℕ) (point : Fin total → F128) : F128 :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin total => n ≤ (j : ℕ)), (1 - point j)

/-- **The batched summand of a shared tick**, with coefficients $\alpha_0, \alpha_1$:
$\alpha_0 \cdot P_0 \cdot \mathrm{sel}_0 + \alpha_1 \cdot P_1 \cdot \mathrm{sel}_1$.
Here $P_i$ is the summand of layer $i$ on the first rounds, and $\mathrm{sel}_i$ is its tail
selector. Rust gives each layer the window that starts at round `0`.
`crates/binary-jolt-verifier/src/chains.rs::Tick::prelude` -/
def tickPolynomial (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) (data : O.Data) : MvPolynomial (Fin (tickRounds u v)) F128 :=
  C (coefficients 0) * tailSelector (tickRounds u v) u.rounds *
      headEmbed (rounds_le_tickRounds_left u v) (u.summand cu data) +
    C (coefficients 1) * tailSelector (tickRounds u v) v.rounds *
      headEmbed (rounds_le_tickRounds_right u v) (v.summand cv data)

/-- The degree of round `j` of a layer with the degrees `degrees`, padded to `1` after its last
round. The tail selector has degree one in those rounds. -/
def headDegree {n : ℕ} (degrees : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then degrees ⟨j, h⟩ else 1

/-- **The degree of each round of a shared tick**: the larger of the two layers' padded
degrees. With BitZ degree `5` and Keccak degree `3`, this is `5` on the BitZ rounds and `3`
after them, as in Rust (`tickSchedule_eq_of_constant` in the proofs).
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
def tickSchedule (u : Layer O X) (v : Layer O Y) (j : Fin (tickRounds u v)) : ℕ :=
  max (headDegree u.degrees j) (headDegree v.degrees j)

/-- The degree bound of the tick's summand: the largest degree of its rounds. -/
def tickBound (u : Layer O X) (v : Layer O Y) : ℕ :=
  Finset.univ.sup (tickSchedule u v)

/-- The point of a tick, read from the challenges its rounds recorded. -/
def tickPoint (u : Layer O X) (v : Layer O Y) (challenges : List F128) :
    Fin (tickRounds u v) → F128 :=
  pointOfChallenges (tickRounds u v) challenges

/-- The first layer's part of a tick point: its first `u.rounds` coordinates.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` (`bitz_point`) -/
def firstPoint (u : Layer O X) (v : Layer O Y) (point : Fin (tickRounds u v) → F128) :
    Fin u.rounds → F128 :=
  headPoint u.rounds (rounds_le_tickRounds_left u v) point

/-- The second layer's part of a tick point: its first `v.rounds` coordinates.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` (`keccak_point`) -/
def secondPoint (u : Layer O X) (v : Layer O Y) (point : Fin (tickRounds u v) → F128) :
    Fin v.rounds → F128 :=
  headPoint v.rounds (rounds_le_tickRounds_right u v) point

/-- **The value the terminal check expects**, from the reports `ru` and `rv`:
$\alpha_0 \cdot s_0 \cdot t_0 + \alpha_1 \cdot s_1 \cdot t_1$, with $s_i$ the tail scale and
$t_i$ the term of layer $i$ at its own point.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tickExpected (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) (point : Fin (tickRounds u v) → F128)
    (ru : u.Report) (rv : v.Report) : F128 :=
  coefficients 0 * tailScale u.rounds point *
      u.term cu (firstPoint u v point) ru +
    coefficients 1 * tailScale v.rounds point *
      v.term cv (secondPoint u v point) rv

/-! ### One shared tick -/

/-- The messages after the rounds of a shared tick: the first layer's report, then the second
layer's report. -/
abbrev tickReportsSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  OracleProtocolSpec.message u.Report fun _ =>
    OracleProtocolSpec.message v.Report fun _ => OracleProtocolSpec.done

/-- **The reports and the terminal check of a shared tick.** The prover sends the first layer's
report, then the second layer's report, each at its layer's point. The verifier checks that the
final claim of the rounds equals `tickExpected`. The output is each layer's claim, point and
report.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tickReports (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) :
    Step O (Final O (tickBound u v)) (u.Ending × v.Ending) (tickReportsSpec u v) :=
  protocol
    input (finalClaim, (_, challenges)), oracles data
    prover sends reportFirst : u.Report :=
      u.report cu (firstPoint u v (tickPoint u v challenges)) data
    prover sends reportSecond : v.Report :=
      v.report cv (secondPoint u v (tickPoint u v challenges)) data
    verifier checks "tick terminal" : finalClaim =
      tickExpected u v cu cv coefficients (tickPoint u v challenges) reportFirst reportSecond
    output ((cu, firstPoint u v (tickPoint u v challenges), reportFirst),
      (cv, secondPoint u v (tickPoint u v challenges), reportSecond)),
      oracles data

/-- The messages and challenges of the two closings. -/
abbrev tickClosingSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  FreeM.append u.closeSpec fun _ => v.closeSpec

/-- **The closings of a shared tick**: the first layer's closing, then the second layer's.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tickClosings (u : Layer O X) (v : Layer O Y) :
    Step O (u.Ending × v.Ending) (X × Y) (tickClosingSpec u v) :=
  fun z => (u.closing z.1).bind fun x => (v.closing z.2).mapStmt fun y => (x, y)

/-- The messages and challenges after the rounds of a shared tick. -/
abbrev tickAfterSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  FreeM.append (tickReportsSpec u v) fun _ => tickClosingSpec u v

/-- The reports, the terminal check and the closings of a shared tick. -/
def tickAfterRounds (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim)
    (coefficients : Fin 2 → F128) :
    Step O (Final O (tickBound u v)) (X × Y) (tickAfterSpec u v) :=
  fun final => (tickReports u v cu cv coefficients final).bind (tickClosings u v)

/-- The batched rounds of a shared tick, round `j` with degree `tickSchedule u v j`. -/
abbrev tickRoundsSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  scheduledSumcheckProtocolSpec (tickBound u v) (degreeLeftOf (tickSchedule u v)) (tickRounds u v)

/-- The messages and challenges from the batched rounds on. -/
abbrev tickSumcheckSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  FreeM.append (tickRoundsSpec u v) fun _ => tickAfterSpec u v

/-- The combined claim, the coefficients, and ArkLib's unit statements of the two claims. -/
abbrev Combined : Type :=
  F128 × (Fin 2 → F128) × (Fin 2 → Unit)

/-- The batched rounds on the combined claim, then the reports and closings. -/
def tickSumcheck (u : Layer O X) (v : Layer O Y) (cu : u.Claim) (cv : v.Claim) :
    Step O Combined (X × Y) (tickSumcheckSpec u v) :=
  fun c => (runRounds (tickBound u v) (tickSchedule u v) (tickPolynomial u v cu cv c.2.1)
    c.1).bind (tickAfterRounds u v cu cv c.2.1)

/-- **The draw of the two batching coefficients.** The verifier draws independent uniform
coefficients and combines the two claimed sums with them (ArkLib's `Batching.combineClaims`).
Rust draws $\alpha_0$, then $\alpha_1$, with no message between them, so this is the same draw.
Both are plain samples from the whole field, with no redraw. Only the product point, drawn just
before them in the Keccak opening, avoids the subfield.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def drawCoefficients :
    Step O (Fin 2 → F128) Combined (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) :=
  fun claims => Batching.combineClaims (Stmt := fun _ => Unit) (B := O)
    (independentGenerator (Fin 2) F128) Unit (fun i => (claims i, ()))

/-- The messages and challenges from the coefficient draw on. -/
abbrev tickBatchSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  FreeM.append (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) fun _ => tickSumcheckSpec u v

/-- The coefficient draw, the batched rounds, the reports and the closings. -/
def tickBatch (u : Layer O X) (v : Layer O Y) :
    Step O (u.Claim × v.Claim) (X × Y) (tickBatchSpec u v) :=
  fun c => (drawCoefficients ![u.claimedSum c.1, v.claimedSum c.2]).bind
    (tickSumcheck u v c.1 c.2)

/-- **The messages and challenges of a shared tick**, in order: the first layer's opening, the
second layer's opening, the coefficient draw, the batched rounds, the two reports, and the two
closings. -/
abbrev tickSpec (u : Layer O X) (v : Layer O Y) : OracleProtocolSpec :=
  FreeM.append u.openSpec fun _ => FreeM.append v.openSpec fun _ => tickBatchSpec u v

/-- **A shared tick**: one layer of each stream, batched into one Sum-check.
1. The first layer opens. Rust's BitZ opening binds its derived claim through an empty hook,
   a no-op on the transcript.
2. The second layer opens; Rust's Keccak opening sends the product values and draws a point.
3. The verifier draws two coefficients and combines the two claimed sums.
4. Sum-check runs over `tickPolynomial` for `tickRounds` rounds, round `j` with degree
   `tickSchedule u v j`. The prover sends `tickSchedule u v j` field elements in round `j`.
5. The prover sends the two reports, and the verifier checks the final claim (`tickReports`).
6. The first layer closes, then the second layer closes.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tick (u : Layer O X) (v : Layer O Y) : Step O (X × Y) (X × Y) (tickSpec u v) :=
  fun x => (u.opening x.1).bind fun cu => (v.opening x.2).bind fun cv => tickBatch u v (cu, cv)

/-- **The round-by-round error of a shared tick.** The nested `combineDraw` follows the tick's
order. Each line below is one level of the nesting.
1. The first layer's opening: `u.openError`.
2. The second layer's opening: `v.openError`. For Keccak this includes the product point.
3. The coefficient draw: $1/|\mathbb{F}|$.
4. Round `j` of the batched rounds: $d_j/|\mathbb{F}|$, with $d_j$ = `tickSchedule u v j`.
5. The two reports: no challenge, so no error.
6. The first layer's closing, `u.closeError`, then the second's, `v.closeError`.

Rust's grinding schedule prices the product point and the two coefficients as one squeeze of three
field elements. Here they are two challenges, items 2 and 3. -/
def tickError (u : Layer O X) (v : Layer O Y) :
    ChallengeNode oracleRoles (tickSpec u v) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.openSpec
    (fun _ => FreeM.append v.openSpec fun _ => tickBatchSpec u v) u.openError fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles v.openSpec (fun _ => tickBatchSpec u v)
    v.openError fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) (fun _ => tickSumcheckSpec u v)
    (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickRoundsSpec u v)
    (fun _ => tickAfterSpec u v)
    (scheduledRbrError (tickBound u v) (degreeLeftOf (tickSchedule u v)) (tickRounds u v))
    fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (tickReportsSpec u v)
    (fun _ => tickClosingSpec u v) (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles u.closeSpec (fun _ => v.closeSpec)
    u.closeError fun _ => v.closeError

/-- The challenges of the reports are uniform: there are none. -/
instance tickReportsSpec.uniform (u : Layer O X) (v : Layer O Y) :
    Choreo.HasUniformChallenges (tickReportsSpec u v) :=
  inferInstance

/-- The challenges of the two closings are uniform. -/
instance tickClosingSpec.uniform (u : Layer O X) (v : Layer O Y) :
    Choreo.HasUniformChallenges (tickClosingSpec u v) :=
  Choreo.HasUniformChallenges.append u.closeSpec fun _ => v.closeSpec

/-- The challenges of the batched rounds are uniform. -/
instance tickRoundsSpec.uniform (u : Layer O X) (v : Layer O Y) :
    Choreo.HasUniformChallenges (tickRoundsSpec u v) :=
  inferInstance

/-- The coefficient draw is uniform. -/
instance coefficientsSpec.uniform :
    Choreo.HasUniformChallenges (Batching.combineClaimsProtocolSpec (Fin 2 → F128)) :=
  inferInstance

/-- The challenges of a shared tick are uniform. -/
instance tickSpec.uniform (u : Layer O X) (v : Layer O Y) :
    Choreo.HasUniformChallenges (tickSpec u v) :=
  inferInstance

end BinaryJoltQed.Piop.Chains
