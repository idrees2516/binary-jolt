import BinaryJoltQed.Piop.Stages.Spartan.Outer
import BinaryJoltQed.Protocol.Catalogue.Semantics

/-!
# The RV64I stage `router.slots`

`spartan.outer` leaves the claims `az = A(ρ₁, r₁)`, `bz = B′(ρ₁, r₁)` and `cz = C″(ρ₁, r₁)` on
the three lane factors. `router.slots` reduces them to one claim per lane router `ρ` (Variant,
Shift, Memory, Compare, Branch) about its fold at a short slot point `x ∈ F¹⁷`. With the lane
coefficients `c = (c_A, c_B)` the verifier draws, the claim of the paper's slot-routing sum-check
(`eq:piop-2a`), which follows from the routing identity `eq:piop-routing` and
`∑_j eq(r₁, j) = 1`, is

`c_A · az + c_B · bz + cz + θ⁴ eq(ρ₁, 1) = ∑_{u ∈ {0,1}^17} ∑_ρ W_ρ(u) · Fold_ρ(u)`,

where `W_ρ(u)` is the public route weight of router `ρ` at `u` (`EvalContext.routeWeight`) and
`Fold_ρ(u) = ∑_j eq(r₁, j) Source_ρ(u_src, j) Select_ρ(u_sel, j)` its fold, read at the source
slots of `u` and then its selector slots (`slotFold`). The term `θ⁴ eq(ρ₁, 1)` is Rust's
`ControlOne`, the weight of the constant one of the control column that no router supplies. The
stage runs one Sum-check over the 17 slot variables on `∑_ρ W̃_ρ · F̃old_ρ`, the product of the
extensions of the two tables on the cube, of degree two in each variable. This is the paper's
slot-routing sum-check (§4, "Routers", paragraph "The slot-routing sum-check", equation
`eq:piop-2a`).

The block `routerSlots` is two stages in sequence:

```
protocol
  input y
  run drawn ← fun _ => (slotsDraw admitted bitsOf).script y
  run z, oracles o ← fun _ => (slotsBatch admitted bitsOf).stage.script drawn
  output z, oracles o
```

* `y` is the output of `spartan.outer` (`SpartanOuterOutput`): `ρ₁`, `r₁` and `az`, `bz`, `cz`.
  The input claims of the stage are its output claims, `y.values = outerTrueValues …`.
* The first `run` draws `c = (c_A, c_B)` (`slotsDraw`) and turns the input claims into the
  Sum-check claim that the left side above equals the cube sum (`SlotSumcheckClaim`).
* The second `run` is the batch `slotsBatch`, one member on all 17 rounds of degree two: it draws
  `β`, runs the rounds from `β · (c_A · az + c_B · bz + cz + θ⁴ eq(ρ₁, 1))` to the point `x` and
  the final value `v'`, reads the five folds `f_ρ`, and checks `v' = β ∑_ρ W_ρ(x) · f_ρ`.
* The output `z` holds `r₁`, `x` and the five folds (`RouterSlotsOutput`); its claims say that
  `f_ρ = Fold_ρ(x)` for each router.

## Main definitions

* `RouterSlotsFolds`, `RouterSlotsOutput`: the sent folds and the output claims.
* `slotContext`, `slotWeight`, `slotFold`, `slotClaim`: the route weight `W_ρ`, the fold
  `Fold_ρ` and the input claim `c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)`.
* `slotWeightTable`, `slotFoldTable`, `slotSummand`: the two tables on the cube and the member's
  polynomial.
* `SlotSumcheckClaim`, `slotTrueFolds`: the Sum-check claim after the draw and the true folds.
* `SlotRoutingIdentity`, `SlotWeightMultilinear`, `SlotFoldMultilinear`: the facts of the route
  algebra that the certificate uses, proved in `Router/SlotsRoute.lean`.
* `slotsDraw`, `slotsBatch`, `routerSlotsStage`, `routerSlots`: the draw, the batch, the stage and
  its block.
* `routerSlotsTranscript`: the transcript.

## Main statements

* `routerSlotsStage_pre`, `routerSlotsStage_post`: the input and output claims.
* `routerSlotsStage_pre_iff_outer_post`: the input claims are the output claims of
  `spartan.outer`.
* `routerSlotsStage_errBound`: the error is `36 / |F|`.
* `routerSlots_eq_script`: the block is the script of the stage, by `rfl`.
* `routerSlots_eq_bind`: the block is the draw followed by the batch, by `rfl`.
* `eval_routerSlots`: the verifier's checks on a full transcript, in transcript order.

`Router/SlotsCert.lean` certifies the stage (`routerSlotsStage_cert`).

## Implementation notes

The model covers RV64I with a public program: no gather, no straddle record and no M. There Rust
runs the batch as an ordinary batch, not in prefix mode
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, the rounds at line 735). The batch's
own challenges `c_A`, `c_B`
(`crates/binary-jolt-verifier/src/claims/router_short_lane.rs::RouterShortChallenges`, lines 25-34)
are drawn before the batch starts
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:212`), and this model draws them as
one challenge in `F²`. `engine.rs::verify` then reads the prepared input claims (line 707) and draws
the coefficient `β` (line 726). Rust reads a grinding nonce with each round message
(`sumcheck/stream.rs::Channel::reduce_window`, lines 162-180), which this model omits, as in
`spartan.outer`.

Rust's member term is `∑_ρ RouteWeight(ρ)(x) · fold_ρ`
(`RouterShortLaneSymbolic::output_expression` at
`crates/binary-jolt-verifier/src/claims/router_short_lane.rs:74-85`), with `RouteWeight`
computed in closed form at `x`
(`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::route_weight`, lines 81-99);
`Verifier.Stages.Router.Weights.routeWeights_eq` and `routeWeight_points` identify it with
`EvalContext.routeWeight`, which `slotWeight` reads. Each fold opens at `restriction_for(ρ, x)`,
the source slots and then the selector slots of `x`
(`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::derive_opening_points`, lines
117-131), which is `slotFold`. All five folds open at restrictions of one point, from which Rust
recovers `x` (`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::output_point`,
lines 62-68); here the batch point is `x`.

The output record carries `r₁` on from `spartan.outer`, because the fold claims name it; Rust's
`router.cycles` reads `r₁` from the output of `spartan.outer` itself
(`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream`, lines 106-120,
through `batch`, line 173).

## References

* `sections/04_piop.tex` of the paper, subsection "Routers" (`sec:piop-routers`), paragraphs
  "The slot-routing sum-check" (`eq:piop-2a`) and "Computing `W_r(x)`".
* `crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`
  (lines 92-111), `slot_batch` (lines 123-143) and `lane_inputs` (lines 113-121): the input point
  `ρ₁ ‖ r₁` and the input values `az`, `bz`, `cz`.
* `crates/binary-jolt-verifier/src/claims/router_short_lane.rs::RouterShortLaneSymbolic`
  (lines 37-38) and its `SymbolicSumcheck` impl (lines 39-86): 17 rounds of degree two, the input
  expression `c_A az + c_B bz + cz + ControlOne` and the output expression.
* `crates/binary-jolt-verifier/src/stages/router/slots/mod.rs::RouterSlotsBatchSumchecks`
  (lines 13-18), the one member, and
  `crates/binary-jolt-verifier/src/claims/router_short.rs::RouterShortOutputClaims` (lines 6-22):
  the five folds in the order Variant, Shift, Memory, Compare, Branch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (admitted : Admitted)

/-! ## The claims -/

/-- **The five folds that `router.slots` sends**, in wire order.
`crates/binary-jolt-verifier/src/claims/router_short.rs::RouterShortOutputClaims` (lines 6-22);
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::expand` (lines 157-169) -/
@[ext]
structure RouterSlotsFolds where
  /-- The claimed value of `Fold_V(x)`. -/
  variant : F128
  /-- The claimed value of `Fold_S(x)`. -/
  shift : F128
  /-- The claimed value of `Fold_M(x)`. -/
  memory : F128
  /-- The claimed value of `Fold_C(x)`. -/
  compare : F128
  /-- The claimed value of `Fold_B(x)`. -/
  branch : F128

/-- The claimed fold of router `ρ`. -/
def RouterSlotsFolds.get (f : RouterSlotsFolds) : LaneRouter → F128
  | .variant => f.variant
  | .shift => f.shift
  | .memory => f.memory
  | .compare => f.compare
  | .branch => f.branch

/-- The folds with value `v ρ` for each router `ρ`. -/
def RouterSlotsFolds.ofFn (v : LaneRouter → F128) : RouterSlotsFolds :=
  ⟨v .variant, v .shift, v .memory, v .compare, v .branch⟩

/-- **The output claims of `router.slots`**: the cycle point `r₁` of `spartan.outer`, the slot
point `x` and the sent folds, which claim the folds of the five routers at `x`.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::Output` (lines 21-30). Rust's
`Output` also carries `memory`, the bigint bridge's `c_mem` (verify.rs:27-29), which is `None`
without the bigint bridge (`Output::new`, verify.rs:57) and which this RV64I model omits; it does
not carry `r₁`. -/
structure RouterSlotsOutput where
  /-- The cycle point `r₁` of `spartan.outer`, which the fold claims name. -/
  r₁ : Fin admitted.logT → F128
  /-- The slot point `x`, low first; its first six coordinates are the bit point. -/
  x : Fin 17 → F128
  /-- The sent folds. -/
  folds : RouterSlotsFolds

/-! ## The route weight, the fold and the claim -/

/-- **The evaluation context of the route weight**: the admitted layout with the row point `ρ₁`,
the lane coefficients `c` and the slot point `x`; the fields that the route weight does not read
are zero. -/
def slotContext (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128) :
    EvalContext F128 where
  logT := admitted.logT
  widths := admitted.widths
  dims := admitted.dims
  pub := admitted.pub
  inputRam := admitted.inputRam
  protectedWords := admitted.protectedWords
  lowestAddress := admitted.lowestAddress.toBitVec
  encoded := admitted.encoded
  pcRange := admitted.pcRange
  θ := Encoding.theta
  ρ₁ := ρ₁
  laneA := c 0
  laneB := c 1
  x := x
  τ := 0
  r₁ := 0
  r₃ := 0
  τOut := 0
  aRam := 0
  r₄ := 0
  r₅ := 0
  aBc := 0
  r₆ := 0
  γRead := 0
  γProtect := 0
  γRamVal := 0
  γBc := 0
  γRamRa := 0
  δ := 0
  μ := 0

/-- **The route weight** `W_ρ(x)` of router `ρ` at the slot point `x`, Rust's
`RouteWeight(ρ)`: `Idle_ρ(x) ∑_{c,s,h} Route_ρ[c, s, h] w(c) eq(x_src, s) eq(x_sel, h)`, where
`w(c)` is the lane weight of witness column `c` at `ρ₁` with the coefficients `c_A`, `c_B`
(`EvalContext.routeWeight`).
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::route_weight` (lines 81-99) -/
def slotWeight (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128) (ρ : LaneRouter) :
    F128 :=
  (slotContext admitted ρ₁ c x).routeWeight ρ

/-- **The fold** `Fold_ρ(x)` of router `ρ` at the slot point `x`: the extension of the fold table
`Fold_ρ[s, h] = ∑_j eq(r₁, j) Source_ρ[s, j] Select_ρ[h, j]` (`Tables.routerFold`) at the source
slots of `x`, then its selector slots, Rust's opening point `restriction_for(ρ, x)`.
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::derive_opening_points`
(lines 117-131) -/
def slotFold (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) : F128 :=
  twoPartValue (fun i => x (ρ.sourceSlot i)) (fun i => x (ρ.selectSlot i))
    (Tables.routerFold admitted.widths (fieldTable w) admitted.pub (fun j => eq r₁ (bits j)) ρ)

/-- **The input claim of the member**, `c_A · az + c_B · bz + cz + θ⁴ eq(ρ₁, 1)`: the values of
`spartan.outer` combined by the lane coefficients, plus Rust's `ControlOne`, the weight
`θ⁴ eq(ρ₁, 1)` of the constant one of the control column.
`RouterShortLaneSymbolic::input_expression` at
`crates/binary-jolt-verifier/src/claims/router_short_lane.rs:60-73`; `ControlOne` is
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::derive_input_term` (lines 136-148) -/
def slotClaim (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (v : SpartanOuterValues) : F128 :=
  c 0 * v.az + c 1 * v.bz + v.cz + Encoding.theta ^ 4 * eq ρ₁ (bits (1 : Fin (2 ^ 6)))

/-- **The route weight on the cube**: `W_ρ(u)` at the vertex `u` of index `k`. -/
def slotWeightTable (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (ρ : LaneRouter) :
    Fin (2 ^ 17) → F128 :=
  fun k => slotWeight admitted ρ₁ c (bits k) ρ

/-- **The fold on the cube**: `Fold_ρ(u)` at the vertex `u` of index `k`. -/
def slotFoldTable (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (ρ : LaneRouter) :
    Fin (2 ^ 17) → F128 :=
  fun k => slotFold admitted w r₁ (bits k) ρ

/-- **The polynomial of the member** in the 17 slot variables: `∑_ρ W̃_ρ · F̃old_ρ`, the sum over
the routers of the product of the extensions of the two tables on the cube, of degree at most two
in each variable. -/
def slotSummand (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (w : BitTable admitted)
    (r₁ : Fin admitted.logT → F128) : MvPolynomial (Fin 17) F128 :=
  ∑ ρ, onePartProd [slotWeightTable admitted ρ₁ c ρ, slotFoldTable admitted w r₁ ρ]

/-- **The Sum-check claim after the draw of `c`**: the member's input claim is the cube sum
`∑_{u ∈ {0,1}^17} ∑_ρ W_ρ(u) · Fold_ρ(u)`. -/
def SlotSumcheckClaim (y : SpartanOuterOutput admitted) (c : Fin 2 → F128)
    (w : BitTable admitted) : Prop :=
  slotClaim y.ρ₁ c y.values =
    ∑ k, ∑ ρ, slotWeightTable admitted y.ρ₁ c ρ k * slotFoldTable admitted w y.r₁ ρ k

/-- **The true folds** at `x`: `Fold_ρ(x)` for each router. They are what the honest prover
sends. -/
def slotTrueFolds (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (x : Fin 17 → F128) :
    RouterSlotsFolds :=
  RouterSlotsFolds.ofFn (slotFold admitted w r₁ x)

/-! ## The facts of the route algebra -/

/-- **The slot-routing identity**: the paper's `eq:piop-2a` at the true values of the lane
factors, obtained from the routing identity `eq:piop-routing`, which holds here because the model
defines the routed witness by the routes (`Tables.routedWitness`):
`c_A A(ρ₁, r₁) + c_B B′(ρ₁, r₁) + C″(ρ₁, r₁) + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`, for every
witness table, point and pair of coefficients. Each lane factor is a sum over the witness columns
of `w(c)` times the routed witness, which is a sum over routes of a route bit times a source and a
selector entry, plus the constant one of the control column; regrouping router by router gives
the cube sum. It makes the honest prover's claim true;
`slotRoutingIdentity` proves it.
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::RouterShortLane` (lines 18-29) -/
def SlotRoutingIdentity : Prop :=
  ∀ (w : BitTable admitted) (ρ₁ : Fin 6 → F128) (r₁ : Fin admitted.logT → F128)
    (c : Fin 2 → F128),
    slotClaim ρ₁ c (outerTrueValues w ρ₁ r₁) =
      ∑ k, ∑ ρ, slotWeightTable admitted ρ₁ c ρ k * slotFoldTable admitted w r₁ ρ k

/-- **The route weight is multilinear in the slot point**: its value at `x` is
the extension of its values on the cube, `W̃_ρ(x) = W_ρ(x)`. The idle factor and the equality
factors of the source and selector slots read disjoint slots, each to degree one. Rust computes
the weight at `x` in closed form
(`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::route_weight`, lines 81-99). -/
def SlotWeightMultilinear : Prop :=
  ∀ (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128) (ρ : LaneRouter),
    mleAt x (slotWeightTable admitted ρ₁ c ρ) = slotWeight admitted ρ₁ c x ρ

/-- **The fold is multilinear in the slot point**: its value at `x` is the
extension of its values on the cube, `F̃old_ρ(x) = Fold_ρ(x)`. The source and selector slots of a
router are disjoint, and the fold does not read its idle slots
(`crates/binary-jolt-verifier/src/public/routes.rs::restriction_for`, line 347). -/
def SlotFoldMultilinear : Prop :=
  ∀ (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter), mleAt x (slotFoldTable admitted w r₁ ρ) = slotFold admitted w r₁ x ρ

/-! ## The draw and the batch -/

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The draw of the lane coefficients** `c = (c_A, c_B)`, from the output claims of
`spartan.outer` to the Sum-check claim `SlotSumcheckClaim`. The verifier checks nothing. From
false values, the drawn claim holds with probability at most `1 / |F|`: by the slot-routing
identity its two sides differ by `c_A (az − A) + c_B (bz − B′) + (cz − C″)`, a nonzero affine
function of `c`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:212` -/
def slotsDraw : Stage O (SpartanOuterOutput admitted)
    (WithValue (SpartanOuterOutput admitted) (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun y d => y.values = outerTrueValues (bitsOf d) y.ρ₁ y.r₁)
    (fun z d => SlotSumcheckClaim admitted z.claims z.value (bitsOf d))
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The slot batch**, over the 17 rounds of degree two, with one member on all rounds, from
the Sum-check claim `SlotSumcheckClaim` (field `Pre`). The member's claim is
`c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)`, its polynomial is `slotSummand`, and its term is
`∑_ρ W_ρ(x) · f_ρ`, the verifier computing `W_ρ(x)` itself. The honest prover sends the true
folds at `x`, and the output claims say that the sent folds are those folds.
`crates/binary-jolt-verifier/src/stages/router/slots/mod.rs::RouterSlotsBatchSumchecks`
(lines 13-18); the term is
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::derive_output_term`
(lines 153-168) -/
def slotsBatch : Batch O (WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (RouterSlotsOutput admitted) where
  Member := Unit
  rounds := 17
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  Points := Fin 17 → F128
  SentOut := RouterSlotsFolds
  points _ x := x
  claim z _ := slotClaim z.claims.ρ₁ z.value z.claims.values
  term z x f _ := ∑ ρ, slotWeight admitted z.claims.ρ₁ z.value x ρ * f.get ρ
  makeOutput z x _ f _ := ⟨z.claims.r₁, x, f⟩
  summand z d _ := slotSummand admitted z.claims.ρ₁ z.value (bitsOf d) z.claims.r₁
  honestSent z x d := slotTrueFolds admitted (bitsOf d) z.claims.r₁ x
  Pre z d := SlotSumcheckClaim admitted z.claims z.value (bitsOf d)
  Post y d := y.folds = slotTrueFolds admitted (bitsOf d) y.r₁ y.x

/-! ## The stage and its block -/

/-- **`router.slots`**, from the output claims of `spartan.outer` (`az`, `bz`, `cz` are `A`, `B′`,
`C″` at `(ρ₁, r₁)`) to the claims that the sent folds are `Fold_ρ(x)`:

1. The verifier draws `c = (c_A, c_B) ∈ F²` (`slotsDraw`).
2. It draws the batching coefficient `β`.
3. The 17 rounds of degree two run from `β · (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`. In round `i`
   the prover sends `gᵢ` without its coefficient of `X` (Rust also reads and checks a grinding
   nonce, which this model omits); the verifier recovers it from `gᵢ(0) + gᵢ(1) = targetᵢ` and
   draws `xᵢ`. The challenges are the slot point `x`, the last target the final value `v'`.
4. The prover sends the five folds `f_ρ`.
5. The verifier checks `v' = β ∑_ρ W_ρ(x) · f_ρ`.
6. It outputs `r₁`, `x` and the folds.

`routerSlotsStage_pre` and `routerSlotsStage_post` state the input and output claims; the error
is `routerSlotsStage_errBound`. -/
def routerSlotsStage : Stage O (SpartanOuterOutput admitted) (RouterSlotsOutput admitted) :=
  (slotsDraw admitted bitsOf).seq (slotsBatch admitted bitsOf).stage id

/-- **The input claims of `router.slots`** are the output claims of `spartan.outer`:
`az = A(ρ₁, r₁)`, `bz = B′(ρ₁, r₁)` and `cz = C″(ρ₁, r₁)`. -/
theorem routerSlotsStage_pre (y : SpartanOuterOutput admitted) (d : O.Data) :
    (routerSlotsStage admitted bitsOf).Pre y d ↔
      y.values = outerTrueValues (bitsOf d) y.ρ₁ y.r₁ :=
  Iff.rfl

/-- **The output claims of `router.slots`**: each sent fold is `Fold_ρ(x)`. -/
theorem routerSlotsStage_post (z : RouterSlotsOutput admitted) (d : O.Data) :
    (routerSlotsStage admitted bitsOf).Post z d ↔
      z.folds = slotTrueFolds admitted (bitsOf d) z.r₁ z.x :=
  Iff.rfl

/-- **The seam from `spartan.outer`**: the output claims of `spartan.outer` are the input claims
of `router.slots`, on the same record. Rust passes the outer point `ρ₁ ‖ r₁` and the values
`az`, `bz`, `cz` on unchanged
(`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream_with_routes`,
lines 92-111). -/
theorem routerSlotsStage_pre_iff_outer_post (y : SpartanOuterOutput admitted) (d : O.Data) :
    (routerSlotsStage admitted bitsOf).Pre y d ↔ (spartanOuterStage admitted bitsOf).Post y d :=
  Iff.rfl

/-- **The error of `router.slots`** is `36 / |F|`: `1 / |F|` at `c`, `1 / |F|` at `β` and
`2 / |F|` at each of the 17 rounds of degree two. -/
theorem routerSlotsStage_errBound : (routerSlotsStage admitted bitsOf).errBound =
    (36 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (slotsBatch admitted bitsOf).degree j = 2 := rfl
  have rounds : (slotsBatch admitted bitsOf).rounds = 17 := rfl
  simp only [routerSlotsStage, Stage.seq, slotsDraw, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of `router.slots`**: the draw of `c`, then the batch. -/
def routerSlots : Choreo.OracleScript (SpartanOuterOutput admitted) O (RouterSlotsOutput admitted)
    O (routerSlotsStage admitted bitsOf).spec Unit Unit :=
  protocol
    input y
    run drawn ← fun _ => (slotsDraw admitted bitsOf).script y
    run z, oracles o ← fun _ => (slotsBatch admitted bitsOf).stage.script drawn
    output z, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem routerSlots_eq_script :
    routerSlots admitted bitsOf = (routerSlotsStage admitted bitsOf).script :=
  rfl

/-- **The block is the draw of `c` followed by the batch**, by definition. -/
theorem routerSlots_eq_bind (y : SpartanOuterOutput admitted) :
    routerSlots admitted bitsOf y =
      ((slotsDraw admitted bitsOf).script y).bind fun drawn =>
        ((slotsBatch admitted bitsOf).stage.script drawn).bind fun z => outputLine z :=
  rfl

/-- **The transcript of `router.slots`**, in transcript order: the lane coefficients `c`, the
batching coefficient `β`, the rounds and the sent folds. -/
def routerSlotsTranscript (c : Fin 2 → F128) (β : Unit → F128)
    (rounds : OracleTranscript (slotsBatch admitted bitsOf).roundsSpec) (folds : RouterSlotsFolds) :
    OracleTranscript (routerSlotsStage admitted bitsOf).spec :=
  (slotsDraw admitted bitsOf).seqTranscript (input := id) (slotsBatch admitted bitsOf).stage
    ⟨c, ⟨⟩⟩ ((slotsBatch admitted bitsOf).transcript β rounds folds)

/-- **The verifier's checks**, in transcript order (steps 1-6 of `routerSlotsStage`). On the lane
coefficients `c`, the batching coefficient `β`, the rounds and the sent folds `f_ρ`, the verifier
makes the round checks of the decoded rounds from `β · (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`,
which give the slot point `x` and the final value `v'`, then the terminal check
`v' = β · ∑_ρ W_ρ(x) · f_ρ`, and outputs `r₁`, `x` and the folds. The round
checks pass on every transcript (`roundChecks_decodeRounds`), so the terminal check is the test.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 723-799) -/
theorem eval_routerSlots (y : SpartanOuterOutput admitted) (d : O.Data) (c : Fin 2 → F128)
    (β : Unit → F128) (rounds : OracleTranscript (slotsBatch admitted bitsOf).roundsSpec)
    (folds : RouterSlotsFolds) :
    (routerSlots admitted bitsOf y).eval d
        (routerSlotsTranscript admitted bitsOf c β rounds folds) =
      let B := slotsBatch admitted bitsOf
      let claim := β () * (c 0 * y.values.az + c 1 * y.values.bz + y.values.cz +
        Encoding.theta ^ 4 * eq y.ρ₁ (bits (1 : Fin (2 ^ 6))))
      let tr := B.decode claim rounds
      let x := B.point tr
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (B.finalValue claim tr =
            β () * ∑ ρ, slotWeight admitted y.ρ₁ c x ρ * folds.get ρ)⟩],
        ⟨y.r₁, x, folds⟩, d) := by
  have window (m) : (slotsBatch admitted bitsOf).window m = MemberWindow.full := rfl
  have sum (f : (slotsBatch admitted bitsOf).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  rw [routerSlots_eq_script]
  dsimp -zeta only [routerSlotsStage, slotsDraw, routerSlotsTranscript]
  refine (eval_drawStage_seq (slotsBatch admitted bitsOf) _ y d c β rounds folds).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    window, MemberWindow.idleScale_full, sum, mul_one,
    show (slotsBatch admitted bitsOf).deferred = none from rfl, reduceCtorEq, ite_false, ne_eq,
    not_true_eq_false, false_or, Option.map_none]
  rfl

end BinaryJoltQed.Piop.Stages
