import BinaryJoltQed.Piop.Integer.Bridge.Defs.Gather
import BinaryJoltQed.Piop.Stages.M.Bridge.Register
import BinaryJoltQed.Piop.Stages.PrefixBatch
import BinaryJoltQed.Piop.Stages.Router.SlotsRoute
import BinaryJoltQed.Protocol.Routes.Configured

/-!
# `router.slots` in prefix mode

When the bridge has registered gathers, Rust runs `router.slots` in prefix mode
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::mode`, lines 90-98): the
five native router folds share the six word-bit rounds of the slot point with the gathers, the
prover sends the exit message after the sixth round, and the native member continues alone for
the last eleven rounds. The verifier

1. draws the lane coefficients `c = (c_A, c_B)`
   (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:212`);
2. draws the native coefficient `β` and the gathers' coefficient `α`
   (`crates/binary-jolt-verifier/src/stages/engine.rs:726-731`,
   `crates/binary-jolt-verifier/src/stages/engine/prefix.rs:107-110`);
3. runs six head rounds of degree two from `β (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)) + α v_G`;
4. reads the exit message, whose first field is `c_native`, and derives the residual
   `v_head − c_native`;
5. runs eleven tail rounds of degree two from `c_native`, reads the five folds and checks
   `v' = β ∑_ρ W_ρ(x) f_ρ`.

This file defines the stage once, over

* the native data `SlotsNative`: the route tensor, from which the route weight `W_ρ` is built
  (`routeSlotWeight`), the fold `Fold_ρ` and the true values of the lane factors;
* the gathers `SlotsGathers`: their polynomial `G` in the six word-bit variables, their summed
  claim `v_G`, the exit fields after `c_native` and what the output claims say about them and
  the residual;
* an optional side family of polynomials in all seventeen rounds (`prefixRouterSlotsSideStage`,
  in `SlotsCert.lean`).

`prefixRouterSlotsStage` is the lane draw followed by the prefix batch `PrefixBatch` with six
head and eleven tail rounds. `SlotsCert.lean` certifies it.

The RV64IM instance (`rv64imSlotsNative`, `rv64imSlotsGathers`) uses the lane route tensor of the
RV64IM configuration (`rv64imRouteTensors`), whose Variant router has `ADVICE` at selector 44 and
`SUCCESS` at 45, and the M gathers: one per source of the registration, with `ExitShape
{ memory := false, increments := 0 }`, so the exit is the one field `c_native`
(`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::SlotsShape::exit`, lines 107-114, and
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::ExitShape::width`, lines 20-26).
Its output gives `router.cycles` the pending cycle claim `(r_bit, α, ρ)` (`rv64imPending`).

## Main definitions

* `routeSlotWeight`: the route weight of a route tensor.
* `rv64imConfiguration`, `rv64imRouteTensors`: the RV64IM configuration and its lane routes.
* `SlotsNative`, `SlotsNative.Facts`: the native data and the facts of its route algebra.
* `SlotsGathers`: the gathers and the exit fields after `c_native`.
* `SlotsPrefixInput`, `SlotsPrefixOutput`: the input and output claims.
* `slotsPrefixDraw`, `slotsPrefixBatch`, `prefixRouterSlotsStage`: the lane draw, the prefix batch
  and the stage; `prefixRouterSlotsSideStage` in `SlotsCert.lean` carries a side family.
* `rv64imSlotsNative`, `rv64imSlotsGathers`, `rv64imPending`: the RV64IM instance.

## Main statements

* `routeSlotWeight_laneRoute`: at the RV64I lane routes the route weight is RV64I's `slotWeight`.
* `rv64imConfiguration_advice`, `rv64imConfiguration_success`: `ADVICE` is variant 44 and
  `SUCCESS` variant 45 of RV64IM.
* `configuredRoute_rv64i`: the configured lane routes of RV64I are RV64I's lane routes.
* `prefixRouterSlotsStage_errBound`: the error is `36 / |F|`.

## Implementation notes

* **No reserved M rank.** With an empty M table there is no gather, Rust runs the ordinary batch
  (`Mode::Ordinary`, `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:91-92`), and
  this stage does not run. The prefix stage has one more message (`c_native`) and its `(β, α)`
  draw where the ordinary batch draws `β`, so its transcripts are not those of the RV64I stage
  `routerSlotsStage` even with `G = 0`. What agrees is the native part: at the RV64I routes the
  route weight is RV64I's (`routeSlotWeight_laneRoute`), the error is the same `36 / |F|`, and a
  certified ordinary stage over `SlotsNative` is the RV64I one.
* **The gathers are one summed claim.** Rust adds `α g_j` for every gather with one `α`
  (`crates/binary-jolt-verifier/src/stages/engine/prefix.rs:107-110`), so the stage can only
  check `∑_j g_j = ∑_j ∑_b G_j(b)`, not each gather. The input claims of the stage are therefore
  this sum (`SlotsGathers.claim`), and M registration outputs exactly this summed claim
  (`RegisterView.GatherSumHolds`), which true gathers (`RegisterView.GathersHold`) give but which
  does not give them back.
* **The residual.** For RV64IM the trace share of the residual is the residual itself
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, lines
  127-141, with no memory field and no increment), and the pending claim carries `α` once per
  source (`crates/binary-jolt-verifier/src/verifier/lanes.rs:86-92`).
* Rust also checks that the prefix ends at the native word-bit point
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:235-240`); here the head point is
  the first six coordinates of the slot point by construction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt laneWeight)
open BinaryJoltQed.Protocol.Encoding (theta)
open BinaryJoltQed.Protocol.Tables (LaneRouter RouteTensor)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-! ## The route weight of a route tensor -/

/-- **The route weight** `W_ρ(x)` of router `ρ` for the route tensor `R`, at the row point `ρ₁`,
the lane coefficients `c` and the slot point `x`:
`∑_{col,s,h} Route_ρ[col, s, h] w(col) eq(pad(s, h), x)`, where `w(col)` is the lane weight of
witness column `col` and `pad(s, h)` puts `s` on the source slots, `h` on the selector slots and
zero on the idle slots. By `eq_slotPad` this is
`Idle_ρ(x) ∑_{col,s,h} Route_ρ[col, s, h] w(col) eq(x_src, s) eq(x_sel, h)`, Rust's closed form.
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::route_weight` (lines 81-99) -/
def routeSlotWeight (R : RouteTensor) (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) : F128 :=
  ∑ col, ∑ s, ∑ h, Tables.ofBool (R ρ col s h) * laneWeight ρ₁ (c 0) (c 1) theta col.val *
    eq (slotPad ρ s h) x

/-- **At the RV64I lane routes the route weight is RV64I's** `slotWeight`. -/
theorem routeSlotWeight_laneRoute (admitted : Admitted) :
    routeSlotWeight (Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) =
      slotWeight admitted := by
  funext ρ₁ c x ρ
  exact (slotWeight_eq_sum admitted ρ₁ c x ρ).symm

/-- **The lane route tensor of a configuration** `cfg` at the layout context `ctx`: an entry is
set when it lies in the configured canonical route list.
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-473) -/
def configuredRoute (cfg : Bytecode.Configuration) (ctx : Routes.Context) : RouteTensor :=
  fun r c s h => (Routes.Configured.canonical cfg ctx r).contains ⟨c.val, s.val, h.val⟩

/-- **The configured lane routes of RV64I are RV64I's lane routes.** -/
theorem configuredRoute_rv64i (ctx : Routes.Context) :
    configuredRoute .rv64i ctx = Routes.laneRoute ctx.widths ctx.lowestAddress := by
  funext r c s h
  simp only [configuredRoute, Routes.Configured.canonical_rv64i, Routes.laneRoute]

/-- **The RV64IM configuration**: RV64I with M and no other extension (mask 1). -/
def rv64imConfiguration : Bytecode.Configuration :=
  { Bytecode.Configuration.rv64i with m := true }

/-- **`ADVICE` is variant 44 of RV64IM**, the selector of its Variant router. -/
theorem rv64imConfiguration_advice : rv64imConfiguration.variants[44]? = some .ADVICE := by
  decide

/-- **`SUCCESS` is variant 45 of RV64IM**, one above its place 44 in RV64I. -/
theorem rv64imConfiguration_success : rv64imConfiguration.variants[45]? = some .SUCCESS := by
  decide

/-- **The RV64IM lane route tensor** at the layout context `ctx`.
`crates/binary-jolt-verifier/src/preprocessing.rs::route_tensors` (lines 371-378) -/
abbrev rv64imRouteTensors (ctx : Routes.Context) : RouteTensor :=
  configuredRoute rv64imConfiguration ctx

/-! ## The native data and the gathers -/

/-- **The native data of `router.slots`** over the committed data `O`, with `2 ^ logT` cycles:
the lane route tensor, the fold `Fold_ρ(x)` of each router at the cycle point `r₁`, and the true
values of the lane factors `A`, `B′`, `C″` at `(ρ₁, r₁)`. -/
structure SlotsNative (O : OracleBundle) (logT : ℕ) where
  /-- The lane route tensor. -/
  route : RouteTensor
  /-- The fold `Fold_ρ(x)` of router `ρ` at the slot point `x`, on the committed data. -/
  fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128
  /-- The true values of `A(ρ₁, r₁)`, `B′(ρ₁, r₁)` and `C″(ρ₁, r₁)` on the committed data. -/
  trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues

namespace SlotsNative

variable {O : OracleBundle} {logT : ℕ} (N : SlotsNative O logT)

/-- The route weight `W_ρ(x)` of the native routes. -/
abbrev weight : (Fin 6 → F128) → (Fin 2 → F128) → (Fin 17 → F128) → LaneRouter → F128 :=
  routeSlotWeight N.route

/-- The native polynomial `∑_ρ W̃_ρ · F̃old_ρ` in the 17 slot variables. -/
def summand (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (d : O.Data) (r₁ : Fin logT → F128) :
    MvPolynomial (Fin 17) F128 :=
  ∑ ρ, onePartProd [fun k => N.weight ρ₁ c (bits k) ρ, fun k => N.fold d r₁ (bits k) ρ]

/-- **The Sum-check claim of the native member**: its input claim
`c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1)` is `∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. -/
def SumcheckClaim (ρ₁ : Fin 6 → F128) (r₁ : Fin logT → F128) (v : SpartanOuterValues)
    (c : Fin 2 → F128) (d : O.Data) : Prop :=
  slotClaim ρ₁ c v = ∑ k, ∑ ρ, N.weight ρ₁ c (bits k) ρ * N.fold d r₁ (bits k) ρ

/-- **The facts of the route algebra** that the certificate uses: the slot-routing identity
(the paper's `eq:piop-2a`) at the true values, and the multilinearity of the fold in the slot
point. For RV64I they are `slotRoutingIdentity` and `slotFoldMultilinear`. -/
structure Facts : Prop where
  /-- The slot-routing identity: at the true values the native claim is the cube sum. -/
  routing : ∀ d ρ₁ r₁ c, N.SumcheckClaim ρ₁ r₁ (N.trueValues d ρ₁ r₁) c d
  /-- The fold is multilinear in the slot point. -/
  fold_mle : ∀ d r₁ x ρ, mleAt x (fun k => N.fold d r₁ (bits k) ρ) = N.fold d r₁ x ρ

end SlotsNative

/-- **The gathers of a prefix `router.slots`**, read from input claims of type `Γ`: their
polynomial `G` in the six word-bit variables, of degree at most two in each
(`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES`, line 37), their summed
claim `v_G`, the exit fields after `c_native` and their honest values, and the output claim
`Post g r_h α e ρ` about the exit fields `e` and the residual `ρ` at the head point `r_h`. -/
structure SlotsGathers (O : OracleBundle) (Γ : Type) where
  /-- The gathers' summed claim `v_G = ∑_j g_j`. -/
  claim : Γ → F128
  /-- The gathers' polynomial `G = ∑_j G_j` in the six word-bit variables. -/
  poly : Γ → O.Data → MvPolynomial (Fin 6) F128
  /-- Each gather has degree at most two in each word-bit variable. -/
  degree_le : ∀ g d j, (poly g d).degreeOf j ≤ 2
  /-- The exit fields after `c_native`. -/
  Extra : Type
  /-- The honest exit fields at the head point, from `α`. -/
  honestExtra : Γ → (Fin 6 → F128) → F128 → O.Data → Extra
  /-- The output claim about the exit fields and the residual. -/
  Post : Γ → (Fin 6 → F128) → F128 → Extra → F128 → O.Data → Prop
  /-- From a true summed claim, the honest exit fields and the residual `α G(r_h)` are true. -/
  post_honest : ∀ g d rh α, claim g = Hosted.cubeSum (poly g d) →
    Post g rh α (honestExtra g rh α d) (α * MvPolynomial.eval rh (poly g d)) d
  /-- A true output claim says the residual is `α G(r_h)`. -/
  residual_of_post : ∀ g d rh α e ρ, Post g rh α e ρ d → ρ = α * MvPolynomial.eval rh (poly g d)

/-- **The input claims of a prefix `router.slots`**: the outer point `(ρ₁, r₁)` and values of
`spartan.outer`, and the gathers' input claims. -/
structure SlotsPrefixInput (logT : ℕ) (Γ : Type) where
  /-- The row point `ρ₁` of `spartan.outer`. -/
  ρ₁ : Fin 6 → F128
  /-- The cycle point `r₁` of `spartan.outer`. -/
  r₁ : Fin logT → F128
  /-- The claimed values `az`, `bz`, `cz`. -/
  values : SpartanOuterValues
  /-- The gathers' input claims. -/
  gathers : Γ

/-- **The output claims of a prefix `router.slots`**: the input claims, the slot point `x`, the
sent folds, the gathers' coefficient `α`, the exit fields after `c_native` and the residual
`v_head − c_native`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::output` (lines 248-265) and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::PrefixResult` (lines 28-33) -/
structure SlotsPrefixOutput (logT : ℕ) (Γ Extra : Type) where
  /-- The input claims, passed on. -/
  input : SlotsPrefixInput logT Γ
  /-- The slot point `x`, low first; its first six coordinates are the word-bit point. -/
  x : Fin 17 → F128
  /-- The sent folds. -/
  folds : RouterSlotsFolds
  /-- The gathers' coefficient `α`. -/
  alpha : F128
  /-- The exit fields after `c_native`. -/
  extra : Extra
  /-- The residual `v_head − c_native`. -/
  residual : F128

/-- The word-bit point `r_bit`: the first six coordinates of the slot point. -/
def SlotsPrefixOutput.bitPoint {logT : ℕ} {Γ Extra : Type} (y : SlotsPrefixOutput logT Γ Extra) :
    Fin 6 → F128 :=
  fun i => y.x (Fin.castAdd 11 i)

/-! ## The stage -/

variable {O : OracleBundle} {logT : ℕ} {Γ : Type}

/-- **The lane draw** `c = (c_A, c_B)`, from true outer values and the claims `Rest` (the gathers
and any side claim) to the native Sum-check claim and `Rest`. -/
def slotsPrefixDraw (N : SlotsNative O logT) (Rest : SlotsPrefixInput logT Γ → O.Data → Prop) :
    Stage O (SlotsPrefixInput logT Γ) (WithValue (SlotsPrefixInput logT Γ) (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun y d => y.values = N.trueValues d y.ρ₁ y.r₁ ∧ Rest y d)
    (fun z d => N.SumcheckClaim z.claims.ρ₁ z.claims.r₁ z.claims.values z.value d ∧
      Rest z.claims d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- The gathers' input claim: the summed claim is the cube sum of the gathers' polynomial. -/
def SlotsGathers.Holds (G : SlotsGathers O Γ) (g : Γ) (d : O.Data) : Prop :=
  G.claim g = Hosted.cubeSum (G.poly g d)

/-- **The prefix batch of `router.slots`**: six head rounds and eleven tail rounds, all of degree
two, the gathers of degree two in the head; the exit message is `c_native` and the gathers' exit
fields; the five folds are sent after the tail, and the native term is `∑_ρ W_ρ(x) f_ρ`.
`crates/binary-jolt-verifier/src/stages/hosted/prefix.rs::PrefixExit::new` (lines 25-52) -/
def slotsPrefixBatch (N : SlotsNative O logT) (G : SlotsGathers O Γ) :
    PrefixBatch O (WithValue (SlotsPrefixInput logT Γ) (Fin 2 → F128))
      (SlotsPrefixOutput logT Γ G.Extra) where
  exit := 6
  tail := 11
  degNat _ := 2
  degGath _ := 2
  degNat_pos _ := by omega
  SentExit := F128 × G.Extra
  nativeClaim := Prod.fst
  SentOut := RouterSlotsFolds
  natClaim z := slotClaim z.claims.ρ₁ z.value z.claims.values
  gathClaim z := G.claim z.claims.gathers
  natTerm z x f := ∑ ρ, N.weight z.claims.ρ₁ z.value x ρ * f.get ρ
  makeOutput z x _ α ex f ρ := ⟨z.claims, x, f, α, ex.2, ρ⟩
  natSummand z d := N.summand z.claims.ρ₁ z.value d z.claims.r₁
  gathSummand z d := G.poly z.claims.gathers d
  honestExit z rh β α d :=
    (β * Hosted.cubeSum
        (PrefixBatch.atHead (t := 11) rh (N.summand z.claims.ρ₁ z.value d z.claims.r₁)),
      G.honestExtra z.claims.gathers rh α d)
  honestOut z x d := RouterSlotsFolds.ofFn (N.fold d z.claims.r₁ x)
  Pre z d := N.SumcheckClaim z.claims.ρ₁ z.claims.r₁ z.claims.values z.value d ∧
    G.Holds z.claims.gathers d
  Post y d := y.folds = RouterSlotsFolds.ofFn (N.fold d y.input.r₁ y.x) ∧
    G.Post y.input.gathers y.bitPoint y.alpha y.extra y.residual d

/-- **`router.slots` in prefix mode**, from true outer values and a true summed gather claim to
the claims that the sent folds are `Fold_ρ(x)` and the gathers' output claim at the word-bit
point: the lane draw (`slotsPrefixDraw`), then the prefix batch (`slotsPrefixBatch`).
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (lines 192-223) -/
def prefixRouterSlotsStage (N : SlotsNative O logT) (G : SlotsGathers O Γ) :
    Stage O (SlotsPrefixInput logT Γ) (SlotsPrefixOutput logT Γ G.Extra) :=
  (slotsPrefixDraw N fun y d => G.Holds y.gathers d).seq (slotsPrefixBatch N G).stage id

/-- **The error of a prefix `router.slots`** is `36 / |F|`: `1 / |F|` at `c`, `1 / |F|` at
`(β, α)`, and `2 / |F|` at each of the six head and eleven tail rounds of degree two. -/
theorem prefixRouterSlotsStage_errBound (N : SlotsNative O logT) (G : SlotsGathers O Γ) :
    (prefixRouterSlotsStage N G).errBound = (36 : ℝ≥0∞) / Fintype.card F128 := by
  change (Fintype.card F128 : ℝ≥0∞)⁻¹ + (slotsPrefixBatch N G).stage.errBound = _
  rw [PrefixBatch.stage_errBound]
  change (Fintype.card F128 : ℝ≥0∞)⁻¹ +
    (1 + ∑ _j : Fin 6, max ((2 : ℕ) : ℝ≥0∞) ((2 : ℕ) : ℝ≥0∞) + ∑ _k : Fin 11, ((2 : ℕ) : ℝ≥0∞)) /
      Fintype.card F128 = _
  simp only [max_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← one_div, ENNReal.div_add_div_same]
  norm_num

/-! ## The RV64IM instance -/

namespace M

open Integer.Bridge (CoverageOutput PendingCycleClaim)

/-- **The native data of RV64IM** at the layout context `ctx`: the RV64IM lane routes, with the
fold and the true lane values of the committed RV64IM table. -/
def rv64imSlotsNative (ctx : Routes.Context)
    (fold : O.Data → (Fin logT → F128) → (Fin 17 → F128) → LaneRouter → F128)
    (trueValues : O.Data → (Fin 6 → F128) → (Fin logT → F128) → SpartanOuterValues) :
    SlotsNative O logT :=
  ⟨rv64imRouteTensors ctx, fold, trueValues⟩

variable {logRecords sourceCount endpointCount : ℕ}

/-- **The M gathers**: one per registered source, with the gather values of the registration
(`RegisterOutput.coverage`), the prefix gather polynomials `G_j` (for the bridge,
`Integer.Bridge.prefixGatherSummand` at the gather weights of the registration), and no exit
field after `c_native`. The output claim is the pending cycle claim: the residual is
`∑_j α G_j(r_bit)`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:206-208` (the gathers of the
registration), `crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::SlotsShape::exit`
(lines 107-114) -/
def rv64imSlotsGathers
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2) :
    SlotsGathers O (CoverageOutput logRecords sourceCount endpointCount) where
  claim g := ∑ j, g.gatherValues j
  poly g d := ∑ j, gather g j d
  degree_le g d i := (MvPolynomial.degreeOf_sum_le i _ _).trans
    (Finset.sup_le fun j _ => gather_le g j d i)
  Extra := Unit
  honestExtra _ _ _ _ := ()
  Post g rh α _ ρ d := ρ = α * MvPolynomial.eval rh (∑ j, gather g j d)
  post_honest _ _ _ _ _ := rfl
  residual_of_post _ _ _ _ _ _ h := h

/-- **The pending cycle claim** that the prefix leaves for `router.cycles`: the word-bit point,
the coefficient `α` for every source and the residual.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::new` (lines 80-106) -/
def rv64imPending {Γ : Type} (y : SlotsPrefixOutput logT Γ Unit) : PendingCycleClaim sourceCount :=
  ⟨y.bitPoint, fun _ => y.alpha, y.residual⟩

/-- **The RV64IM output claim on the residual is the pending cycle claim**: the residual is
`∑_j α_j G_j(r_bit)` at the pending claim's point and coefficients. -/
theorem rv64imSlotsGathers_post_iff
    (gather : CoverageOutput logRecords sourceCount endpointCount → Fin sourceCount → O.Data →
      MvPolynomial (Fin 6) F128)
    (gather_le : ∀ g j d i, (gather g j d).degreeOf i ≤ 2)
    (y : SlotsPrefixOutput logT (CoverageOutput logRecords sourceCount endpointCount) Unit)
    (d : O.Data) :
    (rv64imSlotsGathers gather gather_le).Post y.input.gathers y.bitPoint y.alpha y.extra
        y.residual d ↔
      let p := rv64imPending (sourceCount := sourceCount) y
      p.residual = ∑ j, p.alphas j * MvPolynomial.eval p.bitPoint (gather y.input.gathers j d) := by
  simp only [rv64imSlotsGathers, rv64imPending, map_sum, Finset.mul_sum]

end M

end BinaryJoltQed.Piop.Stages
