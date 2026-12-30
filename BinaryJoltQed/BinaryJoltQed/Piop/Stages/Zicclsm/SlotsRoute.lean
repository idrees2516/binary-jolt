import BinaryJoltQed.Piop.Stages.Zicclsm.Outer
import BinaryJoltQed.Piop.Stages.Zicclsm.RouteAlgebra


/-!
# The route algebra of `router.slots` for `RV64I_Zicclsm`

The mask-2 stage `router.slots` runs the RV64I slot-routing sum-check of `Router/Slots.lean` over
the mask-2 routes. This file proves its three facts of the route algebra: the route weight `W_ρ`
and the fold `Fold_ρ` are multilinear in the slot point, and the slot-routing identity
(`eq:piop-2a`) holds at the true values of the lane factors of the mask-2 routed witness
`zicclsmLaneWitness`, the witness whose lane residual `spartan.outer` reduces
(`Zicclsm/Outer.lean`).

Mask 2 changes the route algebra in three places, and nothing else.

* **Slots.** The Memory router reads three source words, `RamReadValue`, `RdPreValue` and `Inc`,
  so its word field has two slots, 9 and 10, instead of one, and its idle slots are 15 and 16.
  Rust takes the word count from the configuration's Zicclsm flag
  (`crates/binary-jolt-verifier/src/public/routes.rs:136-146`, `word_bits`;
  `crates/binary-jolt-verifier/src/public/routes/source_list.rs:119-147`, `source_words_for`) and
  keeps the slot layout for every occupancy
  (`crates/binary-jolt-verifier/src/public/routes.rs:115-121`, `SLOTS`). The other four routers
  keep their RV64I slots: their source lists do not depend on the flag, and every selector
  factor has the same width in every configuration (six `Variant` bits and four `AccessKind`
  bits for the 14 access kinds of mask 2).
* **Route tensor.** The tensor is `zicclsmRoutes`: the configured lane tensor with the 14 access
  kinds, the toggles of control bit 3 (`CrossingControl::BIT`) on the Variant router at the
  record count sources `VARIANT_COUNT_SOURCES = [64 · 13, 64 · 14]` and at the crossing digits,
  and, without the load family, no Memory forms for crossing loads (`skipsLoad`)
  (`crates/binary-jolt-verifier/src/public/routes.rs:523-529`, the idle factor of `weight`;
  `Protocol.Routes.Configured`).
* **Sources.** The sources are `zicclsmSource`: the record counts in the Variant router, the
  record increments in the RAM history, and `Inc` as Memory word 2 with the load family.

The proofs are those of `Router/SlotsRoute.lean`, which `Zicclsm/RouteAlgebra.lean` states once
for any slot geometry (`slotWeightOf`, `slotFoldOf`) and any routed witness
(`slotRouting_of_routes`); the mask-2 statements here are instances.

## The draws of the mask-2 stage

The stage that uses these facts makes these verifier draws and reads, in transcript order; `k` is
the number of declared straddle families. Paths are under `crates/binary-jolt-verifier/src/`.
The lane pair and the two slot multipliers `c_0` and `α` are the draws that the value bind
(`Zicclsm/ValueBind.lean`) leaves to this stage.

| Step | Values | Rust | When |
|------|--------|------|------|
| draw lane pair `(c_A, c_B)` | 2 | `bitz/bridge/slots/stream.rs:212` | always |
| draw member coefficient `c_0` | 1 | `stages/engine.rs:724-728` | always |
| draw gather coefficient `α` | 1 | `stages/engine/prefix.rs:107-110` | `k ≥ 1` |
| 17 rounds of degree 2 | 17 | `stages/engine.rs:733-735` | `k = 0` |
| 6 head rounds of degree 2 | 6 | `sumcheck/stream.rs:91-96` | `k ≥ 1` |
| read, absorb `c_native`, `c_mem` | 2 | `sumcheck/stream.rs:98-121` | `k ≥ 1` |
| 11 tail rounds of degree 2 | 11 | `sumcheck/stream.rs:122-123` | `k ≥ 1` |
| read the five folds | 5 | `stages/engine.rs:740-743` | always |

The lane pair comes from the batch's `RouterShortChallenges`
(`claims/router_short_lane.rs:24-34`). Without a straddle family the stage is the ordinary
batch of `Router/Slots.lean`, from `c_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, with `c_0` in the
role of its `β`. With a family the exit shape is `ExitShape { memory: true, increments: 0 }`
(`bitz/bridge/slots.rs:105-114`), so the prefix-mode exit is the pair
`SentExit = F128 × F128` of `c_native` and `c_mem`: the claim adds `α` times each of the `2k`
gathers, the residual is the claim after the head plus `c_native`, and the tail starts from
`c_native` (`sumcheck/stream.rs:106-122`). The head and tail split is
`PrefixExit::new` (`stages/hosted/prefix.rs:22-57`). The grinding schedule prices the lane pair
with the last gather's three coefficients and then `c_0` and `α` as a second linear group of two
(`grinding/phase.rs:136-148`, `grinding/vector.rs:249-256`).

## Main definitions

* `zicclsmSourceSlot`, `zicclsmSlotMap`, `zicclsmIdleSlots`: the mask-2 slots.
* `zicclsmSlotWeight`, `zicclsmSlotFold`, with their cube tables: `W_ρ` and `Fold_ρ` under mask 2.
* `ZicclsmSlotRoutingIdentity`, `ZicclsmSlotWeightMultilinear`, `ZicclsmSlotFoldMultilinear`.

## Main statements

* `zicclsmSlots_check`: the mask-2 slot masks and the widths they hold.
* `slotIdleOf_zicclsm`: the idle factor is Rust's product over the idle slots.
* `slotClaim_zicclsmLaneWitness`, `mleAt_zicclsmSlotWeightTable`, `mleAt_zicclsmSlotFoldTable`.
* `zicclsmRouterFold_of_any_eq_false`, `zicclsmSlotRouting_of_any_eq_false`: with no straddle
  family the folds and the identity are those of the configured witness with no records and the
  routes of an absent load family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The mask-2 slots -/

/-- **The source slots of each router under mask 2**, Rust `source_slots_for(ρ, mask 2)`: the
RV64I slots, except that the Memory router reads its three source words at slots 9 and 10
(`crates/binary-jolt-verifier/src/public/routes.rs:209-250`, `RouterSlots::new`). -/
def zicclsmSourceSlot :
    (ρ : LaneRouter) → Fin (Constraints.Run.sourceBits zicclsmConfiguration.zicclsm ρ) → Fin 17
  | .variant => LaneRouter.sourceSlot .variant
  | .shift => LaneRouter.sourceSlot .shift
  | .memory => ![0, 1, 2, 3, 4, 5, 9, 10]
  | .compare => LaneRouter.sourceSlot .compare
  | .branch => LaneRouter.sourceSlot .branch

/-- **The slots of router `ρ` under mask 2**: its source slots, then its selector slots, Rust's
`restriction_for(ρ, x, mask 2)`
(`crates/binary-jolt-verifier/src/public/routes.rs:347-368`). -/
def zicclsmSlotMap (ρ : LaneRouter) :
    Fin (Constraints.Run.sourceBits zicclsmConfiguration.zicclsm ρ + ρ.selectBits) → Fin 17 :=
  Fin.append (zicclsmSourceSlot ρ) ρ.selectSlot

/-- The source and selector slots of a router are distinct under mask 2. -/
theorem zicclsmSlotMap_injective (ρ : LaneRouter) : Function.Injective (zicclsmSlotMap ρ) := by
  change ∀ i j, zicclsmSlotMap ρ i = zicclsmSlotMap ρ j → i = j
  cases ρ <;> decide

/-- **The idle slots of each router under mask 2**, ascending, Rust `idle_slots_for(ρ, mask 2)`
(`crates/binary-jolt-verifier/src/public/routes.rs:315-319`): Variant 16, Shift 15 and 16,
Memory 15 and 16 (RV64I adds 10), Compare none, Branch 7 to 16. -/
def zicclsmIdleSlots : LaneRouter → List (Fin 17)
  | .variant => [16]
  | .shift => [15, 16]
  | .memory => [15, 16]
  | .compare => []
  | .branch => [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- **The mask-2 slot masks and the widths they hold**:

* every slot is either active, read by the source or the selector map, or idle, and the idle
  slots are `zicclsmIdleSlots`;
* the Memory source list of mask 2 reads three words (`Inc`, `RamReadValue`, `RdPreValue` in
  `Source.all` order), which need the two word slots 9 and 10
  (`crates/binary-jolt-verifier/src/public/routes.rs:136-146`);
* the record count sources `VARIANT_COUNT_SOURCES` lie inside the Variant source range
  (`crates/binary-jolt-verifier/src/public/routes/source_list.rs:68`);
* the 14 access kinds of mask 2 fit the four `AccessKind` slots 11 to 14
  (`crates/binary-jolt-arith/src/configuration.rs:163-165`). -/
theorem zicclsmSlots_check :
    (∀ ρ j, j ∈ zicclsmIdleSlots ρ ↔ ¬ ∃ i, zicclsmSlotMap ρ i = j) ∧
      (Bytecode.Source.all).filterMap
          (Routes.Configured.routerWord zicclsmConfiguration .memory) = [2, 0, 1] ∧
      2 ^ (Constraints.Run.sourceBits zicclsmConfiguration.zicclsm .memory - 6) = 4 ∧
      Routes.Configured.countSources.all (· < 2 ^ LaneRouter.sourceBits .variant) ∧
      zicclsmConfiguration.accessKinds.length = 14 ∧ 14 ≤ 2 ^ 4 := by
  refine ⟨fun ρ => ?_, by decide, rfl, by decide, ?_, by decide⟩
  · cases ρ <;> decide
  · rw [Bytecode.Configuration.accessKinds_length]
    rfl

/-- **The idle factor under mask 2** is Rust's product of `1 + x_j` over the idle slots
(`crates/binary-jolt-verifier/src/public/routes.rs:523-529`). -/
theorem slotIdleOf_zicclsm (ρ : LaneRouter) (x : Fin 17 → F128) :
    slotIdleOf (zicclsmSourceSlot ρ) ρ.selectSlot x =
      ((zicclsmIdleSlots ρ).map fun j => 1 + x j).prod := by
  classical
  have hl : (zicclsmIdleSlots ρ).Nodup := by cases ρ <;> decide
  have hf : Finset.univ.filter (fun j => ¬ ∃ i, zicclsmSlotMap ρ i = j) =
      (zicclsmIdleSlots ρ).toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (zicclsmSlots_check.1 ρ j).symm
  rw [slotIdleOf, Finset.prod_ite, Finset.prod_const_one, one_mul]
  change ∏ j ∈ Finset.univ.filter (fun j => ¬ ∃ i, zicclsmSlotMap ρ i = j), (1 + x j) = _
  rw [hf, List.prod_toFinset _ hl]

/-! ## The mask-2 route weight, fold and identity -/

variable (adm : ZicclsmAdmitted)

/-- **The mask-2 route weight** `W_ρ(x)`: the idle factor of the mask-2 slots times
`∑_{c,s,h} Route_ρ[c, s, h] w(c) eq(x_src, s) eq(x_sel, h)` over the mask-2 tensor
`zicclsmRoutes`, Rust's `RouteTensors::weight`
(`crates/binary-jolt-verifier/src/public/routes.rs:502-530`). -/
def zicclsmSlotWeight (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) : F128 :=
  slotWeightOf (zicclsmSourceSlot ρ) ρ.selectSlot
    (routeCoeffOf (zicclsmRoutes adm).route ρ₁ c ρ) x

/-- **The mask-2 fold table** of router `ρ`:
`Fold_ρ[s, h] = ∑_j eq(r₁, j) Source_ρ[s, j] Select_ρ[h, j]` with the mask-2 sources
`zicclsmSource`. -/
def zicclsmRouterFold (w : adm.layout.BitTable) (R : StraddleReading adm.layout)
    (r₁ : Fin adm.layout.logT → F128) (ρ : LaneRouter) :
    Fin (2 ^ Constraints.Run.sourceBits zicclsmConfiguration.zicclsm ρ) →
      Fin (2 ^ ρ.selectBits) → F128 :=
  routerFoldOf (zicclsmSource adm w R)
    (fun ρ => Tables.select adm.widths (bitsField w) adm.pub ρ) r₁ ρ

/-- **The mask-2 fold** `Fold_ρ(x)`: the fold table read at the mask-2 slots of `x`, Rust's
opening point `restriction_for(ρ, x, mask 2)`. -/
def zicclsmSlotFold (w : adm.layout.BitTable) (R : StraddleReading adm.layout)
    (r₁ : Fin adm.layout.logT → F128) (x : Fin 17 → F128) (ρ : LaneRouter) : F128 :=
  slotFoldOf (zicclsmSourceSlot ρ) ρ.selectSlot (zicclsmRouterFold adm w R r₁ ρ) x

/-- The mask-2 route weight on the cube. -/
def zicclsmSlotWeightTable (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (ρ : LaneRouter) :
    Fin (2 ^ 17) → F128 :=
  fun k => zicclsmSlotWeight adm ρ₁ c (bits k) ρ

/-- The mask-2 fold on the cube. -/
def zicclsmSlotFoldTable (w : adm.layout.BitTable) (R : StraddleReading adm.layout)
    (r₁ : Fin adm.layout.logT → F128) (ρ : LaneRouter) : Fin (2 ^ 17) → F128 :=
  fun k => zicclsmSlotFold adm w R r₁ (bits k) ρ

/-- **The mask-2 slot-routing identity**: at the true values of the lane factors of the mask-2
routed witness `zicclsmLaneWitness`, for every bit table, straddle reading, point and pair of lane
coefficients, `c_A A + c_B B′ + C″ + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)` with the mask-2
route weights and folds. It makes the honest prover's claim of the mask-2 slot sum-check true.
`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::RouterShortLane` (lines 18-29) -/
def ZicclsmSlotRoutingIdentity : Prop :=
  ∀ (w : adm.layout.BitTable) (R : StraddleReading adm.layout) (ρ₁ : Fin 6 → F128)
    (r₁ : Fin adm.layout.logT → F128) (c : Fin 2 → F128),
    slotClaim ρ₁ c (laneTrueValues (zicclsmLaneWitness adm w R) ρ₁ r₁) =
      ∑ k, ∑ ρ, zicclsmSlotWeightTable adm ρ₁ c ρ k * zicclsmSlotFoldTable adm w R r₁ ρ k

/-- **The mask-2 route weight is multilinear in the slot point**: `W̃_ρ(x) = W_ρ(x)`. -/
def ZicclsmSlotWeightMultilinear : Prop :=
  ∀ (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128) (ρ : LaneRouter),
    mleAt x (zicclsmSlotWeightTable adm ρ₁ c ρ) = zicclsmSlotWeight adm ρ₁ c x ρ

/-- **The mask-2 fold is multilinear in the slot point**: `F̃old_ρ(x) = Fold_ρ(x)`. -/
def ZicclsmSlotFoldMultilinear : Prop :=
  ∀ (w : adm.layout.BitTable) (R : StraddleReading adm.layout) (r₁ : Fin adm.layout.logT → F128)
    (x : Fin 17 → F128) (ρ : LaneRouter),
    mleAt x (zicclsmSlotFoldTable adm w R r₁ ρ) = zicclsmSlotFold adm w R r₁ x ρ

/-- **The mask-2 route weight is multilinear in the slot point**: its multilinear extension
from the cube is itself, because the mask-2 slot map is injective (`mleAt_slotWeightOf`). -/
theorem mleAt_zicclsmSlotWeightTable : ZicclsmSlotWeightMultilinear adm :=
  fun _ _ x ρ => mleAt_slotWeightOf (zicclsmSlotMap_injective ρ) _ x

/-- **The mask-2 fold is multilinear in the slot point**: its multilinear extension from the
cube is itself, because the mask-2 slot map is injective (`mleAt_slotFoldOf`). -/
theorem mleAt_zicclsmSlotFoldTable : ZicclsmSlotFoldMultilinear adm :=
  fun _ _ _ x ρ => mleAt_slotFoldOf (zicclsmSlotMap_injective ρ) _ x

/-- The mask-2 routed witness is the routed witness of the mask-2 routes, sources and
selectors. -/
theorem zicclsmLaneWitness_eq_routedWitnessOf (w : adm.layout.BitTable)
    (R : StraddleReading adm.layout) :
    zicclsmLaneWitness adm w R = routedWitnessOf (zicclsmRoutes adm).route
      (zicclsmSource adm w R) (fun ρ => Tables.select adm.widths (bitsField w) adm.pub ρ) :=
  rfl

/-- **The mask-2 slot-routing identity holds**: at the true lane factors of the mask-2 routed
witness, `c_A A + c_B B′ + C″ + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. The mask-2 witness is
a routed witness (`zicclsmLaneWitness_eq_routedWitnessOf`), and the identity holds for every
routed witness whose slot map is injective (`slotRouting_of_routes`). -/
theorem slotClaim_zicclsmLaneWitness : ZicclsmSlotRoutingIdentity adm := by
  intro w R ρ₁ r₁ c
  rw [zicclsmLaneWitness_eq_routedWitnessOf]
  exact slotRouting_of_routes zicclsmSourceSlot _ _ _ zicclsmSlotMap_injective ρ₁ r₁ c

/-! ## With no straddle family -/

/-- **With no straddle family the mask-2 folds are the configured folds** with no records: the
sources of `Constraints.Run` at the empty record list and an absent load family, so Memory
word 2 reads zero. -/
theorem zicclsmRouterFold_of_any_eq_false (h : adm.occupancy.any = false)
    (w : adm.layout.BitTable) (rows : StraddleRows) (r₁ : Fin adm.layout.logT → F128)
    (ρ : LaneRouter) :
    zicclsmRouterFold adm w (adm.readingOf rows) r₁ ρ =
      routerFoldOf (Constraints.Run.source adm.widths (bitsField w) [] adm.pub true false)
        (fun ρ => Tables.select adm.widths (bitsField w) adm.pub ρ) r₁ ρ := by
  have hl : adm.occupancy.hasLoad = false := by
    simp only [ZicclsmOccupancy.hasLoad, (adm.records_eq_none_of_any_eq_false h).1,
      Option.isSome_none]
  funext s k
  simp only [zicclsmRouterFold, routerFoldOf, adm.readingOf_of_any_eq_false h, zicclsmSource_zero,
    hl]

/-- **With no straddle family the mask-2 identity is that of the configured witness**: the lane
factors of the configured witness with no records, under the routes of an absent load family,
satisfy the slot-routing identity with those routes and the configured folds. Rust selects the
tensor by the presence bit of the load family
(`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane`, lines 461-474). -/
theorem zicclsmSlotRouting_of_any_eq_false (h : adm.occupancy.any = false)
    (w : adm.layout.BitTable) (rows : StraddleRows) (ρ₁ : Fin 6 → F128)
    (r₁ : Fin adm.layout.logT → F128) (c : Fin 2 → F128) :
    let routes := Constraints.Run.laneRoute zicclsmConfiguration adm.widths
      adm.lowestAddress.toBitVec false
    zicclsmLaneWitness adm w (adm.readingOf rows) =
        Constraints.Run.routedWitness adm.widths (bitsField w) [] adm.pub routes ∧
      slotClaim ρ₁ c (laneTrueValues
          (Constraints.Run.routedWitness adm.widths (bitsField w) [] adm.pub routes) ρ₁ r₁) =
        ∑ k, ∑ ρ, slotWeightTableOf (zicclsmSourceSlot ρ) ρ.selectSlot
            (routeCoeffOf routes.route ρ₁ c ρ) k *
          slotFoldTableOf (zicclsmSourceSlot ρ) ρ.selectSlot
            (routerFoldOf (Constraints.Run.source adm.widths (bitsField w) [] adm.pub true false)
              (fun ρ => Tables.select adm.widths (bitsField w) adm.pub ρ) r₁ ρ) k := by
  intro routes
  refine ⟨?_, slotRouting_of_routes zicclsmSourceSlot routes.route _ _
    zicclsmSlotMap_injective ρ₁ r₁ c⟩
  rw [adm.readingOf_of_any_eq_false h, zicclsmLaneWitness_zero, zicclsmRoutes_of_any_eq_false adm h]

end BinaryJoltQed.Piop.Stages
