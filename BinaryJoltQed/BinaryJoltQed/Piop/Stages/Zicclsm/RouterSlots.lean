import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.Configured.SlotsCert
import BinaryJoltQed.Piop.Stages.Ports.Memory
import BinaryJoltQed.Piop.Stages.Router.Slots.DeferredDefs
import BinaryJoltQed.Piop.Stages.Zicclsm.SlotsRoute

/-!
# `router.slots` for `RV64I_Zicclsm`

Stage 2 of the mask-2 verifier runs the slot-routing Sum-check over the mask-2 routes
(`Zicclsm/SlotsRoute.lean`). Its form depends on whether a straddle family is declared
(`ZicclsmOccupancy.any`). The verifier

1. draws the lane pair `c = (c_A, c_B)`;
2. draws the member coefficient `c_0`, and with a family the gathers' coefficient `α` right
   after it;
3. *with no family* runs the 17 rounds of degree two of the ordinary batch from
   `c_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`;
   *with a family* adds `α g_j` for every gather, runs six head rounds of degree two, reads and
   absorbs the exit fields `c_native` and `c_mem`, sets the residual to the head claim plus
   `c_native` and runs the eleven tail rounds from `c_native`;
4. reads the five folds and checks `v' = c_0 ∑_ρ W_ρ(x) f_ρ`.

With a straddle family the exit is `(c_native, c_mem)`. `router.cycles` reads the trace share
`residual + c_mem` of the straddle trace gathers, and `memory.read` reads `c_mem` as its virtual
read target.

Both forms run over the native data `SlotsNative` of `Configured/Slots.lean`, at the mask-2
route weight `zicclsmSlotWeight`, which reads two Memory word slots (slots 9 and 10). With a
straddle family the stage is the generic prefix stage `prefixRouterSlotsSideStage` at the straddle
gathers (`ZicclsmSlotGathers.toSlotsGathers`), whose one exit field after `c_native` is `c_mem`;
with none it is the ordinary batch. The output type depends on the form (`ZicclsmSlotsOutput`).

A side family of polynomials in the 17 slot variables passes through both forms: the input claims
say that each is zero, the output claims that each vanishes at `x`. The family that later
stages read at the bit point `x_{0:6}` is a table on the 64 word bits (`bitSlotSide`): the
combined protection residual (`protectionSlotTable`). No family carries the overlap of the port
reads with the native protected stores: Rust checks it in no stage before `memory.read`, and
`memory.read` tests its weighted sum as the coefficient of `γ_p γ_mem` in its RAM read equation.

## Main definitions

* `ZicclsmSlotGathers`, `ZicclsmSlotGathers.toSlotsGathers`: the trace and RAM gathers of the
  straddle families, as gathers of the prefix stage.
* `ZicclsmPending`, `SlotsPrefixOutput.zicclsmPending`: the pending claims, for `router.cycles`
  and `memory.read`.
* `SlotsOrdinaryOutput`, `ZicclsmSlotsOutput`: the output claims of the two forms.
* `zicclsmSlotsBatch`, `routerSlotsOrdinaryStage`: the ordinary batch and the stage without a
  family; `zicclsmSlotsForm`: the stage in either form.
* `zicclsmSlotsNative`, `routerSlotsZicclsmStage`: the mask-2 stage.
* `bitSlotSide`, `protectionSlotTable`: a side family on the word bits.

## Main statements

* `ZicclsmSlotGathers.degreeOf_poly_le`: each gather polynomial has degree at most two in each
  word-bit variable.

The certificate is in `Zicclsm/RouterSlotsCert.lean` (`routerSlotsZicclsmStage_cert`), and the
verifier's checks in `Zicclsm/SlotsChecks.lean` (`eval_routerSlotsZicclsm`).

## References

Paths under `crates/binary-jolt-verifier/src/`:

* the lane pair: `bitz/bridge/slots/stream.rs:212`; the member coefficient:
  `stages/engine.rs:726-728`; `α` and the gathers `α g_j`: `stages/engine/prefix.rs:107-110`;
* the ordinary rounds: `stages/engine.rs:732-737`; the head rounds:
  `sumcheck/stream.rs:91-96`; the exit fields: `sumcheck/stream.rs:106` and
  `sumcheck/stream.rs:114`, absorbed by `ProofStream::private_scalar`
  (`proof/stream.rs:414-418`); the residual: `sumcheck/stream.rs:107`; the tail rounds:
  `sumcheck/stream.rs:122-123`; the folds: `stages/engine.rs:740-743`; the terminal check:
  `stages/engine.rs:785-796`;
* the exit shape `ExitShape { memory: true, increments: 0 }`:
  `bitz/bridge/slots.rs::SlotsShape::exit` (lines 107-114); the trace share:
  `verifier/lanes.rs::PrefixContinuation::traced` (lines 124-141) with `PortExit::trace`
  (`bitz/bridge/ports/prefix.rs:77-82`); the virtual read target:
  `bitz/bridge/slots/stream.rs::output` (lines 248-265);
* no overlap check before `memory.read`:
  `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (lines 192-223).

## Implementation notes

Rust draws `c_0` and `α` one after the other with no message between them; the prefix batch draws
them as one pair (`PrefixBatch`), the same distribution. The ordinary form draws `c` with the
lane draw of the prefix stage (`slotsPrefixDraw`). The output keeps the input claims, so
`router.cycles` reads the cycle point `r₁` from them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-! ## The straddle gathers and the output claims -/

/-- **The straddle gathers of `router.slots`**, read from input claims of type `Γ`: the summed claim
`v_G` that the value bind leaves (`Zicclsm.ClaimsWithGatherSum.claimed`), and the trace gathers'
polynomial `G_T` and the RAM gathers' polynomial `G_R` in the six word-bit variables, each of degree
at most two in each (`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES`, line
37). The value bind adds `λ_P v₀` to the trace gather and `lo_P v₁ + hi_P v₂` to the RAM gather of
family `P` (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:222-241`). -/
structure ZicclsmSlotGathers (O : OracleBundle) (Γ : Type) where
  /-- The summed claim `v_G` of all gathers. -/
  claim : Γ → F128
  /-- The trace gathers' polynomial `G_T`. -/
  trace : Γ → O.Data → MvPolynomial (Fin 6) F128
  /-- The RAM gathers' polynomial `G_R`. -/
  ram : Γ → O.Data → MvPolynomial (Fin 6) F128
  /-- `G_T` has degree at most two in each word-bit variable. -/
  trace_le : ∀ g d j, (trace g d).degreeOf j ≤ 2
  /-- `G_R` has degree at most two in each word-bit variable. -/
  ram_le : ∀ g d j, (ram g d).degreeOf j ≤ 2

/-- **The claims that the straddle prefix leaves**: the word-bit point `r_bit`, the gathers'
coefficient `α`, and two claimed values.

* `trace`, the trace share `residual + c_mem`: it claims `α G_T(r_bit)`. `router.cycles` takes it
  as the residual of the straddle scalar's pending cycle claim, with `α` for each trace gather
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, lines
  124-141).
* `memory`, the exit field `c_mem`: it claims `α G_R(r_bit)`, the virtual reads of the RAM
  gathers, which `memory.read` takes as its read target
  (`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamMemoryRead`, lines 266-273). -/
structure ZicclsmPending where
  /-- The word-bit point `r_bit`, the first six coordinates of the slot point. -/
  bitPoint : Fin 6 → F128
  /-- The gathers' coefficient `α`. -/
  alpha : F128
  /-- The trace share `residual + c_mem`. -/
  trace : F128
  /-- The exit field `c_mem`. -/
  memory : F128

/-- **The pending claims of a straddle prefix output**: its word-bit point and `α`, the trace
share `residual + c_mem` and the exit field `c_mem`. -/
def SlotsPrefixOutput.zicclsmPending {logT : ℕ} {Γ : Type} (y : SlotsPrefixOutput logT Γ F128) :
    ZicclsmPending :=
  ⟨y.bitPoint, y.alpha, y.residual + y.extra, y.extra⟩

namespace ZicclsmSlotGathers

variable {O : OracleBundle} {Γ : Type} (G : ZicclsmSlotGathers O Γ)

/-- The gathers' polynomial `G = G_T + G_R`. -/
def poly (g : Γ) (d : O.Data) : MvPolynomial (Fin 6) F128 :=
  G.trace g d + G.ram g d

/-- **The gathers' input claim**: the summed claim is the cube sum of `G`. -/
def Holds (g : Γ) (d : O.Data) : Prop :=
  G.claim g = Hosted.cubeSum (G.poly g d)

/-- The pending claims are true: `trace = α G_T(r_bit)` and `memory = α G_R(r_bit)`. -/
def PendingHolds (g : Γ) (p : ZicclsmPending) (d : O.Data) : Prop :=
  p.trace = p.alpha * MvPolynomial.eval p.bitPoint (G.trace g d) ∧
    p.memory = p.alpha * MvPolynomial.eval p.bitPoint (G.ram g d)

/-- The gathers' polynomial has degree at most two in each word-bit variable. -/
theorem degreeOf_poly_le (g : Γ) (d : O.Data) (j : Fin 6) : (G.poly g d).degreeOf j ≤ 2 :=
  (MvPolynomial.degreeOf_add_le j _ _).trans (max_le (G.trace_le g d j) (G.ram_le g d j))

/-- **The straddle gathers as gathers of the prefix `router.slots`**, with the exit field `c_mem`
after `c_native` (`ExitShape { memory: true, increments: 0 }`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::SlotsShape::exit`, lines 107-114). The
honest `c_mem` is `α G_R(r_h)`, and the output claim is that the pending claims hold, with the
trace share `ρ + c_mem`. The field has characteristic two, so the residual `ρ = α G(r_h)` and
`c_mem = α G_R(r_h)` give the trace share `α G_T(r_h)`, and back. -/
def toSlotsGathers : SlotsGathers O Γ where
  claim := G.claim
  poly := G.poly
  degree_le := G.degreeOf_poly_le
  Extra := F128
  honestExtra g rh α d := α * MvPolynomial.eval rh (G.ram g d)
  Post g rh α e ρ d := G.PendingHolds g ⟨rh, α, ρ + e, e⟩ d
  post_honest g d rh α _ := ⟨by
    rw [poly, map_add, mul_add, add_assoc, CharTwo.add_self_eq_zero, add_zero], rfl⟩
  residual_of_post g d rh α e ρ h := by
    rw [poly, map_add, mul_add, ← h.1, ← h.2, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end ZicclsmSlotGathers

/-- **The output claims of `router.slots` with no straddle family**: the input claims (with the
cycle point `r₁` of `spartan.outer`), the slot point `x` and the sent folds, which claim
`Fold_ρ(x)` for each router (the claims `router.cycles` reduces as in RV64I). -/
structure SlotsOrdinaryOutput (logT : ℕ) (Γ : Type) where
  /-- The input claims, passed on. -/
  input : SlotsPrefixInput logT Γ
  /-- The slot point `x`, low first. -/
  x : Fin 17 → F128
  /-- The sent folds. -/
  folds : RouterSlotsFolds

/-- **The output claims of `router.slots` for `RV64I_Zicclsm`**: with a straddle family
(`straddle = true`) those of the prefix stage, whose exit field after `c_native` is `c_mem` and
which give the pending straddle claims (`SlotsPrefixOutput.zicclsmPending`); with no family
those of the ordinary batch. -/
abbrev ZicclsmSlotsOutput (logT : ℕ) (Γ : Type) (straddle : Bool) : Type :=
  cond straddle (SlotsPrefixOutput logT Γ F128) (SlotsOrdinaryOutput logT Γ)

/-! ## The ordinary batch -/

variable {O : OracleBundle} {logT : ℕ} {Γ : Type}

/-- **The ordinary batch**, with no straddle family: 17 rounds of degree two from
`c_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, the five folds after the rounds and the term
`∑_ρ W_ρ(x) f_ρ`.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 723-743 and 785-796) -/
def zicclsmSlotsBatch (N : SlotsNative O logT) :
    Batch O (WithValue (SlotsPrefixInput logT Γ) (Fin 2 → F128)) (SlotsOrdinaryOutput logT Γ) where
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
  term z x f _ := ∑ ρ, N.weight z.claims.ρ₁ z.value x ρ * f.get ρ
  makeOutput z x _ f _ := ⟨z.claims, x, f⟩
  summand z d _ := N.summand z.claims.ρ₁ z.value d z.claims.r₁
  honestSent z x d := RouterSlotsFolds.ofFn (N.fold d z.claims.r₁ x)
  Pre z d := N.SumcheckClaim z.claims.ρ₁ z.claims.r₁ z.claims.values z.value d
  Post y d := y.folds = RouterSlotsFolds.ofFn (N.fold d y.input.r₁ y.x)

/-! ## The two forms of the stage -/

variable {ι : Type}

/-- The side claims after the lane draw: each side polynomial is zero, and its output claim says
it vanishes at the slot point. -/
def zicclsmSlotsSide (N : SlotsNative O logT)
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    (zicclsmSlotsBatch (Γ := Γ) N).Side ι where
  poly z d i := side z.claims d i
  degree_le z d i j := degree_le z.claims d i j
  post y d := ∀ i, MvPolynomial.eval y.x (side y.input d i) = 0
  post_iff _ _ _ _ _ _ := Iff.rfl

/-- **`router.slots` with no straddle family**: the lane draw, then the ordinary batch carrying
the side family. -/
def routerSlotsOrdinaryStage (N : SlotsNative O logT)
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    Stage O (SlotsPrefixInput logT Γ) (SlotsOrdinaryOutput logT Γ) :=
  (slotsPrefixDraw N fun y d => ∀ i, side y d i = 0).seq
    ((zicclsmSlotsBatch N).stageWithSide (zicclsmSlotsSide N side degree_le)) id

/-- **`router.slots` in either form**: with a straddle family the prefix stage at the straddle
gathers (`prefixRouterSlotsSideStage`), with none the ordinary batch, both carrying the side
family. Rust picks the form by the presence of gathers
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::mode`, lines 90-98). -/
def zicclsmSlotsForm (straddle : Bool) (N : SlotsNative O logT) (G : ZicclsmSlotGathers O Γ)
    (side : SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    Stage O (SlotsPrefixInput logT Γ) (ZicclsmSlotsOutput logT Γ straddle) :=
  match straddle with
  | true => prefixRouterSlotsSideStage N G.toSlotsGathers side degree_le
  | false => routerSlotsOrdinaryStage N side degree_le

/-! ## The mask-2 stage -/

variable (adm : ZicclsmAdmitted) (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- **The mask-2 native data**: the mask-2 route weight `zicclsmSlotWeight`, the mask-2 fold
`zicclsmSlotFold` on the bit table and the straddle rows decoded from the committed cells, and
the lane factors of the mask-2 routed witness that `spartan.outer` reduces
(`zicclsmOuterWitness`). -/
def zicclsmSlotsNative : SlotsNative O adm.layout.logT where
  weight := zicclsmSlotWeight adm
  fold d := zicclsmSlotFold adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d))
  trueValues d := laneTrueValues (zicclsmOuterWitness adm view bitsOf d)

/-- **`router.slots` for `RV64I_Zicclsm`**, from the output claims of `spartan.outer` (and, with a
straddle family, the value bind's summed gather claim) and the side claims `side = 0`, to the
fold claims at the slot point `x`, the side claims at `x` and, with a family, the pending
straddle claims. With no straddle family it is the ordinary batch over the mask-2 routes, with a
family the prefix stage of `Configured/Slots.lean` at the mask-2 native data.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (lines 192-223) -/
def routerSlotsZicclsmStage (G : ZicclsmSlotGathers O Γ)
    (side : SlotsPrefixInput adm.layout.logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128)
    (degree_le : ∀ y d i j, (side y d i).degreeOf j ≤ 2) :
    Stage O (SlotsPrefixInput adm.layout.logT Γ)
      (ZicclsmSlotsOutput adm.layout.logT Γ adm.occupancy.any) :=
  zicclsmSlotsForm adm.occupancy.any (zicclsmSlotsNative adm view bitsOf) G side degree_le

/-! ## Side families on the word bits -/

/-- **A side family of word-bit tables**: for each index `i`, the extension of the table
`table y d i` on the 64 word bits in the bit slots `0` to `5` (`bitSlotPoly`). It is zero exactly
when the table is, and at `x` it is the table read at the bit point `x_{0:6}`. -/
def bitSlotSide (table : SlotsPrefixInput logT Γ → O.Data → ι → Fin (2 ^ 6) → F128) :
    SlotsPrefixInput logT Γ → O.Data → ι → MvPolynomial (Fin 17) F128 :=
  fun y d i => bitSlotPoly (table y d i)

/-- **The combined protection tables on the word bits**: at RAM word `k` and cycle `j`, the
table `bit ↦ native[bit, j] + C(k) Σ_P WA_P[k, bit, j]` (`combinedProtectionTable`). The port
tables `H y` may read the claims before `router.slots`, not its draws. -/
def protectionSlotTable {a t : ℕ} (H : SlotsPrefixInput logT Γ → PortMemoryHooks O a t)
    (native : SlotsPrefixInput logT Γ → O.Data → Fin 64 → Fin (2 ^ t) → F128)
    (mask : Fin (2 ^ a) → F128) :
    SlotsPrefixInput logT Γ → O.Data → Fin (2 ^ a) × Fin (2 ^ t) → Fin (2 ^ 6) → F128 :=
  fun y d i bit => combinedProtectionTable (H y) (native y d) mask d i.1 bit i.2

end BinaryJoltQed.Piop.Stages
