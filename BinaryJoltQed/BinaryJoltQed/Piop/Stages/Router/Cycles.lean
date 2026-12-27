import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.Router.Mirror
import BinaryJoltQed.Piop.Stages.TableEval
import BinaryJoltQed.Piop.WitnessOracle
import BinaryJoltQed.Verifier.Stages.Router.Cycles

/-!
# The RV64I stage `router.cycles`

`router.slots` leaves, for each of the five lane routers `ρ`, a claim about its fold at the slot
point `x ∈ F^17`:
`Fold_ρ(x) = ∑_{y ∈ {0,1}^t} eq(r₁, y) · Source_ρ(x_src, y) · Select_ρ(x_sel, y)`,
with `r₁` the cycle point of `spartan.outer` and `t = log T`. For fixed `x` each factor is a table
on the `T` cycles, and `router.cycles` runs one batch of five Sum-checks over the `t` cycle
variables, one member per router. The selector of a router is a product of factors that read
disjoint coordinates of `x`, so each member is a product of at most five multilinear cycle
tables (`variantFactors` to `branchFactors`):

| member  | `∑ y, eq(r₁, y) · …`                                          | degree |
|---------|---------------------------------------------------------------|--------|
| Variant | `Source_V(x_{0:10}, y) · Variant(x_{10:16}, y)`               | 3      |
| Shift   | `Rs2(x_{0:6}, y) · Pos₀(x_{6:9}, y) · Pos₁(x_{9:12}, y) · ShiftKind(x_{12:15}, y)` | 5 |
| Memory  | `Source_M(x_{0:6} ‖ x_9, y) · Pos₀(x_{6:9}, y) · AccessKind(x_{11:15}, y)` | 4 |
| Compare | `Source_C(x_{0:6} ‖ x_{12:14}, y) · Pos₀ · Pos₁ · KeyKind(x_{14:17}, y)` | 5 |
| Branch  | `Source_B(x_{0:7}, y) · Branch(y) · SB(y)`                    | 4      |

The rounds bind the cycle variables low bit first and all have degree five. Their point is the
cycle point `r₃`. The prover then sends the 18 values of the factors at `r₃` (`routerOpenings`),
from which the verifier computes each member's value `eq(r₁, r₃) · Source_ρ · Select_ρ`
(`routerTerm`): the source of a router is a sum of word tables weighted by `eq` at slices of `x`,
which the verifier computes itself. This is the paper's cycle-routing Sum-check (§4, "Routers",
Table `tab:piop-2b`). The block `routerCycles` is the batch, with
`B = routerCyclesBatch admitted bitsOf`:

```
protocol
  input c
  verifier sends challenge β : LaneRouter → F128
  run e, oracles o ← fun _ => sumcheckWithSchedule (B.combinedPoly c β) B.degree
    ⟨B.combinedClaim c β⟩
  prover sends v : Values := routerOpenings (bitsOf o) c.x e.point
  verifier checks "terminal" : e.value = ∑ ρ, β_ρ · routerTerm c e.point v ρ
  output ⟨c.x, e.point, v⟩, oracles o
```

* `c` is the input `RouterCyclesInput`: `r₁`, `x` and the five fold claims.
* `β` are the batching coefficients, one per router (the paper's `γ_r`), and the `run` line is
  the Sum-check over `∑_ρ β_ρ f_ρ` from `∑_ρ β_ρ Fold_ρ` to the claim `e.value` at
  `r₃ = e.point`.
* `v` are the 18 sent values. The code's check is `B.Terminal`, which reduces to the equation
  shown because no member defers (`eval_routerCycles`).
* The output `RouterCyclesOutput` holds `x`, `r₃` and `v`, which `memory.read`, `memory.bytecode`
  and `reduce.cycles` read (`TailInput` in `Piop/Stages/Tail.lean`).

The rounds also bind the cycle variables of the one-hot mirror residuals of the address chunks,
which the verifier does not see: the stage carries them as a side family of the batch
(`routerMirrorSide`, `Batch.stageWithSide`), from the claim that every chunk is one-hot to the
claim `ChunkMirrorsRestricted` that every batched mirror residual vanishes at `r₃`, which
`memory.read`, `memory.bytecode` and `reduce.cycles` read. The side polynomials are multilinear,
so the error stays `(5t + 1) / |F|`.

## Main definitions

* `RouterCyclesInput`, `RouterCyclesOutput`: the input and output claims.
* `atAddress`, `variantFactors` … `branchFactors`, `routerSummand`: the members.
* `RouterFoldsHold`: the fold claims are true.
* `routerOpenings`, `routerSource`, `routerTerm`: the honest values and each member's term.
* `routerCyclesBatch`, `routerMirrorSide`, `routerCyclesStage`: the batch, its mirror side
  family and its stage.
* `routerCycles`, `routerCyclesTranscript`: the block and its transcript.

## Main statements

* `routerCycles_eq_script`, `routerCycles_eq_bind`: the block is the stage's script, and the draw
  of `β`, the Sum-check and the terminal.
* `eval_routerCycles`: the verifier's checks on a full transcript, in transcript order.
* `routerCyclesStage_pre`, `routerCyclesStage_post`: the input and output claims.
* `routerCyclesStage_errBound`: the error is `(5t + 1) / |F|`.

`Piop/Stages/Router/CyclesCert.lean` certifies the stage (`routerCyclesStage_cert`).

## Implementation notes

The input claims are stated with the selector written factor by factor, the form the members
read; `Tables.select` multiplies the same factors on Boolean selector indices. The output claims
read the 18 values at the slices of `x` that their members read, in the two-part form
`twoPartValue` of `memory.read`. RV64I has no port link, no straddle link and no advice, so the
batch has no draw before its coefficients
(`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::draw_links`, lines 192-224) and
its coverage check is trivial: the residual `advice_residual` (lines 141-152) is `count_m` plus
the port flag counts plus the advice value, and without port classes the verifier checks that it
is zero at `count_m = 0`
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, lines 779-781,
through `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs:20-34`),
so with no port and no advice its equation is `0 = 0`.

## References

* `crates/binary-jolt-verifier/src/stages/router/cycles/mod.rs::RouterCyclesBatchSumchecks`
  (lines 40-46): the five members in the order Variant, Shift, Memory, Compare, Branch.
* `crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream`
  (lines 106-120): `r₁` from `spartan.outer`, `x` and the folds from `router.slots`.
* `crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::new`
  (lines 45-109): the word weights and the constant weights at `x`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice eqAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (admitted : Admitted)

/-! ## The claims -/

/-- **The input claims of `router.cycles`**: the cycle point `r₁` of `spartan.outer`, the slot
point `x` of `router.slots`, and the claimed folds of the five routers at `x`.
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream` (lines 106-120) -/
structure RouterCyclesInput where
  /-- The cycle point `r₁` of `spartan.outer`. -/
  r₁ : Fin admitted.logT → F128
  /-- The slot point `x` of `router.slots`. -/
  x : Fin 17 → F128
  /-- The claimed value of `Fold_V(x)`. -/
  variantFold : F128
  /-- The claimed value of `Fold_S(x)`. -/
  shiftFold : F128
  /-- The claimed value of `Fold_M(x)`. -/
  memoryFold : F128
  /-- The claimed value of `Fold_C(x)`. -/
  compareFold : F128
  /-- The claimed value of `Fold_B(x)`. -/
  branchFold : F128

/-- **The output claims of `router.cycles`**: the slot point `x`, the cycle point `r₃` of the
rounds and the 18 sent values, which claim the factors of the members at `r₃`
(`routerOpenings`).
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::Output` (lines 29-42) -/
structure RouterCyclesOutput where
  /-- The slot point `x`. -/
  x : Fin 17 → F128
  /-- The cycle point `r₃`, the challenges of the `t` rounds in draw order. -/
  r₃ : Fin admitted.logT → F128
  /-- The 18 sent values, claimed to be `routerOpenings` at `(x, r₃)`. -/
  values : Values

variable {admitted}

/-- The claimed fold of router `ρ`. -/
def RouterCyclesInput.fold (c : RouterCyclesInput admitted) : LaneRouter → F128
  | .variant => c.variantFold
  | .shift => c.shiftFold
  | .memory => c.memoryFold
  | .compare => c.compareFold
  | .branch => c.branchFold

/-- A sum over the five routers is the sum of its terms, in batch order. -/
theorem LaneRouter.sum_univ {M : Type} [AddCommMonoid M] (f : LaneRouter → M) :
    ∑ ρ, f ρ = f .variant + f .shift + f .memory + f .compare + f .branch := by
  rw [show (Finset.univ : Finset LaneRouter) = {.variant, .shift, .memory, .compare, .branch}
    from rfl]
  simp [add_assoc]

/-! ## The members -/

/-- **A table on indices and cycles read at the index point `u`**: the cycle table
`y ↦ T(u, y) = ∑_a eq(u, a) T[a, y]`. The index is an address bit slice for the word tables and a
selector index for the selector tables such as `Variant(x_{10:16}, ·)`. -/
def atAddress {w n : ℕ} (T : Fin (2 ^ w) → Fin (2 ^ n) → F128) (u : Fin w → F128) :
    Fin (2 ^ n) → F128 :=
  fun y => mleAt u fun a => T a y

/-- The coordinates of `x` that the source of router `ρ` reads, `x_src`
(`Tables.LaneRouter.sourceSlot`). -/
def sourcePoint (x : Fin 17 → F128) (ρ : LaneRouter) : Fin ρ.sourceBits → F128 :=
  fun i => x (ρ.sourceSlot i)

/-- **The source factor** `y ↦ Source_ρ(x_src, y)` of router `ρ`, with `Tables.source`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::factor_point`
(lines 121-130) -/
def sourceFactor (w : BitTable admitted) (x : Fin 17 → F128) (ρ : LaneRouter) :
    Fin (2 ^ admitted.logT) → F128 :=
  atAddress (Tables.source admitted.widths (fieldTable w) admitted.pub ρ) (sourcePoint x ρ)

/-- The equality table `y ↦ eq(r₁, y)` on the cycles. -/
def eqFactor (r₁ : Fin admitted.logT → F128) : Fin (2 ^ admitted.logT) → F128 :=
  fun y => eq r₁ (bits y)

/-- The position factor `y ↦ Pos_δ(x_{6+3δ:9+3δ}, y)`. -/
def posFactor (w : BitTable admitted) (x : Fin 17 → F128) (δ : Fin 2) :
    Fin (2 ^ admitted.logT) → F128 :=
  atAddress (Tables.posTable (fieldTable w) δ) (slice x (6 + 3 * δ.val) 3)

variable (c : RouterCyclesInput admitted) (w : BitTable admitted)

/-- **The Variant member** `∑ y, eq(r₁, y) · Source_V(x_{0:10}, y) · Variant(x_{10:16}, y)`, as
its list of factor tables.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::RouterCycleVariant` -/
def variantFactors : List (Fin (2 ^ admitted.logT) → F128) :=
  [eqFactor c.r₁, sourceFactor w c.x .variant,
    atAddress (Tables.variant admitted.widths (fieldTable w) admitted.pub) (slice c.x 10 6)]

/-- **The Shift member**
`∑ y, eq(r₁, y) · Rs2(x_{0:6}, y) · Pos₀(x_{6:9}, y) · Pos₁(x_{9:12}, y) · ShiftKind(x_{12:15}, y)`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::RouterCycleShift` -/
def shiftFactors : List (Fin (2 ^ admitted.logT) → F128) :=
  [eqFactor c.r₁, sourceFactor w c.x .shift, posFactor w c.x 0, posFactor w c.x 1,
    atAddress (Tables.shiftKind admitted.widths (fieldTable w) admitted.pub) (slice c.x 12 3)]

/-- **The Memory member**
`∑ y, eq(r₁, y) · Source_M(x_{0:6} ‖ x_9, y) · Pos₀(x_{6:9}, y) · AccessKind(x_{11:15}, y)`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::RouterCycleMemory` -/
def memoryFactors : List (Fin (2 ^ admitted.logT) → F128) :=
  [eqFactor c.r₁, sourceFactor w c.x .memory, posFactor w c.x 0,
    atAddress (Tables.accessKind admitted.widths (fieldTable w) admitted.pub) (slice c.x 11 4)]

/-- **The Compare member** `∑ y, eq(r₁, y) · Source_C(x_{0:6} ‖ x_{12:14}, y) · Pos₀(x_{6:9}, y)
· Pos₁(x_{9:12}, y) · KeyKind(x_{14:17}, y)`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::RouterCycleCompare` -/
def compareFactors : List (Fin (2 ^ admitted.logT) → F128) :=
  [eqFactor c.r₁, sourceFactor w c.x .compare, posFactor w c.x 0, posFactor w c.x 1,
    atAddress (Tables.keyKind admitted.widths (fieldTable w) admitted.pub) (slice c.x 14 3)]

/-- **The Branch member** `∑ y, eq(r₁, y) · Source_B(x_{0:7}, y) · Branch(y) · SB(y)`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::RouterCycleBranch` -/
def branchFactors : List (Fin (2 ^ admitted.logT) → F128) :=
  [eqFactor c.r₁, sourceFactor w c.x .branch,
    Tables.branch admitted.widths (fieldTable w) admitted.pub, Tables.sbTable (fieldTable w)]

/-- The factor tables of the member of router `ρ`. -/
def routerFactors : LaneRouter → List (Fin (2 ^ admitted.logT) → F128)
  | .variant => variantFactors c w
  | .shift => shiftFactors c w
  | .memory => memoryFactors c w
  | .compare => compareFactors c w
  | .branch => branchFactors c w

/-- **The polynomial of the member of router `ρ`** in the `t` cycle variables: the product of
the multilinear extensions of its factor tables, of degree at most five in each variable. -/
def routerSummand (ρ : LaneRouter) : MvPolynomial (Fin admitted.logT) F128 :=
  onePartProd (routerFactors c w ρ)

/-- **The fold claims are true** of the witness `w`: each claimed fold is the sum over the
cycles of the product of its member's factors. -/
structure RouterFoldsHold : Prop where
  /-- `Fold_V(x) = ∑ y, eq(r₁, y) · Source_V(x_{0:10}, y) · Variant(x_{10:16}, y)`. -/
  variant : c.variantFold = ∑ y, ((variantFactors c w).map fun f => f y).prod
  /-- `Fold_S(x) = ∑ y, eq(r₁, y) · Rs2 · Pos₀ · Pos₁ · ShiftKind`. -/
  shift : c.shiftFold = ∑ y, ((shiftFactors c w).map fun f => f y).prod
  /-- `Fold_M(x) = ∑ y, eq(r₁, y) · Source_M · Pos₀ · AccessKind`. -/
  memory : c.memoryFold = ∑ y, ((memoryFactors c w).map fun f => f y).prod
  /-- `Fold_C(x) = ∑ y, eq(r₁, y) · Source_C · Pos₀ · Pos₁ · KeyKind`. -/
  compare : c.compareFold = ∑ y, ((compareFactors c w).map fun f => f y).prod
  /-- `Fold_B(x) = ∑ y, eq(r₁, y) · Source_B · Branch · SB`. -/
  branch : c.branchFold = ∑ y, ((branchFactors c w).map fun f => f y).prod

/-! ## The sent values and the terms -/

/-- **The 18 true values at `r₃`**, in wire order (the field order of `Values`, as
`Values.toList` absorbs them): the words `Rs1`, `Rs2`, `RdPre`, `Imm`, `FT`, `PCImm`, `PC` and
`NextPC` at `(x_{0:6}, r₃)`, `VariantBits(x_{0:10}, r₃)`, `Variant(x_{10:16}, r₃)`,
`ShiftKind(x_{12:15}, r₃)`, the positions `Pos₀(x_{6:9}, r₃)` and `Pos₁(x_{9:12}, r₃)`, the word
`RamRead(x_{0:6}, r₃)`, `AccessKind(x_{11:15}, r₃)`, `KeyKind(x_{14:17}, r₃)`, `Branch(r₃)` and
`SB(r₃)`. These are the honest prover's message.
`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::sent` (line 127) and
`CyclesShape::native_reads` (lines 166-172: ten Variant values, five Shift and Memory values and
three Compare and Branch values on RV64I, with no advice, straddle, `inc` or exit value) -/
def routerOpenings (x : Fin 17 → F128) (r₃ : Fin admitted.logT → F128) : Values :=
  let table := fieldTable w
  let word := fun (T : Fin 64 → Fin (2 ^ admitted.logT) → F128) => twoPartValue (slice x 0 6) r₃ T
  { rs1 := word (Tables.rs1 admitted.widths table admitted.pub)
    rs2 := word (Tables.rs2 admitted.widths table admitted.pub)
    rdPre := word (Tables.rdPre admitted.widths table admitted.pub)
    imm := word (Tables.imm admitted.widths table admitted.pub)
    fallThroughPC := word (Tables.ft admitted.widths table admitted.pub)
    pcPlusImm := word (Tables.pcImm admitted.widths table admitted.pub)
    pc := word (Tables.pc admitted.widths table admitted.pub)
    nextPC := word (Tables.nextPC admitted.widths table admitted.pub)
    variantBits := twoPartValue (slice x 0 10) r₃ (Tables.variantBits admitted.widths table)
    variant := twoPartValue (slice x 10 6) r₃ (Tables.variant admitted.widths table admitted.pub)
    shiftKind :=
      twoPartValue (slice x 12 3) r₃ (Tables.shiftKind admitted.widths table admitted.pub)
    pos0 := twoPartValue (slice x 6 3) r₃ (Tables.posTable table 0)
    pos1 := twoPartValue (slice x 9 3) r₃ (Tables.posTable table 1)
    ramRead := word (Tables.ramRead admitted.widths table admitted.pub)
    accessKind :=
      twoPartValue (slice x 11 4) r₃ (Tables.accessKind admitted.widths table admitted.pub)
    keyKind := twoPartValue (slice x 14 3) r₃ (Tables.keyKind admitted.widths table admitted.pub)
    branch := mleAt r₃ (Tables.branch admitted.widths table admitted.pub)
    shouldBranch := mleAt r₃ (Tables.sbTable table) }

/-- **The source of router `ρ` at `r₃`** from the sent values `v`, with the weights that the
verifier computes from `x`:
* Variant: `∑_{n<8} eq(x_{6:10}, n) D_n + VariantBits + eq(x_{0:10}, 768)`, with the words
  `D = (Rs1, Rs2, RdPre, Imm, FT, PCImm, PC, NextPC)`;
* Shift: `Rs2`;
* Memory: `eq(x_9, 0) RamRead + eq(x_9, 1) RdPre`;
* Compare: `∑_{n<3} eq(x_{12:14}, n) U_n + eq(x_{0:6}, 0) eq(x_{12:14}, 3)`, with
  `U = (Rs1, Rs2, Imm)`;
* Branch: `eq(x_6, 0) FT + eq(x_6, 1) PCImm`.

`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::new`
(lines 45-109) -/
def routerSource (x : Fin 17 → F128) (v : Values) : LaneRouter → F128
  | .variant =>
      (∑ n : Fin 8, eqAt (slice x 6 4) n.val *
        ![v.rs1, v.rs2, v.rdPre, v.imm, v.fallThroughPC, v.pcPlusImm, v.pc, v.nextPC] n) +
      v.variantBits + eqAt (slice x 0 10) 768
  | .shift => v.rs2
  | .memory => eqAt (slice x 9 1) 0 * v.ramRead + eqAt (slice x 9 1) 1 * v.rdPre
  | .compare => eqAt (slice x 12 2) 0 * v.rs1 + eqAt (slice x 12 2) 1 * v.rs2 +
      eqAt (slice x 12 2) 2 * v.imm + eqAt (slice x 0 6) 0 * eqAt (slice x 12 2) 3
  | .branch => eqAt (slice x 6 1) 0 * v.fallThroughPC + eqAt (slice x 6 1) 1 * v.pcPlusImm

/-- **The term of the member of router `ρ`** at `r₃` from the sent values `v`:
`eq(r₁, r₃)` times the source (`routerSource`) times the selector factors.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::term`
(lines 136-152) -/
def routerTerm (r₃ : Fin admitted.logT → F128) (v : Values) : LaneRouter → F128
  | .variant => eq c.r₁ r₃ * routerSource c.x v .variant * v.variant
  | .shift => eq c.r₁ r₃ * routerSource c.x v .shift * v.pos0 * v.pos1 * v.shiftKind
  | .memory => eq c.r₁ r₃ * routerSource c.x v .memory * v.pos0 * v.accessKind
  | .compare => eq c.r₁ r₃ * routerSource c.x v .compare * v.pos0 * v.pos1 * v.keyKind
  | .branch => eq c.r₁ r₃ * routerSource c.x v .branch * v.branch * v.shouldBranch

/-! ## The batch and the stage -/

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

variable (admitted) in
/-- **The batch of `router.cycles`**: five members, one per router, on all `t` cycle rounds, with
every round of degree five, none deferred; the honest prover sends `routerOpenings`, and the
output claims say that the sent values are those openings.
`crates/binary-jolt-verifier/src/stages/router/cycles/mod.rs::RouterCyclesBatchSumchecks`
(lines 40-46) -/
def routerCyclesBatch : Batch O (RouterCyclesInput admitted) (RouterCyclesOutput admitted) where
  Member := LaneRouter
  rounds := admitted.logT
  window _ := .full
  degree _ := 5
  degree_pos _ := by omega
  deferred := none
  Points := Fin admitted.logT → F128
  SentOut := Values
  points _ r := r
  claim c := c.fold
  term c r₃ v ρ := routerTerm c r₃ v ρ
  makeOutput c r₃ _ v _ := ⟨c.x, r₃, v⟩
  summand c d ρ := routerSummand c (bitsOf d) ρ
  honestSent c r₃ d := routerOpenings (bitsOf d) c.x r₃
  Pre c d := RouterFoldsHold c (bitsOf d)
  Post y d := y.values = routerOpenings (bitsOf d) y.x y.r₃

variable (admitted) in
/-- **The mirror side family of `router.cycles`**: for each chunk `c` and digit monomial `s`, the
multilinear polynomial `h_{c,s}` in the cycle variables whose value at `r` is the coefficient of
`U^s` in the batched mirror residual `Q_c(r, ·)` (`cycleMirrorCoeff`). The side claim is that
every chunk is one-hot (`cycleMirrorCoeff_eq_zero_iff`), and the side output claim is
`ChunkMirrorsRestricted` at `r₃`. The polynomials are multilinear, below the degree five of the
rounds, so they add no error (`Batch.Side`). -/
def routerMirrorSide : (routerCyclesBatch admitted bitsOf).Side (MirrorMonomial admitted) where
  poly _ d i := cycleMirrorCoeff (bitsOf d) i
  degree_le _ d i k := (degreeOf_cycleMirrorCoeff_le (bitsOf d) i k).trans (by show 1 ≤ 5; omega)
  post y d := ChunkMirrorsRestricted admitted y.r₃ (bitsOf d)
  post_iff _ d r _ _ _ := (forall_eval_cycleMirrorCoeff_iff (bitsOf d) r).symm

variable (admitted) in
/-- **The stage `router.cycles`**, from the fold claims (`RouterFoldsHold`) and the claim that
every chunk is one-hot to the claims that the sent values are the factors at `r₃`
(`routerOpenings`) and that the batched mirror residual of every chunk vanishes at `r₃`
(`ChunkMirrorsRestricted`).

1. The verifier draws `β_ρ` for each router.
2. The `t` rounds of degree five reduce `∑_ρ β_ρ Fold_ρ` to `v'` at `r₃`.
3. The prover sends the 18 values `v`.
4. The verifier checks `v' = ∑_ρ β_ρ · routerTerm c r₃ v ρ`.
5. It outputs `x`, `r₃` and `v`.

Its error is `(5t + 1) / |F|` (`routerCyclesStage_errBound`). The rounds also bind the cycle
variables of the mirror residuals (`routerMirrorSide`), which the verifier does not see: a chunk
that is not one-hot leaves a residual that the `t` challenges send to zero with probability at most
`1 / |F|` each, within the round error `5 / |F|`. This is the term that
`prob_ramMirrorRestricted_le` and `prob_bytecodeMirrorRestricted_le` bound by `t / |F|` at a
uniform `r₃`. -/
def routerCyclesStage : Stage O (RouterCyclesInput admitted) (RouterCyclesOutput admitted) :=
  (routerCyclesBatch admitted bitsOf).stageWithSide (routerMirrorSide admitted bitsOf)

/-- **The input claims of `router.cycles`** are the fold claims and the claim that every chunk is
one-hot. -/
theorem routerCyclesStage_pre (c : RouterCyclesInput admitted) (d : O.Data) :
    (routerCyclesStage admitted bitsOf).Pre c d ↔
      RouterFoldsHold c (bitsOf d) ∧ ChunksOneHot admitted.widths (fieldTable (bitsOf d)) :=
  and_congr Iff.rfl (cycleMirrorCoeff_eq_zero_iff (bitsOf d))

/-- **The output claims of `router.cycles`**: the sent values are the factors at `r₃`, and the
batched mirror residual of every chunk vanishes at `r₃`. -/
theorem routerCyclesStage_post (y : RouterCyclesOutput admitted) (d : O.Data) :
    (routerCyclesStage admitted bitsOf).Post y d ↔
      y.values = routerOpenings (bitsOf d) y.x y.r₃ ∧
        ChunkMirrorsRestricted admitted y.r₃ (bitsOf d) :=
  Iff.rfl

/-- **The error of `router.cycles`** is `(5t + 1) / |F|`: `1 / |F|` at `β` and `5 / |F|` at each
of the `t` rounds. -/
theorem routerCyclesStage_errBound : (routerCyclesStage admitted bitsOf).errBound =
    (5 * admitted.logT + 1 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (routerCyclesBatch admitted bitsOf).degree j = 5 := rfl
  have rounds : (routerCyclesBatch admitted bitsOf).rounds = admitted.logT := rfl
  simp only [routerCyclesStage, Batch.stageWithSide, BatchSpec.errBound, degree, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, rounds, nsmul_eq_mul, Nat.cast_ofNat,
    ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-! ## The block -/

/-- The terminal check is decidable, at the types that the block of `router.cycles` names. -/
instance (c : RouterCyclesInput admitted)
    (r : Fin (routerCyclesBatch admitted bitsOf).rounds → F128) (β : LaneRouter → F128)
    (value : F128) (v : Values) :
    Decidable ((routerCyclesBatch admitted bitsOf).Terminal c r β value v) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable (admitted) in
/-- **The block of `router.cycles`**: the draw of `β`, the Sum-check, the sent values, the
terminal check and the output. -/
def routerCycles : Choreo.OracleScript (RouterCyclesInput admitted) O
    (RouterCyclesOutput admitted) O (routerCyclesStage admitted bitsOf).spec Unit Unit :=
  protocol
    input c
    verifier sends challenge β : LaneRouter → F128
    run e, oracles o ← fun _ =>
      sumcheckWithSchedule ((routerCyclesBatch admitted bitsOf).combinedPoly c β)
        (routerCyclesBatch admitted bitsOf).degree
        ⟨(routerCyclesBatch admitted bitsOf).combinedClaim c β⟩
    prover sends v : Values := routerOpenings (bitsOf o) c.x e.point
    verifier checks "terminal" : (routerCyclesBatch admitted bitsOf).Terminal c e.point β e.value v
    output ⟨c.x, e.point, v⟩, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem routerCycles_eq_script :
    routerCycles admitted bitsOf = (routerCyclesStage admitted bitsOf).script :=
  rfl

/-- **The block is the draw of `β`, the Sum-check and the terminal**, by definition. -/
theorem routerCycles_eq_bind (c : RouterCyclesInput admitted) :
    routerCycles admitted bitsOf c = Choreo.challenge (LaneRouter → F128) fun β =>
      (sumcheckWithSchedule ((routerCyclesBatch admitted bitsOf).combinedPoly c β)
        (routerCyclesBatch admitted bitsOf).degree
        ⟨(routerCyclesBatch admitted bitsOf).combinedClaim c β⟩).bind fun e =>
        Choreo.send Values (fun _ d => pure ⟨routerOpenings (bitsOf d) c.x e.point, ()⟩)
          fun v => checkThenOutput "terminal"
            (decide ((routerCyclesBatch admitted bitsOf).Terminal c e.point β e.value v))
            ⟨c.x, e.point, v⟩ :=
  rfl

variable (admitted) in
/-- **The transcript of `router.cycles`**, in transcript order: the coefficients `β`, the rounds
and the sent values. -/
def routerCyclesTranscript (β : LaneRouter → F128)
    (rounds : OracleTranscript (routerCyclesBatch admitted bitsOf).roundsSpec) (v : Values) :
    OracleTranscript (routerCyclesStage admitted bitsOf).spec :=
  (routerCyclesBatch admitted bitsOf).transcript β rounds v

/-- **The verifier's checks**, in transcript order (steps 1-5 of `routerCyclesStage`). On the
coefficients `β`, the rounds and the sent values `v`, the verifier makes the round checks of the
decoded rounds from `∑_ρ β_ρ Fold_ρ`, which give `r₃` and `v'`, then the terminal check
`v' = eq(r₁, r₃) · ∑_ρ β_ρ Source_ρ Select_ρ` written out per router, and outputs `x`, `r₃`, `v`.
The round checks pass on every transcript (`roundChecks_decodeRounds`), so the terminal check is
the test.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 723-799) -/
theorem eval_routerCycles (c : RouterCyclesInput admitted) (d : O.Data) (β : LaneRouter → F128)
    (rounds : OracleTranscript (routerCyclesBatch admitted bitsOf).roundsSpec) (v : Values) :
    (routerCycles admitted bitsOf c).eval d (routerCyclesTranscript admitted bitsOf β rounds v) =
      let B := routerCyclesBatch admitted bitsOf
      let claim := β .variant * c.variantFold + β .shift * c.shiftFold +
        β .memory * c.memoryFold + β .compare * c.compareFold + β .branch * c.branchFold
      let tr := B.decode claim rounds
      let r₃ := B.point tr
      let e := eq c.r₁ r₃
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (B.finalValue claim tr =
            β .variant * (e * routerSource c.x v .variant * v.variant) +
            β .shift * (e * v.rs2 * v.pos0 * v.pos1 * v.shiftKind) +
            β .memory * (e * routerSource c.x v .memory * v.pos0 * v.accessKind) +
            β .compare * (e * routerSource c.x v .compare * v.pos0 * v.pos1 * v.keyKind) +
            β .branch * (e * routerSource c.x v .branch * v.branch * v.shouldBranch))⟩],
        ⟨c.x, r₃, v⟩, d) := by
  rw [routerCycles_eq_script]
  refine ((routerCyclesBatch admitted bitsOf).eval_stage c d β rounds v).trans ?_
  have split (f : (routerCyclesBatch admitted bitsOf).Member → F128) :
      ∑ ρ, f ρ = f .variant + f .shift + f .memory + f .compare + f .branch :=
    LaneRouter.sum_univ f
  have idle (ρ) (r : Fin (routerCyclesBatch admitted bitsOf).rounds → F128) :
      ((routerCyclesBatch admitted bitsOf).window ρ).idleScale r = 1 :=
    MemberWindow.idleScale_full r
  have term (ρ) (r : Fin (routerCyclesBatch admitted bitsOf).rounds → F128) :
      (routerCyclesBatch admitted bitsOf).term c ((routerCyclesBatch admitted bitsOf).points c r)
        v ρ = routerTerm c r v ρ := rfl
  have claim (ρ) : (routerCyclesBatch admitted bitsOf).claim c ρ = c.fold ρ := rfl
  have shift : routerSource c.x v .shift = v.rs2 := rfl
  simp only [BatchSpec.combinedClaim, split, idle, term, claim, routerTerm, shift,
    RouterCyclesInput.fold, show (routerCyclesBatch admitted bitsOf).deferred = none from rfl,
    reduceCtorEq, ite_false, ne_eq, not_true_eq_false, false_or, Option.map_none, mul_one]
  rfl

end BinaryJoltQed.Piop.Stages
