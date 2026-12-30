import BinaryJoltQed.Piop.Stages.Zicclsm.FieldTables
import BinaryJoltQed.Piop.Stages.Zicclsm.Gathers
import BinaryJoltQed.Piop.Stages.Zicclsm.OuterCert
import BinaryJoltQed.Piop.Stages.Zicclsm.SlotsChecks
import BinaryJoltQed.Piop.Stages.Zicclsm.ValueBindCert

/-!
# The front of the `RV64I_Zicclsm` verifier: `spartan.outer`, the value bind, `router.slots`

The mask-2 verifier opens with three stages. `spartan.outer` reduces the lane relation to three
claims at a point, the straddle value bind checks the value identity of each declared straddle
family and sums its gathers into one claim, and `router.slots` reduces the outer claims and the
summed gather claim to fold claims at the slot point `x`. This file writes the three stages as
the block `zicclsmFront`, the script of the stage `outerToSlotsZicclsm`
(`zicclsmFront_eq_script`), and certifies that stage (`outerToSlotsZicclsm_cert`) with the
error `(4t + 61 + valueBindLoss) / |F|`:

```
protocol
  input x₀
  run v ← protocol
    input x
    run y ← fun _ => (spartanOuterZicclsmStage adm view bitsOf).script x
    run v, oracles o ← fun _ =>
      (straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf) TL TS adm.occupancy).script y
    output v, oracles o
  run z, oracles o ← fun _ =>
    (routerSlotsZicclsmStage adm view bitsOf G (sideWithIncrement Delta dataSide) _).script
      (zicclsmFrontInput v)
  output z, oracles o
```

Here `TL` and `TS` are the field tables of the load and the store family (`loadValueTables`,
`storeValueTables`), `G` the gathers of `router.slots`, built from the cells `loadCells`,
`storeCells` of the field tables (`zicclsmFrontPolys`), and `Delta` the store increment claim
(`zicclsmStoreIncrementClaim`). The lines, with `t = log T`:

* **`spartan.outer`** (`y`). The verifier draws `τ ∈ F^{6+t}` and `β`, runs `6 + t` rounds of
  degree three from the claim `0` to the point `(ρ₁, r₁)` and the value `v'`, receives `az`,
  `bz`, `cz` and checks `v' = β · eq(τ, (ρ₁, r₁)) · (az · bz + cz)`. Its output `y` claims that
  `az`, `bz`, `cz` are the lane factors `A`, `B′`, `C″` of the mask-2 routed witness at
  `(ρ₁, r₁)`. Error `(4t + 25) / |F|`.
* **The value bind** (`v`). For each declared family, loads first, the verifier draws the point
  `z_P`, receives the fields `v_i` and checks `∑_i v_i = 0`, then draws `(λ_P, lo_P, hi_P)`. It
  starts from `y` with an empty gather sum (`zicclsmBindInputClaims`). Its output `v` is `y` with
  each declared family's point, fields and coefficients. It claims the claims of `y`, that the
  summed gather claim `v_G = ∑_P (λ_P v_0 + lo_P v_1 + hi_P v_2)` is the true sum, and, for the
  store family, that its increment field is the true reading (the store increment claim). Error
  `valueBindLoss / |F|`.
* **`router.slots`** (`z`). It reads the outer point and values of `v.claims` and the value
  bind's claims `v` (`zicclsmFrontInput v`). The verifier draws `c = (c_A, c_B)` and `c_0` (with
  a family also `α`), runs 17 rounds of degree two (with a family six head rounds, the exit
  message `(c_native, c_mem)` and eleven tail rounds), receives the five folds `f_ρ` and checks
  `v' = c_0 ∑_ρ W_ρ(x) f_ρ`. Its output `z` claims `f_ρ = Fold_ρ(x)`, the side claims at `x` and,
  with a family, the pending straddle claims. Error `36 / |F|`.

The input claims of the block (`outerToSlotsZicclsm_pre`) are that the lane residual of the
mask-2 routed witness vanishes at every row and cycle, that every declared family's value
identity holds (`Zicclsm.StraddleValuesHold`), and that every data side polynomial is zero.

## The store increment claim in `router.slots`

`router.slots` does not read the store increment claim. Rust keeps it as a claim about the
committed data for a later stage (`delta_claim`,
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:200-209`). Here it passes through the
stage as one polynomial of the side family `sideWithIncrement Delta dataSide`, the data side
family with the store increment claim added at index `none`: the constant `0` when the claim
holds and the constant `1` when it does not. `router.slots` claims of each side polynomial that
it is zero before the stage and that it vanishes at `x` after it. For a constant both say that
the constant is `0`, that is, that the store increment claim holds, so the claim leaves the stage
unchanged and the verifier computes nothing for it (`sideWithIncrement_zero_iff`,
`sideWithIncrement_post_iff`). The other side polynomials, at `some i`, are the data side
polynomials `dataSide d i` on the committed data, such as the protection tables
(`bitSlotSide`); their zero claims pass beside the first two lines. No side polynomial carries
the overlap of the port reads with the native protected stores, which only `memory.read` tests.
It vanishes on the cube by `portOverlapResidual_eq_zero_of_zicclsmPre`, whose hypotheses are the
input claims of the Zicclsm PIOP (`pre : ZicclsmPre adm view bitsOf d`) and that every port read
falls on the cycle of a live record (`reads : PortReadsAtRecords adm view H d`). The port tables
`H` are parameters: neither `ZicclsmPre` nor the input claims of this front give `reads`.

## The seams

`router.slots` consumes the other claims of the value bind, as in Rust, where the slots reader
takes the outer claims and the summed gather claim. Its gathers `G` are built from the cells of
the field tables (`Zicclsm.valueBindPolys`), so their polynomial sums over the word-bit cube to
the value bind's true gather sum by construction (`GatherPolys.holds_iff`): the claim that flows
into `router.slots` is the summed claim, and no premise links the two. With no family the summed
claim is the empty gather sum (`Zicclsm.valueBindOutputClaims_start_claimed`).

## Main definitions

* `zicclsmFrontInput`: the input claims of `router.slots`, the outer point and values that the
  value bind passes on beside its output.
* `zicclsmStoreIncrementClaim`: the store increment claim, which the front carries through
  `router.slots`.
* `sideWithIncrement`: the side family of `router.slots`, the data side family with the store
  increment claim added.
* `outerToSlotsZicclsm`: the front as a stage; `zicclsmFrontSpec`, `zicclsmFront`: its messages
  and challenges, and its script as one block.
* `zicclsmFrontTranscript`: a transcript of the front, from those of the three stages.

## Main statements

* `zicclsmFront_eq_script`, `zicclsmFront_eq_bind`: the block is the script of the stage and its
  three `run` lines, by `rfl`.
* `outerToSlotsZicclsm_pre`, `outerToSlotsZicclsm_post`: the input and output claims.
* `eval_zicclsmFront`: the verifier's checks, those of the three lines in transcript order, the
  outer terminal check and the value checks written as formulas; `eval_routerSlotsZicclsm`
  writes the checks of `router.slots` in both forms.
* `outerToSlotsZicclsm_cert`: the front is certified, for any cell maps `loadCells`, `storeCells`
  and any data side family `dataSide` with the degree bound `deg` (each polynomial of degree at most
  two in each variable).
* `outerToSlotsZicclsm_errBound`: its error is `(4t + 61 + valueBindLoss) / |F|`.
* `sideWithIncrement_zero_iff`, `sideWithIncrement_post_iff`: the side claims before and after
  `router.slots`.

## Implementation notes

The first two lines form an inner block because the stage is the sequence of (`spartan.outer`
then the value bind) with `router.slots`. A block of three lines at one level would have the
messages and challenges `outer ++ (bind ++ slots)` in place of `(outer ++ bind) ++ slots`. The
append of protocol specifications is associative only up to an equivalence of transcripts, so
that block would be the script of a different stage, with its own certificate proof (as the plain
RV64I block `rv64i` is, beside `frontChain`). The checks and their order are the same.

## References

* `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:237-256`: the value bind runs
  after the outer stream.
* `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:192-223`: the slots are read after
  it.
* `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:200-209`: the value bind hands on the
  store's `delta_claim`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle OracleProtocolSpec OracleTranscript)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle}

/-! ## The seam from the value bind to `router.slots` -/

namespace Zicclsm

variable {X : Type} (TL : (m : ℕ) → O.Data → Fin (3 + 0) → Fin (2 ^ (m + 6)) → F128)
  (TS : (m : ℕ) → O.Data → Fin (3 + 1) → Fin (2 ^ (m + 7)) → F128)

/-- With no declared store family the increment claim holds. -/
theorem valueBindDeltaHolds_of_store_eq_none {occ : ZicclsmOccupancy} (h : occ.store = none)
    (y : ValueBindOutput X occ) (d : O.Data) : ValueBindDeltaHolds TS y d := by
  rcases occ with ⟨_, _ | _⟩
  · trivial
  · cases h

/-- **The claims after the value bind, split**: the summed gather claim, the claims before the
value bind apart from their gather sum, and the store increment claim. -/
theorem valueBindOutputClaims_holds_iff (A : ClaimsWithGatherSum O X) {occ : ZicclsmOccupancy}
    (y : ValueBindOutput X occ) (d : O.Data) :
    (valueBindOutputClaims A TL TS occ).Holds y d ↔
      ((valueBindOutputClaims A TL TS occ).claimed y =
          (valueBindOutputClaims A TL TS occ).actual y d) ∧
        A.rest y.claims d ∧ ValueBindDeltaHolds TS y d :=
  Iff.rfl

/-- **With no declared family the summed gather claim holds**: the value bind starts from an empty
gather sum and adds nothing. -/
theorem valueBindOutputClaims_start_claimed (Pre : X → O.Data → Prop) {occ : ZicclsmOccupancy}
    (hl : occ.load = none) (hs : occ.store = none) (y : ValueBindOutput X occ) (d : O.Data) :
    (valueBindOutputClaims (ClaimsWithGatherSum.start Pre) TL TS occ).claimed y =
      (valueBindOutputClaims (ClaimsWithGatherSum.start Pre) TL TS occ).actual y d := by
  obtain ⟨load, store⟩ := occ
  dsimp only at hl hs
  subst hl hs
  simp only [valueBindOutputClaims, ValueBindOutput.gatherSum, ClaimsWithGatherSum.start,
    IfDeclared.elim, add_zero]

end Zicclsm

open Zicclsm (ValueBindOutput ClaimsWithGatherSum GatherPolys FamilyCells)

/-- **The input claims of `router.slots`** under the value bind's claims `y`: the outer point and
values that the value bind passes on, and `y` itself for the gathers. -/
def zicclsmFrontInput {t : ℕ} {occ : ZicclsmOccupancy}
    (y : ValueBindOutput (LaneOuterOutput t) occ) :
    SlotsPrefixInput t (ValueBindOutput (LaneOuterOutput t) occ) :=
  ⟨y.claims.ρ₁, y.claims.r₁, y.claims.values, y⟩

variable {logT : ℕ} {Γ ι : Type}

open scoped Classical in
/-- **The side family of `router.slots` in the front: the data side family with the store
increment claim added.** At `some i` it is the side polynomial
`dataSide d i` on the committed data. At `none` it stands for the claim `Carry` about the value
bind's output, which `router.slots` does not read: it is the constant `0` when `Carry` holds and
the constant `1` when it does not. `router.slots` claims of each side polynomial that it is zero
before the stage and that it vanishes at the slot point `x` after it; for this constant both say
that `Carry` holds (`sideWithIncrement_none_iff`). So the claim passes through the stage
unchanged, and the verifier computes nothing for it. In the front `Carry` is the store
increment claim (`zicclsmStoreIncrementClaim`), the one claim of the value bind that
`router.slots` does not consume. -/
def sideWithIncrement (Carry : Γ → O.Data → Prop)
    (dataSide : O.Data → ι → MvPolynomial (Fin 17) F128) :
    SlotsPrefixInput logT Γ → O.Data → Option ι → MvPolynomial (Fin 17) F128
  | y, d, none => MvPolynomial.C (if Carry y.gathers d then 0 else 1)
  | _, d, some i => dataSide d i

variable (Carry : Γ → O.Data → Prop) (dataSide : O.Data → ι → MvPolynomial (Fin 17) F128)

/-- The side family has degree at most two in each slot variable when the data family has. -/
theorem degreeOf_sideWithIncrement_le (deg : ∀ d i j, (dataSide d i).degreeOf j ≤ 2) :
    ∀ (y : SlotsPrefixInput logT Γ) d i j, (sideWithIncrement Carry dataSide y d i).degreeOf j ≤ 2
  | _, _, none, j => (MvPolynomial.degreeOf_C _ j).trans_le (Nat.zero_le 2)
  | _, d, some i, j => deg d i j

/-- The constant side polynomial is zero, and vanishes at `x`, exactly when `Carry` holds. -/
theorem sideWithIncrement_none_iff (y : SlotsPrefixInput logT Γ) (d : O.Data) (x : Fin 17 → F128) :
    (sideWithIncrement Carry dataSide y d none = 0 ↔ Carry y.gathers d) ∧
      (MvPolynomial.eval x (sideWithIncrement Carry dataSide y d none) = 0 ↔
        Carry y.gathers d) := by
  unfold sideWithIncrement
  rw [MvPolynomial.C_eq_zero, MvPolynomial.eval_C]
  split_ifs with h <;> simp only [h, one_ne_zero, and_self]

/-- **The side input claims**: the carried claim and the data side claims. -/
theorem sideWithIncrement_zero_iff (y : SlotsPrefixInput logT Γ) (d : O.Data) :
    (∀ i, sideWithIncrement Carry dataSide y d i = 0) ↔
      Carry y.gathers d ∧ ∀ i, dataSide d i = 0 :=
  ⟨fun h => ⟨(sideWithIncrement_none_iff Carry dataSide y d 0).1.mp (h none),
      fun i => h (some i)⟩,
    fun h i => i.casesOn ((sideWithIncrement_none_iff Carry dataSide y d 0).1.mpr h.1) h.2⟩

/-- **The side output claims at the slot point `x`**: the carried claim, passed on, and each
data side polynomial vanishing at `x`. -/
theorem sideWithIncrement_post_iff (y : SlotsPrefixInput logT Γ) (d : O.Data) (x : Fin 17 → F128) :
    (∀ i, MvPolynomial.eval x (sideWithIncrement Carry dataSide y d i) = 0) ↔
      Carry y.gathers d ∧ ∀ i, MvPolynomial.eval x (dataSide d i) = 0 :=
  ⟨fun h => ⟨(sideWithIncrement_none_iff Carry dataSide y d x).2.mp (h none),
      fun i => h (some i)⟩,
    fun h i => i.casesOn ((sideWithIncrement_none_iff Carry dataSide y d x).2.mpr h.1) h.2⟩

/-! ## The three stages -/

variable (adm : ZicclsmAdmitted) (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- The claims after the value bind of the admitted instance's declared families. -/
abbrev ZicclsmValueBindOutput : Type :=
  ValueBindOutput (LaneOuterOutput adm.layout.logT) adm.occupancy

/-- The value bind's claims at the start: the outer claims, with an empty gather sum. -/
def zicclsmBindInputClaims : ClaimsWithGatherSum O (LaneOuterOutput adm.layout.logT) :=
  ClaimsWithGatherSum.start (spartanOuterZicclsmStage adm view bitsOf).Post

/-- The value bind's claims after the declared families. -/
def zicclsmBindOutputClaims : ClaimsWithGatherSum O (ZicclsmValueBindOutput adm) :=
  Zicclsm.valueBindOutputClaims (zicclsmBindInputClaims adm view bitsOf)
    (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
    adm.occupancy

/-- **The claim that the front carries out of the value bind**: the store increment claim of the
declared store family (`Zicclsm.ValueBindDeltaHolds`). -/
def zicclsmStoreIncrementClaim : ZicclsmValueBindOutput adm → O.Data → Prop :=
  Zicclsm.ValueBindDeltaHolds (Zicclsm.storeValueTables adm view bitsOf)

variable (loadCells : (m : ℕ) → FamilyCells O (m + 6) 0 (Zicclsm.loadValueTables adm view bitsOf m))
  (storeCells : (m : ℕ) → FamilyCells O (m + 7) 1 (Zicclsm.storeValueTables adm view bitsOf m))

/-- The gather polynomials after the declared families. -/
def zicclsmFrontPolys : GatherPolys (zicclsmBindOutputClaims adm view bitsOf) :=
  Zicclsm.valueBindPolys _ _ (GatherPolys.start _) loadCells storeCells adm.occupancy

variable (deg : ∀ d i j, (dataSide d i).degreeOf j ≤ 2)

/-- **The front of the `RV64I_Zicclsm` verifier**, the stage whose script is the block
`zicclsmFront` (`zicclsmFront_eq_script`): `spartan.outer`, then the value bind on its output, then
`router.slots` with the gathers `G` built from the cells `loadCells`, `storeCells` and the side
family `sideWithIncrement`, composed with `Stage.seq`. The claims that a stage does not read pass
beside it (`Stage.beside`): beside `spartan.outer` the value identities
`Zicclsm.StraddleValuesHold` and `∀ i, dataSide d i = 0`, beside the value bind
`∀ i, dataSide d i = 0`. The value bind reads the outer output as it is (`id`), and
`router.slots` reads `zicclsmFrontInput v`. From a vanishing mask-2 lane residual, true value
identities and zero data side polynomials (`outerToSlotsZicclsm_pre`), it reduces to the claims
of `router.slots` (`outerToSlotsZicclsm_post`): the folds at the slot point `x`, the data side
polynomials vanishing at `x`, the store increment claim and, with a straddle family, the pending
straddle claims. -/
def outerToSlotsZicclsm :
    Stage O SpartanOuterInput
      (ZicclsmSlotsOutput adm.layout.logT (ZicclsmValueBindOutput adm) adm.occupancy.any) :=
  (((spartanOuterZicclsmStage adm view bitsOf).beside fun d =>
        Zicclsm.StraddleValuesHold (Zicclsm.loadValueTables adm view bitsOf)
          (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy d ∧
          ∀ i, dataSide d i = 0).seq
      ((Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
          (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
          adm.occupancy).beside fun d => ∀ i, dataSide d i = 0) id).seq
    (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg))
    zicclsmFrontInput

/-- **The messages and challenges of the front**: those of `spartan.outer` and the value bind,
then those of `router.slots`, each group closed by the empty output line. -/
abbrev zicclsmFrontSpec : OracleProtocolSpec :=
  ((spartanOuterZicclsmStage adm view bitsOf).spec.append fun _ =>
      (Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
        (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
        adm.occupancy).specThenOutput).append fun _ =>
    (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg)).specThenOutput

/-- **The front of the `RV64I_Zicclsm` verifier as a block**: `spartan.outer` on the empty input,
the value bind on the outer claims `y`, and `router.slots` on the outer point and values and the
value bind's claims `v` (`zicclsmFrontInput v`). The first two lines form one inner block, as in
`outerToSlotsZicclsm`, whose script this is (`zicclsmFront_eq_script`). -/
def zicclsmFront : Interactive.Choreo.OracleScript SpartanOuterInput O
    (ZicclsmSlotsOutput adm.layout.logT (ZicclsmValueBindOutput adm) adm.occupancy.any) O
    (zicclsmFrontSpec dataSide adm view bitsOf loadCells storeCells deg) Unit Unit :=
  protocol
    input x₀
    run v ← protocol
      input x
      run y ← fun _ => (spartanOuterZicclsmStage adm view bitsOf).script x
      run v, oracles o ← fun _ =>
        (Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
        (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
        adm.occupancy).script y
      output v, oracles o
    run z, oracles o ← fun _ => (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg)).script (zicclsmFrontInput v)
    output z, oracles o

/-- **The block is the script of the front**, by definition. -/
theorem zicclsmFront_eq_script :
    zicclsmFront dataSide adm view bitsOf loadCells storeCells deg =
      (outerToSlotsZicclsm dataSide adm view bitsOf loadCells storeCells deg).script :=
  rfl

/-- **The block is three `run` lines**, by definition: the script of `spartan.outer` followed by
that of the value bind at its output, then the script of `router.slots` at the value bind's
output, each group closed by the output line. -/
theorem zicclsmFront_eq_bind (x₀ : SpartanOuterInput) :
    zicclsmFront dataSide adm view bitsOf loadCells storeCells deg x₀ =
      (((spartanOuterZicclsmStage adm view bitsOf).script x₀).bind fun y =>
        ((Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
          (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
          adm.occupancy).script y).bind fun v => outputLine v).bind fun v =>
      ((routerSlotsZicclsmStage adm view bitsOf
        (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
        (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
        (degreeOf_sideWithIncrement_le _ dataSide deg)).script (zicclsmFrontInput v)).bind fun z =>
      outputLine z :=
  rfl

/-- **The input claims of the front**: the lane residual of the mask-2 routed witness vanishes at
every row and cycle, every declared family's value identity holds, and every data side polynomial
is zero. -/
theorem outerToSlotsZicclsm_pre (x : SpartanOuterInput) (d : O.Data) :
    (outerToSlotsZicclsm dataSide adm view bitsOf loadCells storeCells deg).Pre x d ↔
      (∀ i j, Tables.laneResidual Encoding.theta (zicclsmOuterWitness adm view bitsOf d) i j = 0) ∧
        Zicclsm.StraddleValuesHold (Zicclsm.loadValueTables adm view bitsOf)
          (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy d ∧
        ∀ i, dataSide d i = 0 :=
  Iff.rfl

/-- **The output claims of the front** are those of `router.slots`: the folds `f_ρ = Fold_ρ(x)`
at the slot point `x`, each side polynomial vanishing at `x` (so the store increment claim and
the data side polynomials at `x`, `sideWithIncrement_post_iff`) and, with a straddle family, the
pending straddle claims. -/
theorem outerToSlotsZicclsm_post
    (z : ZicclsmSlotsOutput adm.layout.logT (ZicclsmValueBindOutput adm) adm.occupancy.any)
    (d : O.Data) :
    (outerToSlotsZicclsm dataSide adm view bitsOf loadCells storeCells deg).Post z d ↔
      (routerSlotsZicclsmStage adm view bitsOf
        (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
        (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
        (degreeOf_sideWithIncrement_le _ dataSide deg)).Post z d :=
  Iff.rfl

/-- **The error of the front** is `(4t + 61 + valueBindLoss) / |F|`: `(4t + 25) / |F|` for
`spartan.outer`, `valueBindLoss / |F|` for the value bind and `36 / |F|` for `router.slots`. -/
theorem outerToSlotsZicclsm_errBound :
    (outerToSlotsZicclsm dataSide adm view bitsOf loadCells storeCells deg).errBound =
      (4 * adm.layout.logT + 61 + adm.occupancy.valueBindLoss : ℝ≥0∞) / Fintype.card F128 := by
  dsimp only [outerToSlotsZicclsm, Stage.seq, Stage.beside]
  rw [spartanOuterZicclsmStage_errBound, Zicclsm.straddleValueBindStage_errBound,
    routerSlotsZicclsmStage_errBound, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  congr 1
  ring

/-- **The seam from `spartan.outer` to the value bind**: the value bind's input claims are the
outer claims, with an empty gather sum, and the value identities of the declared families. -/
theorem zicclsmFront_valueBind_pre (y : LaneOuterOutput adm.layout.logT) (d : O.Data) :
    (Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
        (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
        adm.occupancy).Pre y d ↔
      (spartanOuterZicclsmStage adm view bitsOf).Post y d ∧
        Zicclsm.StraddleValuesHold (Zicclsm.loadValueTables adm view bitsOf)
          (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy d := by
  rw [Zicclsm.straddleValueBindStage_pre]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨rfl, h.1⟩, h.2⟩⟩

/-- **The seam from the value bind to `router.slots`**: the value bind's claims and the zero data
side claims are the input claims of `router.slots` at `zicclsmFrontInput v`. The outer values
are its value claim; the summed gather claim is its gathers' input claim by the construction of
the gathers (`GatherPolys.holds_iff`), or, with no family, the empty gather sum
(`Zicclsm.valueBindOutputClaims_start_claimed`); the store increment claim and the data side claims
are its side claims (`sideWithIncrement_zero_iff`). -/
theorem zicclsmFront_slots_pre (v : ZicclsmValueBindOutput adm) (d : O.Data) :
    (Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
        (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
        adm.occupancy).Post v d ∧ (∀ i, dataSide d i = 0) ↔
      (routerSlotsZicclsmStage adm view bitsOf
        (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
        (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
        (degreeOf_sideWithIncrement_le _ dataSide deg)).Pre (zicclsmFrontInput v) d := by
  rw [Zicclsm.straddleValueBindStage_post]
  unfold routerSlotsZicclsmStage
  cases h : adm.occupancy.any
  · dsimp only [zicclsmSlotsForm, routerSlotsOrdinaryStage, Stage.seq, slotsPrefixDraw,
      drawStage]
    rw [sideWithIncrement_zero_iff, Zicclsm.valueBindOutputClaims_holds_iff]
    obtain ⟨hl, hs⟩ := adm.records_eq_none_of_any_eq_false h
    exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h =>
      ⟨⟨Zicclsm.valueBindOutputClaims_start_claimed _ _ _ hl hs v d, h.1, h.2.1⟩, h.2.2⟩⟩
  · dsimp only [zicclsmSlotsForm, prefixRouterSlotsSideStage, Stage.seq, slotsPrefixDraw,
      drawStage]
    rw [sideWithIncrement_zero_iff, ZicclsmSlotGathers.toSlotsGathers_holds, GatherPolys.holds_iff,
      Zicclsm.valueBindOutputClaims_holds_iff]
    exact ⟨fun h => ⟨h.1.2.1, h.1.1, h.1.2.2, h.2⟩,
      fun h => ⟨⟨h.2.1, h.1, h.2.2.1⟩, h.2.2.2⟩⟩

/-- **The front of the `RV64I_Zicclsm` verifier is certified**, with the error `(4t + 61 +
valueBindLoss) / |F|` (`outerToSlotsZicclsm_errBound`), for every occupancy, all cell maps
`loadCells` and `storeCells` of the field tables and every data side family `dataSide`, given `deg`
(each polynomial of `dataSide` has degree at most two in each variable) and no other premise. The
seams are exact (`zicclsmFront_valueBind_pre`, `zicclsmFront_slots_pre`). -/
theorem outerToSlotsZicclsm_cert :
    (outerToSlotsZicclsm dataSide adm view bitsOf loadCells storeCells deg).Cert := by
  refine Stage.Cert.seq (Stage.Cert.seq ((spartanOuterZicclsmStage_cert adm view bitsOf).beside _)
    ((Zicclsm.straddleValueBindStage_cert _ _ _ _).beside _) fun y d => ?_)
    (routerSlotsZicclsmStage_cert adm view bitsOf _ _ _)
    fun v d => zicclsmFront_slots_pre dataSide adm view bitsOf loadCells storeCells deg v d
  have h := zicclsmFront_valueBind_pre adm view bitsOf y d
  exact ⟨fun o => ⟨h.mpr ⟨o.1, o.2.1⟩, o.2.2⟩,
    fun v => ⟨(h.mp v.1).1, (h.mp v.1).2, v.2⟩⟩

/-! ## The verifier's checks -/

/-- **A transcript of the front**, in transcript order: that of `spartan.outer` (the point `τ`,
the coefficient `β`, the rounds and the sent values `az`, `bz`, `cz`), that of the value bind
(each declared family's point, fields and coefficients, `load` and `store`) and a transcript
`trSlots` of `router.slots`, whose shape depends on whether a straddle family is declared
(`eval_routerSlotsZicclsm`). -/
def zicclsmFrontTranscript (τ : Fin (6 + adm.layout.logT) → F128) (β : Unit → F128)
    (rounds : OracleTranscript
      (laneOuterBatch adm.layout.logT (zicclsmOuterWitness adm view bitsOf)).roundsSpec)
    (sent : SpartanOuterValues)
    (load : Zicclsm.IfDeclared (fun m => Zicclsm.ValueDraws (m + 6) 0) adm.occupancy.load)
    (store : Zicclsm.IfDeclared (fun m => Zicclsm.ValueDraws (m + 7) 1) adm.occupancy.store)
    (trSlots : OracleTranscript (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg)).spec) :
    OracleTranscript (zicclsmFrontSpec dataSide adm view bitsOf loadCells storeCells deg) :=
  Stage.seqTranscript (((spartanOuterZicclsmStage adm view bitsOf).beside fun d =>
        Zicclsm.StraddleValuesHold (Zicclsm.loadValueTables adm view bitsOf)
          (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy d ∧
          ∀ i, dataSide d i = 0).seq
      ((Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
          (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
          adm.occupancy).beside fun d => ∀ i, dataSide d i = 0) id)
    (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg)) (input := zicclsmFrontInput)
    (Stage.seqTranscript ((spartanOuterZicclsmStage adm view bitsOf).beside fun d =>
        Zicclsm.StraddleValuesHold (Zicclsm.loadValueTables adm view bitsOf)
          (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy d ∧
          ∀ i, dataSide d i = 0)
      ((Zicclsm.straddleValueBindStage (zicclsmBindInputClaims adm view bitsOf)
          (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
          adm.occupancy).beside fun d => ∀ i, dataSide d i = 0) (input := id)
      (laneOuterTranscript adm.layout.logT (zicclsmOuterWitness adm view bitsOf) τ β rounds sent)
      (Zicclsm.straddleValueBindTranscript (zicclsmBindInputClaims adm view bitsOf)
        (Zicclsm.loadValueTables adm view bitsOf) (Zicclsm.storeValueTables adm view bitsOf)
        adm.occupancy load store))
    trSlots

/-- **The verifier's checks of the front**, in transcript order, on the transcript of
`zicclsmFrontTranscript`:

* `spartan.outer`: the round checks of the `6 + t` rounds decoded from the claim `0`, which give
  the point `r = (ρ₁, r₁)` and the value `v'`, then the terminal check
  `v' = β · eq(τ, r) · (az · bz + cz)` on the sent values (`eval_laneOuter`);
* the value bind: for each declared family, loads first, the check `∑_i v_i = 0` on its sent
  fields (`Zicclsm.straddleValueBindChecks`, `Zicclsm.eval_straddleValueBind`);
* `router.slots`: its checks on the outer point `(ρ₁, r₁)`, the sent values and the value bind's
  output `v`, which `eval_routerSlotsZicclsm` writes out in both forms: the round checks from
  `β_0 (c_A az + c_B bz + cz + θ⁴ eq(ρ₁, 1))`, plus `α v_G` with a family, and the terminal check
  `v' = β_0 ∑_ρ W_ρ(x) f_ρ`.

The front outputs the output of `router.slots` and keeps the committed data. -/
theorem eval_zicclsmFront (x : SpartanOuterInput) (d : O.Data)
    (τ : Fin (6 + adm.layout.logT) → F128) (β : Unit → F128)
    (rounds : OracleTranscript
      (laneOuterBatch adm.layout.logT (zicclsmOuterWitness adm view bitsOf)).roundsSpec)
    (sent : SpartanOuterValues)
    (load : Zicclsm.IfDeclared (fun m => Zicclsm.ValueDraws (m + 6) 0) adm.occupancy.load)
    (store : Zicclsm.IfDeclared (fun m => Zicclsm.ValueDraws (m + 7) 1) adm.occupancy.store)
    (trSlots : OracleTranscript (routerSlotsZicclsmStage adm view bitsOf
      (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
      (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
      (degreeOf_sideWithIncrement_le _ dataSide deg)).spec) :
    (zicclsmFront dataSide adm view bitsOf loadCells storeCells deg x).eval d
        (zicclsmFrontTranscript dataSide adm view bitsOf loadCells storeCells deg τ β rounds sent
          load store trSlots) =
      let B := laneOuterBatch adm.layout.logT (zicclsmOuterWitness adm view bitsOf)
      let tr := B.decode 0 rounds
      let r := B.point tr
      let y : LaneOuterOutput adm.layout.logT :=
        ⟨fun i => r (Fin.castAdd adm.layout.logT i), fun i => r (Fin.natAdd 6 i), sent⟩
      let v : ZicclsmValueBindOutput adm := ⟨y, load, store⟩
      let slots := ((routerSlotsZicclsmStage adm view bitsOf
        (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
        (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
        (degreeOf_sideWithIncrement_le _ dataSide deg)).script (zicclsmFrontInput v)).eval d trSlots
      ((B.roundChecks 0 tr ++
            [⟨"terminal", decide (B.finalValue 0 tr =
              β () * (eq τ r * (sent.az * sent.bz + sent.cz)))⟩]) ++
          Zicclsm.straddleValueBindChecks adm.occupancy load store ++ slots.1,
        slots.2.1, d) := by
  have outer : ((spartanOuterZicclsmStage adm view bitsOf).script x).eval d
      (laneOuterTranscript adm.layout.logT (zicclsmOuterWitness adm view bitsOf) τ β rounds sent) =
      _ := eval_laneOuter adm.layout.logT (zicclsmOuterWitness adm view bitsOf) x d τ β rounds sent
  have bind (y : LaneOuterOutput adm.layout.logT) := Zicclsm.eval_straddleValueBind
    (zicclsmBindInputClaims adm view bitsOf) (Zicclsm.loadValueTables adm view bitsOf)
    (Zicclsm.storeValueTables adm view bitsOf) adm.occupancy y d load store
  have keeps := (routerSlotsZicclsmStage_cert adm view bitsOf
    (zicclsmFrontPolys adm view bitsOf loadCells storeCells).slotGathers
    (sideWithIncrement (zicclsmStoreIncrementClaim adm view bitsOf) dataSide)
    (degreeOf_sideWithIncrement_le _ dataSide deg)).keeps
  rw [zicclsmFront_eq_script]
  dsimp only [outerToSlotsZicclsm, zicclsmFrontTranscript]
  refine (Stage.eval_seq _ _ _ _ _ _ _).trans ?_
  dsimp only
  erw [Stage.eval_seq]
  dsimp only [Stage.beside]
  erw [outer]
  dsimp only
  erw [bind]
  dsimp only
  exact Prod.ext rfl (Prod.ext rfl (keeps _ _ _))

end BinaryJoltQed.Piop.Stages
