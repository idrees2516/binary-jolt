import BinaryJoltQed.Piop.Stages.TableEval
import BinaryJoltQed.Piop.WitnessOracle
import BinaryJoltQed.Protocol.Routes
import BinaryJoltQed.Protocol.Constraints.Encoding

/-!
# Spartan's outer Sum-check `spartan.outer` as a draw and a batch

`spartan.outer` is the paper's constraint sum-check and the first stage of the RV64I verifier. Each
cycle `j < T = 2^t` has 64 lane rows `i`, and the lane relation asks that the residual of each row
vanish: `A[i, j] · B′[i, j] + C″[i, j] = 0`, where `A`, `B′`, `C″` are the lane factors of the
routed witness (`Tables.laneA`, `Tables.laneB`, `Tables.laneC`), and `θ = X`, the class of the
polynomial variable in `F`, is the element by which lane rows combine their blocks
(`Encoding.theta`). The stage reduces this zero-check to three evaluation claims at one point
`(ρ₁, r₁)` with `ρ₁ ∈ F⁶` and `r₁ ∈ Fᵗ`, `A(ρ₁, r₁) = az`, `B′(ρ₁, r₁) = bz` and
`C″(ρ₁, r₁) = cz`, which `router.slots` consumes; `router.cycles` also reads `r₁`.
`reduce.cycles` reads none of them: its points are `r₃`, `r₄` and `r₅` of the later stages
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:175-186`). The values
`az`, `bz`, `cz` are the paper's `v_A`, `v_B`, `v_C`. A table written at a field point stands for
its multilinear extension there (`twoPartValue`), row part first. For a point `v`, `v_{a..b}` is
its coordinates `a` to `b`, and `v_{a..}` its coordinates from `a` on. The relation that the
Sum-check proves, the Sum-check claim, is, for the drawn point `τ ∈ F^{6+t}`,

`0 = ∑_{y ∈ {0,1}^{6+t}} eq(τ, y) · (A(y) · B′(y) + C″(y))`,

the paper's `0 = ∑_{i < 64, j < T} eq(τ, (i, j)) (A[i, j] B′[i, j] + C″[i, j])`.

The block `spartanOuter` is two stages in sequence:

```
protocol
  input x
  run drawn ← fun _ => (outerDraw admitted bitsOf).script x
  run y, oracles o ← fun _ => (outerBatch admitted bitsOf).stage.script drawn
  output y, oracles o
```

* `x` is the empty input claims (`SpartanOuterInput`): the stage reads no earlier claim, and its
  input claim is the zero-check on the committed data `o`. The stage passes `o` on unchanged.
* The first `run` is the draw `outerDraw`: the verifier draws `τ ∈ F^{6+t}`, row coordinates
  first, and `drawn` holds it beside `x`. It turns the zero-check into the Sum-check claim that
  the sum above is `0` (`OuterSumcheckClaim`).
* The second `run` is the batch `outerBatch` with one member on all `6 + t` rounds, of degree
  three: it draws the coefficient `β`, runs the rounds from the claim `β · 0 = 0` to the point
  `r` and the final value `v'`, reads `az`, `bz`, `cz`, and checks
  `v' = β · eq(τ, r) · (az · bz + cz)`.
* The output `y` is `ρ₁ = r_{0..5}`, `r₁ = r_{6..5+t}` and the three values
  (`SpartanOuterOutput`); its claims say that the values are `A`, `B′`, `C″` at `(ρ₁, r₁)`.

## Main definitions

* `SpartanOuterInput`, `SpartanOuterValues`, `SpartanOuterOutput`: the input claims, the sent
  values and the output claims.
* `outerLaneWitness`, `outerFactorA`, `outerFactorB`, `outerFactorC`, `outerResidual`: the routed
  witness, the three lane factors and the lane residual `A B′ + C″`.
* `OuterResidualVanishes`, `OuterSumcheckClaim`, `outerTrueValues`: the input zero-check, the
  Sum-check claim after the draw of `τ`, and the true values of the output claims.
* `outerEqTable`, `outerSummand`: the table `eq(τ, ·)` and the member's polynomial
  `eq(τ, ·) (A B′ + C″)` of degree three in each variable.
* `outerDraw`, `outerBatch`: the draw of `τ` and the batch.
* `spartanOuterStage`, `spartanOuter`, `outerTranscript`: the stage, its block and its transcript.

## Main statements

* `spartanOuterStage_pre`, `spartanOuterStage_post`: the stage's input and output claims.
* `spartanOuterStage_errBound`: the stage's error is `(4t + 25) / |F|`.
* `spartanOuter_eq_script`, `spartanOuter_eq_bind`: the block is the script of the stage and the
  draw followed by the batch, by `rfl`.
* `eval_spartanOuter`: the verifier's checks on a full transcript, in Rust order.

`Spartan/OuterCert.lean` certifies the stage (`spartanOuterStage_cert`).

## Implementation notes

Rust draws `τ` in the grinding phase of the outer point (`PhaseSite::F2`): it reads a grinding nonce
and checks it before it draws `τ`
(`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer`, line 75;
`crates/binary-jolt-verifier/src/grinding/vector/stream.rs::phase`, lines 64-75). It also reads a
grinding nonce with each round message and checks it before the round challenge
(`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_window`, lines 165-187). This
model omits these grinding nonces. No prover message falls between `τ` and `β`: the nonce of `τ`
comes before `τ`, and the round nonces come after `β`
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 726 and 735). The batch's claim
is `0` because the member's input expression is zero
(`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::SpartanOuterSymbolic::input_expression`,
lines 66-68), and the batch reads an empty input wire
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 706-708). Rust hosts three groups
of members in the tail rounds of this batch, after the lane member: the sparse members, the
auxiliary member and one product member per product family with records
(`crates/binary-jolt-verifier/src/verifier/outer.rs::OuterShape`, lines 39-46). The sparse and
auxiliary members come from the integer front, which exists only for a configuration with M or
Xbigint. The commitment stream builds the integer front
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:126-152`) and passes it to
`outer_stream` (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:186`). RV64I has no
integer front and no family records, so the batch has the lane member alone, here the single element
of `Unit`. Rust appends `az`, `bz`, `cz` to the transcript after the terminal check
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, line 799); no challenge falls between
the two, so the order changes no challenge. The weight table `eq(τ, (i, j))` (`outerEqTable`) is one
table on two parts, `eq(τ_{0..5}, i) · eq(τ_{6..}, j)`, so that the member is a sum of products of
two-part tables (`twoPartProd`). The verifier's term `eq(τ, r)` over `6 + t` coordinates splits the
same way (`eq_castAdd_mul_natAdd`, `Spartan/OuterCert.lean`).

Every table and stage here takes the public rows and the lane route tensor of the configuration
as two last arguments, which default to RV64I's (`outerLaneWitness`). The RV64IM stage passes
the rows of its configured encoding and the RV64IM routes, whose `Variant` selectors differ.

The derivation of the machine constraints from the vanishing residual is outside this stage: it
needs the routing facts of the protocol model and lives with the RV64I statement.

## References

* `sections/04_piop.tex`, section "Per-cycle constraints" (`sec:piop-constraints`), paragraph
  "The constraint sum-check", and `fig:piop` (`sections/figures/piop_flow.tex`).
* `crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` (lines 69-86), the
  draw of `τ`; `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810), the
  batch.
* `crates/binary-jolt-verifier/src/stages/spartan/lane/spartan_outer.rs::expected_output`
  (line 118) with `derive_output_term` (line 133), and
  `crates/binary-jolt-verifier/src/claims/spartan_outer.rs::SpartanOuterSymbolic::output_expression`
  (line 69), the member's term `eq(τ, r) (az bz + cz)`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {admitted : Admitted}

/-! ## The lane tables -/

/-- **The routed witness**: the 448 columns of Rust's one-lane relation at cycle `j`, routed from
the witness table and the public rows `rows` by the lane route tensor `route`; column `c` at
cycle `j` is written `Z[c, j]`. Both depend on the configuration: Rust puts the configuration's
variant positions into the selectors of the `Variant` router
(`crates/binary-jolt-verifier/src/public/routes/template.rs:311-345`), and the public rows are
the program's rows in the configured encoding. They default to those of RV64I, the admitted
rows and `Routes.laneRoute`; every statement that omits them is about RV64I. The columns form
seven blocks of 64.
Blocks 1 to 6 hold the six words `A`, `B`, `C`, `RdResidual`, `RamResidual` and `NextPCResidual`.
In block 0, column 0 holds `LessThan`, columns 1 to 11 the eleven control bits and column 12
`KeyBit`. These `6 · 64 + 13 = 397` columns hold the paper's routed bits `V`. Columns 13 to 63
enter no lane row.
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 459-474);
`crates/binary-jolt-arith/src/words.rs::column` (lines 269-273) -/
def outerLaneWitness (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    Fin 448 → Fin (2 ^ admitted.logT) → F128 :=
  Tables.routedWitness admitted.widths (fieldTable bits) rows route

/-- **The lane factor** `A[i, j]` (Rust `Az`): column `i` of block 1, `Z[64 + i, j]`, the word `A`
(`Tables.laneA`). -/
def outerFactorA (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128 :=
  Tables.laneA (outerLaneWitness bits rows route)

/-- **The lane factor** `B′[i, j]` (Rust `Bz`): column `i` of block 2 plus the key bit on row 0,
`B′[i, j] = Z[128 + i, j] + θ⁴ · [i = 0] · KeyBit[j]` with `KeyBit[j] = Z[12, j]` and `θ = X`
(`Tables.laneB`). -/
def outerFactorB (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128 :=
  Tables.laneB Encoding.theta (outerLaneWitness bits rows route)

/-- **The lane factor** `C″[i, j]` (Rust `Cz`): blocks 3 to 6 and columns 0 to 11 of block 0,
combined by powers of `θ = X`,
`C″[i, j] = Z[192 + i, j] + θ · Z[256 + i, j] + θ² · Z[320 + i, j] + θ³ · Z[384 + i, j]
  + θ⁴ · σ[i, j]`,
where `σ[i, j] = Z[i, j]` for `i < 12` (`LessThan` and the eleven control bits) and `0` otherwise
(`Tables.laneC`, `Tables.laneSmallC`). -/
def outerFactorC (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128 :=
  Tables.laneC Encoding.theta (outerLaneWitness bits rows route)

/-- **The lane residual** `A[i, j] B′[i, j] + C″[i, j]` of row `i` at cycle `j`. -/
def outerResidual (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128 :=
  fun i j => outerFactorA bits rows route i j * outerFactorB bits rows route i j +
    outerFactorC bits rows route i j

/-- The residual is the protocol's lane residual of the routed witness. -/
theorem outerResidual_eq_laneResidual (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    outerResidual bits rows route =
      Tables.laneResidual Encoding.theta (outerLaneWitness bits rows route) :=
  rfl

/-! ## The claims -/

/-- **The input claims of `spartan.outer`**: none. The stage is the first of the verifier and
reads no earlier claim; Rust's `SpartanOuterInputClaims` is empty. Its input claim is a fact of
the committed data alone, `OuterResidualVanishes`.
`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::SpartanOuterInputClaims` (line 15) -/
structure SpartanOuterInput

/-- **The three values that `spartan.outer` sends**, in wire order.
`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::SpartanOuterOutputClaims`
(lines 31-38) -/
@[ext]
structure SpartanOuterValues where
  /-- `az`, the paper's `v_A`: the claimed value of `A(ρ₁, r₁)`. -/
  az : F128
  /-- `bz`, the paper's `v_B`: the claimed value of `B′(ρ₁, r₁)`. -/
  bz : F128
  /-- `cz`, the paper's `v_C`: the claimed value of `C″(ρ₁, r₁)`. -/
  cz : F128

variable (admitted) in
/-- **The output claims of `spartan.outer`**: the point `(ρ₁, r₁)` and the sent values, which
claim the lane factors there. `router.slots` reads the values at `(ρ₁, r₁)`, and `router.cycles`
reads `r₁`; `reduce.cycles` does not (it reads `r₃`, `r₄` and `r₅`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:175-186`).
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::Output` (lines 18-26) and its
`rho_1` and `r_1` (lines 34-55);
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::slot_batch` (lines 123-143) -/
structure SpartanOuterOutput where
  /-- `ρ₁`, the six row coordinates of the batch point, low first. -/
  ρ₁ : Fin 6 → F128
  /-- `r₁`, the `t` cycle coordinates after the row coordinates, low first. -/
  r₁ : Fin admitted.logT → F128
  /-- The sent values `az`, `bz`, `cz`. -/
  values : SpartanOuterValues

/-- **The input claim**: the lane residual vanishes at every row and cycle,
`A[i, j] B′[i, j] + C″[i, j] = 0` for `i < 64` and `j < T`. -/
def OuterResidualVanishes (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) : Prop :=
  ∀ i j, outerResidual bits rows route i j = 0

/-- **The Sum-check claim after the draw of `τ`**: the residual read at `τ` is zero,
`∑_{i,j} eq(τ_{0..5}, i) eq(τ_{6..}, j) (A B′ + C″)[i, j] = 0`, the sum of the module docstring. -/
def OuterSumcheckClaim (τ : Fin (6 + admitted.logT) → F128) (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) : Prop :=
  twoPartValue (fun i => τ (Fin.castAdd admitted.logT i)) (fun i => τ (Fin.natAdd 6 i))
    (outerResidual bits rows route) = 0

/-- **The true values** of the output claims at `(ρ, r)`: `A(ρ, r)`, `B′(ρ, r)` and `C″(ρ, r)`.
They are what the honest prover sends. -/
def outerTrueValues (bits : BitTable admitted) (ρ : Fin 6 → F128) (r : Fin admitted.logT → F128)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    SpartanOuterValues :=
  ⟨twoPartValue ρ r (outerFactorA bits rows route),
    twoPartValue ρ r (outerFactorB bits rows route),
    twoPartValue ρ r (outerFactorC bits rows route)⟩

/-! ## The member -/

/-- **The weight table** `eq(τ, (i, j)) = eq(τ_{0..5}, i) · eq(τ_{6..}, j)` on the rows and the
cycles. -/
def outerEqTable (τ : Fin (6 + admitted.logT) → F128) :
    Fin (2 ^ 6) → Fin (2 ^ admitted.logT) → F128 :=
  fun i j => eq (fun k => τ (Fin.castAdd admitted.logT k)) (Protocol.bits i) *
    eq (fun k => τ (Fin.natAdd 6 k)) (Protocol.bits j)

/-- **The polynomial of the member** in the `6 + t` row and cycle variables:
`eq(τ, ·) A B′ + eq(τ, ·) C″`, a sum of products of multilinear extensions, of degree at most
three in each variable. It is what the prover runs the rounds on: away from the cube it differs
from the extension of the residual. -/
def outerSummand (τ : Fin (6 + admitted.logT) → F128) (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
    (route : Tables.RouteTensor :=
      Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat) :
    MvPolynomial (Fin (6 + admitted.logT)) F128 :=
  twoPartProd [outerEqTable τ, outerFactorA bits rows route, outerFactorB bits rows route] +
    twoPartProd [outerEqTable τ, outerFactorC bits rows route]

/-! ## The draw and the batch -/

variable (admitted)
variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
  (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub)
  (route : Tables.RouteTensor :=
    Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat)

/-- **The draw of `τ`**, from the input zero-check `OuterResidualVanishes` to the Sum-check claim
`OuterSumcheckClaim`. In this model the prover sends nothing and the verifier checks nothing:
Rust's grinding nonce of the `τ` phase, which the verifier reads and checks before it draws `τ`
(`crates/binary-jolt-verifier/src/grinding/vector/stream.rs::phase`, lines 64-75), is omitted.
From a residual that does not vanish, the draw makes its reading at `τ` zero with probability at
most `(6 + t) / |F|` (`prob_mleAt_eq_zero_le`).
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer` (lines 69-86) -/
def outerDraw : Stage O SpartanOuterInput
    (WithValue SpartanOuterInput (Fin (6 + admitted.logT) → F128)) :=
  drawStage (Fin (6 + admitted.logT) → F128)
    (fun _ d => OuterResidualVanishes (bitsOf d) rows route)
    (fun x d => OuterSumcheckClaim x.value (bitsOf d) rows route)
    (((6 + admitted.logT : ℕ) : ℝ≥0∞) / Fintype.card F128)

/-- **The outer batch**, over the `6 + t` rounds of degree three, with one member on all rounds,
from the Sum-check claim `OuterSumcheckClaim` (field `Pre`). The member's claim is `0`, its
polynomial is `outerSummand`, and its term is `eq(τ, r) (az bz + cz)`, the verifier computing
`eq(τ, r)` itself. The honest prover sends `outerTrueValues` at `(ρ₁, r₁)`, and the output
claims say that the sent values are those values.
`crates/binary-jolt-verifier/src/stages/spartan/lane/mod.rs::SpartanLaneBatchSumchecks`
(lines 13-18); the term is
`crates/binary-jolt-verifier/src/stages/spartan/lane/spartan_outer.rs::expected_output`
(line 118) with `derive_output_term` (line 133) -/
def outerBatch : Batch O (WithValue SpartanOuterInput (Fin (6 + admitted.logT) → F128))
    (SpartanOuterOutput admitted) where
  Member := Unit
  rounds := 6 + admitted.logT
  window _ := .full
  degree _ := 3
  degree_pos _ := by omega
  deferred := none
  Points := Fin (6 + admitted.logT) → F128
  SentOut := SpartanOuterValues
  points _ r := r
  claim _ _ := 0
  term x r v _ := eq x.value r * (v.az * v.bz + v.cz)
  makeOutput _ r _ v _ :=
    ⟨fun i => r (Fin.castAdd admitted.logT i), fun i => r (Fin.natAdd 6 i), v⟩
  summand x d _ := outerSummand x.value (bitsOf d) rows route
  honestSent _ r d :=
    outerTrueValues (bitsOf d) (fun i => r (Fin.castAdd admitted.logT i))
      (fun i => r (Fin.natAdd 6 i)) rows route
  Pre x d := OuterSumcheckClaim x.value (bitsOf d) rows route
  Post y d := y.values = outerTrueValues (bitsOf d) y.ρ₁ y.r₁ rows route

/-! ## The stage and its block -/

/-- **`spartan.outer`**, from the input claim that the lane residual vanishes
(`OuterResidualVanishes`) to the claims that the sent values are `A`, `B′`, `C″` at `(ρ₁, r₁)`.
With `n = 6 + t`:

1. The verifier draws `τ ∈ Fⁿ`, row coordinates first (`outerDraw`). (Rust first reads and
   checks a grinding nonce, which this model omits.)
2. It draws the batching coefficient `β`.
3. The `n` rounds of degree three run from the claim `β · 0 = 0`. In round `i` the prover sends
   `gᵢ`, of degree at most three, without its coefficient of `X` (Rust also reads and checks a
   grinding nonce, which this model omits); the verifier recovers that
   coefficient from `gᵢ(0) + gᵢ(1) = targetᵢ`, draws `rᵢ` and sets `targetᵢ₊₁ = gᵢ(rᵢ)`. The
   challenges are the point `r` and the last target is the final value `v'`.
4. The prover sends `az`, `bz`, `cz`.
5. The verifier checks `v' = β · eq(τ, r) · (az · bz + cz)`.
6. It outputs `ρ₁ = r_{0..5}`, `r₁ = r_{6..n−1}` and the three values.

`spartanOuterStage_pre` and `spartanOuterStage_post` state the input and output claims; the error
is `spartanOuterStage_errBound`. -/
def spartanOuterStage : Stage O SpartanOuterInput (SpartanOuterOutput admitted) :=
  (outerDraw admitted bitsOf rows route).seq (outerBatch admitted bitsOf rows route).stage id

/-- **The input claim of `spartan.outer`**: `A[i, j] B′[i, j] + C″[i, j] = 0` at every row `i` and
cycle `j`. -/
theorem spartanOuterStage_pre (x : SpartanOuterInput) (d : O.Data) :
    (spartanOuterStage admitted bitsOf rows route).Pre x d ↔
      OuterResidualVanishes (bitsOf d) rows route :=
  Iff.rfl

/-- **The output claims of `spartan.outer`**: `az = A(ρ₁, r₁)`, `bz = B′(ρ₁, r₁)` and
`cz = C″(ρ₁, r₁)`. -/
theorem spartanOuterStage_post (y : SpartanOuterOutput admitted) (d : O.Data) :
    (spartanOuterStage admitted bitsOf rows route).Post y d ↔
      y.values = outerTrueValues (bitsOf d) y.ρ₁ y.r₁ rows route :=
  Iff.rfl

/-- **The error of `spartan.outer`** is `(4t + 25) / |F|`: `(6 + t) / |F|` at `τ`, `1 / |F|` at
`β` and `3 / |F|` at each of the `6 + t` rounds of degree three. -/
theorem spartanOuterStage_errBound :
    (spartanOuterStage admitted bitsOf rows route).errBound =
    (4 * admitted.logT + 25 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (outerBatch admitted bitsOf rows route).degree j = 3 := rfl
  have rounds : (outerBatch admitted bitsOf rows route).rounds = 6 + admitted.logT := rfl
  simp only [spartanOuterStage, Stage.seq, outerDraw, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of `spartan.outer`**: the draw of `τ`, then the batch. -/
def spartanOuter : Choreo.OracleScript SpartanOuterInput O (SpartanOuterOutput admitted) O
    (spartanOuterStage admitted bitsOf rows route).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (outerDraw admitted bitsOf rows route).script x
    run y, oracles o ← fun _ => (outerBatch admitted bitsOf rows route).stage.script drawn
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem spartanOuter_eq_script :
    spartanOuter admitted bitsOf rows route =
      (spartanOuterStage admitted bitsOf rows route).script :=
  rfl

/-- **The block is the draw followed by the batch**, by definition. -/
theorem spartanOuter_eq_bind (x : SpartanOuterInput) :
    spartanOuter admitted bitsOf rows route x =
      ((outerDraw admitted bitsOf rows route).script x).bind fun drawn =>
        ((outerBatch admitted bitsOf rows route).stage.script drawn).bind fun y => outputLine y :=
  rfl

/-- **The transcript of `spartan.outer`**, in transcript order: the point `τ`, the batching
coefficient `β`, the rounds and the sent values. -/
def outerTranscript (τ : Fin (6 + admitted.logT) → F128) (β : Unit → F128)
    (rounds : OracleTranscript (outerBatch admitted bitsOf rows route).roundsSpec)
    (sent : SpartanOuterValues) :
    OracleTranscript (spartanOuterStage admitted bitsOf rows route).spec :=
  (outerDraw admitted bitsOf rows route).seqTranscript (input := id)
    (outerBatch admitted bitsOf rows route).stage
    ⟨τ, ⟨⟩⟩ ((outerBatch admitted bitsOf rows route).transcript β rounds sent)

/-- **The verifier's checks**, in Rust order (steps 1-6 of `spartanOuterStage`). On the draws `τ`
and `β`, the rounds and the sent values, the verifier makes the round checks of the decoded
rounds from the claim `0`, which give the point `r` and the final value `v'`, then the terminal
check `v' = β · eq(τ, r) · (az · bz + cz)`, and outputs `(ρ₁, r₁)` with the sent values. The
round checks pass on every transcript (`roundChecks_decodeRounds`), so the terminal check is the
test.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 723-799) -/
theorem eval_spartanOuter (x : SpartanOuterInput) (d : O.Data) (τ : Fin (6 + admitted.logT) → F128)
    (β : Unit → F128)
    (rounds : OracleTranscript (outerBatch admitted bitsOf rows route).roundsSpec)
    (sent : SpartanOuterValues) :
    (spartanOuter admitted bitsOf rows route x).eval d
        (outerTranscript admitted bitsOf rows route τ β rounds sent) =
      let B := outerBatch admitted bitsOf rows route
      let tr := B.decode 0 rounds
      let r := B.point tr
      let v' := B.finalValue 0 tr
      let ρ₁ := fun i => r (Fin.castAdd admitted.logT i)
      let r₁ := fun i => r (Fin.natAdd 6 i)
      (B.roundChecks 0 tr ++
          [⟨"terminal", decide (v' = β () * (eq τ r * (sent.az * sent.bz + sent.cz)))⟩],
        ⟨ρ₁, r₁, sent⟩, d) := by
  have claim (y m) : (outerBatch admitted bitsOf rows route).claim y m = 0 := rfl
  have window (m) : (outerBatch admitted bitsOf rows route).window m = MemberWindow.full := rfl
  have sum (f : (outerBatch admitted bitsOf rows route).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  rw [spartanOuter_eq_script admitted bitsOf rows route]
  dsimp -zeta only [spartanOuterStage, outerDraw, outerTranscript]
  refine (eval_drawStage_seq (outerBatch admitted bitsOf rows route) _ x d τ β rounds
    sent).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    claim, window, MemberWindow.idleScale_full, sum, mul_zero, mul_one,
    show (outerBatch admitted bitsOf rows route).deferred = none from rfl, reduceCtorEq,
    ite_false, ne_eq, not_true_eq_false, false_or, Option.map_none]
  rfl

end BinaryJoltQed.Piop.Stages
