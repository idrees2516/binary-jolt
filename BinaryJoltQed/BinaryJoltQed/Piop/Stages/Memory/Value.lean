import BinaryJoltQed.Piop.Stages.Memory.Read

/-!
# The value evaluation `memory.value` as a draw and a batch

`memory.value` proves the value claims that `memory.read` leaves at the cycle point `r₄`,
the bit point `p` and the RAM address `a_ram`, whose last five coordinates are the register
address `a_reg`: `RegistersVal(a_reg, p, r₄)`, the protected `RamVal(a_ram, p, r₄)` and
`RamFinal(a_ram, p)`. With `ℓ(j) = lt(j, r₄)`, the initial memory `ι = M̃₀(a_ram, p)` and the
protection weight `w = γ_p C̃(a_ram)`, where `C` is the indicator of the protected words
(`Tables.protectedMask`) and `γ_p` is the protection draw of `memory.read`, the claims are true
when its identities hold, sums over the cycles `j ∈ {0,1}ᵗ` (`valueInputLanguage`):

* `RegistersVal = ∑_j ℓ(j) RdWa(a_reg, j) (1 + Store(j)) Inc(p, j)`;
* `RamVal + ι = ∑_j (ℓ(j) RamRa(a_ram, j) Store(j) Inc(p, j) + w eq(r₄, j) Store(j) Inc(p, j))`;
* `RamFinal + ι = ∑_j RamRa(a_ram, j) Store(j) Inc(p, j)`.

The stage reduces them to claims at a fresh cycle point `r₅`: the sent values are
`RdWa(a_reg, r₅)`, `Store(r₅)`, `Inc(p, r₅)` and `RamRa(a_ram, r₅)` (`valueOutputLanguage`).
This file covers RV64I with no continuation (so no register snapshots, and Rust's register
coefficients are `(1, 0)`), no private advice genesis in the RAM claims, no pair writes
(`rd_reflected`, `inc_hi`) and no port write tables (`port_wa` is empty). A public program
computes `ι = M̃₀(a_ram, p)` itself (`memoryValueStage`). A committed program takes `ι` from the
image value sent in `memory.image` (`memoryValueStageAt`, run in `Memory/BlockCommitted.lean`).

The block `memoryValue` is two stages in sequence:

```
protocol
  input x
  run drawn ← fun _ => (valueDraw admitted bitsOf).script x
  run e, oracles o ← fun _ => (valueBatch admitted bitsOf).stage.script drawn
  output e, oracles o
```

* The first `run` is the draw `valueDraw`: the verifier draws the RAM coefficients
  `(γ_v, γ_f)`, and `drawn` holds them beside the claims `x` of `memory.read`.
* The second `run` is the batch `valueBatch` of the register and RAM members, over the
  `t` cycle rounds, on the claims and the coefficients (`γ 0 = γ_v`, `γ 1 = γ_f`).
* The output `e` is the claims that the sent values are the openings at `r₅` (the points above),
  and `oracles o` passes the committed data on unchanged.

`memoryValueStageAt` lists the verifier's steps and the error. If an identity fails, the member
claims of the batch hold with probability at most `1 / |F|` over `(γ_v, γ_f)`.

## Main definitions

* `ValueInput`, `ValueValues`, `ValueOutput`: the claims before the stage, the sent values
  and the claims after it.
* `writeAddressTable`, `storeTable`, `incrementTable`, `ramAddressTable`: the cycle tables at the
  points of the input; `valueOpenings`: their readings at `r₅`.
* `RegisterIdentity`, `RamValueIdentity`, `RamFinalIdentity`, `valueInputLanguage`,
  `valueOutputLanguage`: the claims before and after the stage.
* `ValueMember`: the members, `registers` and `ram`.
* `valueClaim`, `valuePolynomial`: each member's input claim and its polynomial in the cycle
  variables, a sum of products of multilinear extensions of cycle tables.
* `valueBatch`: the batch; `valueDraw`: the draw of `(γ_v, γ_f)` before it.
* `memoryValueStage`: the stage, with its claims and its error.
* `memoryValue`: the stage's block; `memoryValueTranscript`: its transcript.
* `RamValueIdentityAt`, `RamFinalIdentityAt`, `valueInputLanguageAt`, `valueClaimAt`,
  `valueBatchAt`, `valueDrawAt`, `memoryValueStageAt`, `memoryValueTranscriptAt`: the same at an
  initial memory `ι` given beside the claims (`view`), which a committed program takes from the
  sent image value; `initialView` gives the public `ι = M̃₀(a_ram, p)`.

## Main statements

* `memoryValueStage_errBound`, `memoryValueStageAt_errBound`: the error of the stage is
  `(4t + 2) / |F|`.
* `memoryValue_eq_script`: the block is the script of the stage, by `rfl`.
* `eval_memoryValue`, `eval_memoryValueAt`: the verifier's checks on a full transcript, in
  transcript order.

`Memory/ValueCert.lean` certifies the stage (`memoryValueStage_cert`, `memoryValueStageAt_cert`).

## Implementation notes

The stage reads the committed data `d` through a map `bitsOf` to the bit table, as `memory.read`
does. Rust draws `γ_v` and `γ_f` as two scalar challenges; here they are one challenge of type
`Fin 2 → F`, `γ 0 = γ_v` and `γ 1 = γ_f`, which is the same distribution. Rust's register claim
is `c_V RegistersVal + c_V RegistersInitial + c_F (RegistersFinal + RegistersInitial)`: without a
continuation `(c_V, c_F) = (1, 0)` and `RegistersInitial = 0`, so it is `RegistersVal`. After
the rounds Rust's events are `(Send, 4 + pair)`, `(Skip, 2)` and `(Send, writers)`: it sends
`rdWa, store, inc`, then the `pair` pair-write values (`pair = 0` here), then `ramRa`, skips the
RAM member's copies of `Store` and `Inc`, which put nothing on the transcript, and sends the port
write values (none here). Here the sent values are one message.

The `At` forms take their input through a map `view : I → ValueInput admitted × F128` to the
claims of `memory.read` and the initial memory `ι`. The public stage keeps its input type
`ValueInput admitted` with `view = initialView`, and the committed block passes the pair itself,
with `view = id`.

## Interface with memory.read

The stage reads `ValueInput admitted`, `⟨registersVal, ramVal, ramFinal, aRam, p, r₄, γp⟩`: the
value claims of `memory.read`, the parts `a_ram` and `r₄` of its point, the bit part `p` of its
final point and its protection draw `γ_p` (Rust passes `w = γ_p C̃(a_ram)` instead). Before the
draw, Rust checks that the value claims of `memory.read` share their address, bit and cycle
points and have the expected lengths (`MemoryValueBatchSumchecks::from_points`,
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs:72-86` and lines 108-116), that the
bit point is the bit point of `router.slots`
(`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`,
lines 141-148), and that the snapshots, the image source and the final RAM source match the
continuation role and the program mode (same function, lines 165-170, 178-209 and 212-221).
`ValueInput` holds one copy of each point, so these checks
hold by construction here: they belong to the block that builds the record from the output of
`memory.read` (`valueInputOfRead` in `Memory/Block.lean`), and that stage's proof of its output
claims gives `(input, bitsOf d) ∈ valueInputLanguage admitted`.

## References

* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` (lines 278-316):
  the draw (lines 305-307), then the batch. In the same file, the advice genesis is at lines
  495-500 and the pair writes at lines 391-395 and 427.
* `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::draw_challenges`
  (lines 112-127): the register coefficients `(1, 0)` without a final register state.
* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`
  (lines 119-237): the record from `memory.read`.
* The boundary values and the pair writes:
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::MemoryValueBatchSumchecks::from_points`
  (lines 133-139: `RegistersInitial` is zero without a continuation; line 155: pair writes come
  with the GF families).
* `crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic`:
  the register claim, its `input_expression` (lines 152-159). The RAM term:
  `crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic` and its
  `output_expression` (lines 298-324).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier (Admitted)
open Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (admitted : Admitted)

/-! ## The claims -/

/-- **The claims and points that `memory.value` reads**:
* the value claims `RegistersVal` at `(a_reg, p, r₄)`, `RamVal` at `(a_ram, p, r₄)` and
  `RamFinal` at `(a_ram, p)`, with `RamVal` the protected value table (`Tables.protectedRamVal`)
  that `memory.read` checks;
* the address point `a_ram`, the bit point `p` and the cycle point `r₄`;
* the protection draw `γ_p` of `memory.read`.

`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`
(lines 119-237) -/
structure ValueInput where
  /-- The claimed value of `RegistersVal` at `(a_reg, p, r₄)`. -/
  registersVal : F128
  /-- The claimed value of the protected `RamVal` at `(a_ram, p, r₄)`. -/
  ramVal : F128
  /-- The claimed value of `RamFinal` at `(a_ram, p)`. -/
  ramFinal : F128
  /-- The RAM address point `a_ram`. -/
  aRam : Fin admitted.logKRam → F128
  /-- The bit point `p`. -/
  p : Fin 6 → F128
  /-- The cycle point `r₄`. -/
  r₄ : Fin admitted.logT → F128
  /-- The protection draw `γ_p` of `memory.read`. -/
  γp : F128

/-- **The four values that `memory.value` sends**, in wire order: `RdWa(a_reg, r₅)`, `Store(r₅)`,
`Inc(p, r₅)` and `RamRa(a_ram, r₅)`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::ValueClaims::cells`
(lines 327-338), without the pair-write, repeated RAM `Store` and `Inc`, and port values, which
RV64I does not send -/
@[ext]
structure ValueValues where
  /-- `rd_wa`. -/
  rdWa : F128
  /-- `store`. -/
  store : F128
  /-- `inc`. -/
  inc : F128
  /-- `ram_ra`. -/
  ramRa : F128

/-- **The output claims of `memory.value`**: the points `a_ram`, `p` and `r₅` and the four sent
values.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Output` (lines 33-38) -/
structure ValueOutput where
  /-- The RAM address point `a_ram`. -/
  aRam : Fin admitted.logKRam → F128
  /-- The bit point `p`. -/
  p : Fin 6 → F128
  /-- The fresh cycle point `r₅` of the round challenges. -/
  r₅ : Fin admitted.logT → F128
  /-- The four sent values. -/
  values : ValueValues

variable {admitted}

/-- **The initial memory** `ι = M̃₀(a_ram, p)`, the public initial RAM (for an admitted statement,
`imageRam ⊕ inputRam`) read at `(a_ram, p)`. In characteristic two this is the sum
`RamInitialInput + RamInitialImage` that Rust adds to both RAM claims, because the image and input
supports are disjoint. `RamValEvaluationSymbolic::input_expression`
(`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:251-284`) -/
abbrev initialMemoryAt (aRam : Fin admitted.logKRam → F128) (p : Fin 6 → F128) : F128 :=
  twoPartValue aRam p (Tables.initialRam admitted.widths admitted.pub)

/-- **The protection weight** `w = γ_p C̃(a_ram)`, where `C` is the indicator of the protected
words (`Tables.protectedMask`).
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:252` (`protection_weight`) and the
protection term of `RamValEvaluationSymbolic::output_expression`
(`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:311-320`) -/
def protectionWeightAt (γp : F128) (aRam : Fin admitted.logKRam → F128) : F128 :=
  γp * mleAt aRam (Tables.protectedMask admitted.protectedWords)

/-- `RdWa(a_reg, j)` at each cycle `j`: the destination-register indicator of the fetched row
(`Tables.rdWa`) at the register point `a_reg` (`registerPoint`). -/
def writeAddressTable (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (j : Fin (2 ^ admitted.logT)) : F128 :=
  mleAt (registerPoint aRam) fun k => Tables.rdWa admitted.widths (fieldTable bits) admitted.pub k j

/-- `Store(j)` at each cycle `j`: the store flag of the fetched row (`Tables.store`). -/
abbrev storeTable (bits : BitTable admitted) (j : Fin (2 ^ admitted.logT)) : F128 :=
  Tables.store admitted.widths (fieldTable bits) admitted.pub j

/-- `Inc(p, j)` at each cycle `j`: the committed increment bits (`Tables.incTable`) at the bit
point `p`. -/
def incrementTable (bits : BitTable admitted) (p : Fin 6 → F128)
    (j : Fin (2 ^ admitted.logT)) : F128 :=
  mleAt p fun i => Tables.incTable (fieldTable bits) i j

/-- `RamRa(a_ram, j)` at each cycle `j`: the RAM address indicator of the cycle (`Tables.ramRa`)
at the address point `a_ram`. -/
def ramAddressTable (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (j : Fin (2 ^ admitted.logT)) : F128 :=
  mleAt aRam fun k => Tables.ramRa admitted.widths (fieldTable bits) k j

/-- **The true values at `r₅`**: the four cycle tables read at `r₅`. These are the honest
prover's messages: `rdWa` is an opening of the register record and `ramRa` of the RAM record,
and both records open `store` and `inc` at `r₅`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationOutputClaims`
(lines 36-47) and `RamValEvaluationOutputClaims` (lines 64-74) -/
def valueOpenings (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (p : Fin 6 → F128) (r₅ : Fin admitted.logT → F128) : ValueValues :=
  ⟨mleAt r₅ (writeAddressTable bits aRam), mleAt r₅ (storeTable bits),
    mleAt r₅ (incrementTable bits p), mleAt r₅ (ramAddressTable bits aRam)⟩

/-- **The register identity**
`RegistersVal = ∑_j lt(j, r₄) RdWa(a_reg, j) (1 + Store(j)) Inc(p, j)` over the cycles `j`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 139-194) -/
def RegisterIdentity (x : ValueInput admitted) (bits : BitTable admitted) : Prop :=
  x.registersVal = ∑ j, lt (Protocol.bits j) x.r₄ * writeAddressTable bits x.aRam j *
    (1 + storeTable bits j) * incrementTable bits x.p j

/-- **The RAM value identity** `RamVal + ι = ∑_j (lt(j, r₄) RamRa(a_ram, j) Store(j) Inc(p, j) +
w eq(r₄, j) Store(j) Inc(p, j))` over the cycles `j`, with the initial memory `ι` and the protection
weight `w = γ_p C̃(a_ram)`. The claim is about the protected value table, so the protection term
stays in the identity.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 251-325) -/
def RamValueIdentityAt (x : ValueInput admitted) (ι : F128) (bits : BitTable admitted) : Prop :=
  x.ramVal + ι =
    ∑ j, (lt (Protocol.bits j) x.r₄ * ramAddressTable bits x.aRam j * storeTable bits j *
        incrementTable bits x.p j +
      protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) * storeTable bits j *
        incrementTable bits x.p j)

/-- **The RAM value identity** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def RamValueIdentity (x : ValueInput admitted) (bits : BitTable admitted) : Prop :=
  RamValueIdentityAt x (initialMemoryAt x.aRam x.p) bits

/-- **The final RAM identity** `RamFinal + ι = ∑_j RamRa(a_ram, j) Store(j) Inc(p, j)` over the
cycles `j`, with the initial memory `ι`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 251-325) -/
def RamFinalIdentityAt (x : ValueInput admitted) (ι : F128) (bits : BitTable admitted) : Prop :=
  x.ramFinal + ι =
    ∑ j, ramAddressTable bits x.aRam j * storeTable bits j * incrementTable bits x.p j

/-- **The final RAM identity** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def RamFinalIdentity (x : ValueInput admitted) (bits : BitTable admitted) : Prop :=
  RamFinalIdentityAt x (initialMemoryAt x.aRam x.p) bits

variable (admitted) in
/-- **The claims before `memory.value`**: the identities hold on the bit table. -/
def valueInputLanguage : Set (ValueInput admitted × BitTable admitted) :=
  {z | RegisterIdentity z.1 z.2 ∧ RamValueIdentity z.1 z.2 ∧ RamFinalIdentity z.1 z.2}

variable (admitted) in
/-- **The claims before `memory.value` at an initial memory `ι`**: the identities hold on the bit
table with `ι` in place of `M̃₀(a_ram, p)`. A committed program supplies `ι` from the sent image
value. -/
def valueInputLanguageAt : Set ((ValueInput admitted × F128) × BitTable admitted) :=
  {z | RegisterIdentity z.1.1 z.2 ∧ RamValueIdentityAt z.1.1 z.1.2 z.2 ∧
    RamFinalIdentityAt z.1.1 z.1.2 z.2}

/-- The claims of `memory.read` beside the public initial memory `ι = M̃₀(a_ram, p)`. -/
def initialView (x : ValueInput admitted) : ValueInput admitted × F128 :=
  (x, initialMemoryAt x.aRam x.p)

variable (admitted) in
/-- **The claims after `memory.value`**: the sent values are the true openings of the bit
table at `(a_ram, p, r₅)` (`valueOpenings`). -/
def valueOutputLanguage : Set (ValueOutput admitted × BitTable admitted) :=
  {z | z.1.values = valueOpenings z.2 z.1.aRam z.1.p z.1.r₅}

/-! ## The batch -/

/-- **The two members of `memory.value`**, in Rust's order.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::native_terminal` (lines 537-580) -/
inductive ValueMember
  /-- `registers_val_evaluation`: the register writes before `r₄`. -/
  | registers
  /-- `ram_val_evaluation`: the RAM writes, before `r₄` and in all, combined by `(γ_v, γ_f)`. -/
  | ram
  deriving DecidableEq

/-- The members form a finite type, as `BatchSpec.Member` asks. -/
instance : Fintype ValueMember :=
  ⟨{.registers, .ram}, fun m => by cases m <;> simp⟩

/-- The batched sum of `memory.value` has two terms, the registers' and the RAM's. -/
theorem ValueMember.sum_univ (f : ValueMember → F128) : ∑ m, f m = f .registers + f .ram :=
  Finset.sum_pair (by decide)

/-- **The input claim of each member**, from the claims of `memory.read` beside an initial memory
`ι` (`view`) and `(γ_v, γ_f)`: `RegistersVal` for the registers, and
`γ_v (RamVal + ι) + γ_f (RamFinal + ι)` for the RAM. Rust adds `RamInitialInput + RamInitialImage`
to both RAM claims, which is `M̃₀(a_ram, p)` (`initialMemoryAt`) for a public program.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::inputs` (lines 449-514) -/
def valueClaimAt {I : Type} (view : I → ValueInput admitted × F128)
    (x : WithValue I (Fin 2 → F128)) : ValueMember → F128
  | .registers => (view x.claims).1.registersVal
  | .ram =>
    x.value 0 * ((view x.claims).1.ramVal + (view x.claims).2) +
      x.value 1 * ((view x.claims).1.ramFinal + (view x.claims).2)

/-- **The input claim of each member** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueClaim (x : WithValue (ValueInput admitted) (Fin 2 → F128)) (m : ValueMember) : F128 :=
  valueClaimAt initialView x m

/-- The four factor tables of the register member: `lt(j, r₄)`, `RdWa(a_reg, j)`,
`1 + Store(j)` and `Inc(p, j)`. -/
def registerFactors (bits : BitTable admitted) (x : ValueInput admitted) :
    List (Fin (2 ^ admitted.logT) → F128) :=
  [fun j => lt (Protocol.bits j) x.r₄, writeAddressTable bits x.aRam,
    fun j => 1 + storeTable bits j, incrementTable bits x.p]

/-- The four factor tables of the RAM writes: the weight `γ_v lt(j, r₄) + γ_f`,
`RamRa(a_ram, j)`, `Store(j)` and `Inc(p, j)`. -/
def ramWriteFactors (bits : BitTable admitted) (x : ValueInput admitted) (γ : Fin 2 → F128) :
    List (Fin (2 ^ admitted.logT) → F128) :=
  [fun j => γ 0 * lt (Protocol.bits j) x.r₄ + γ 1, ramAddressTable bits x.aRam, storeTable bits,
    incrementTable bits x.p]

/-- The three factor tables of the protection term: the weight `γ_v w eq(r₄, j)`, `Store(j)` and
`Inc(p, j)`, with `w = γ_p C̃(a_ram)` (`protectionWeightAt`). -/
def protectionFactors (bits : BitTable admitted) (x : ValueInput admitted) (γ : Fin 2 → F128) :
    List (Fin (2 ^ admitted.logT) → F128) :=
  [fun j => γ 0 * protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j), storeTable bits,
    incrementTable bits x.p]

/-- **The polynomial of each member** in the `t` cycle variables, whose sum over `{0,1}ᵗ` its
claim states: products of the multilinear extensions of the factor tables, so each polynomial has
degree at most four in each variable. With `ℓ(j) = lt(j, r₄)`, the registers' is
`ℓ(j) RdWa(a_reg, j) (1 + Store(j)) Inc(p, j)` (`registerFactors`). The RAM's is
`(γ_v ℓ(j) + γ_f) RamRa(a_ram, j) Store(j) Inc(p, j) + γ_v w eq(r₄, j) Store(j) Inc(p, j)` with
the protection weight `w = γ_p C̃(a_ram)` (`ramWriteFactors`, `protectionFactors`). -/
def valuePolynomial (x : WithValue (ValueInput admitted) (Fin 2 → F128))
    (bits : BitTable admitted) : ValueMember → MvPolynomial (Fin admitted.logT) F128
  | .registers => onePartProd (registerFactors bits x.claims)
  | .ram => onePartProd (ramWriteFactors bits x.claims x.value) +
      onePartProd (protectionFactors bits x.claims x.value)

variable (admitted)
variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The batch of `memory.value`**: the members on all `t` cycle rounds, of degree four, from
the claims `valueClaimAt` about the polynomials `valuePolynomial`, at the batch point `r₅`. Its
input claims are those of `memory.read` beside an initial memory `ι`, read through `view`. The
honest prover sends the openings at `r₅` (`valueOpenings`), the terms are those of step 5 of
`memoryValueStageAt` in Rust's order, and the output claims are `valueOutputLanguage`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared` (lines 350-359) and
its `impl Batch for Prepared` (lines 416-581);
the degrees,
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic::degree`
(lines 136-138) and `claims/val_evaluation.rs::RamValEvaluationSymbolic::degree` (lines 248-250) -/
def valueBatchAt {I : Type} (view : I → ValueInput admitted × F128) :
    Batch O (WithValue I (Fin 2 → F128)) (ValueOutput admitted) where
  Member := ValueMember
  rounds := admitted.logT
  window _ := MemberWindow.full
  degree _ := 4
  degree_pos _ := by decide
  deferred := none
  Points := Fin admitted.logT → F128
  SentOut := ValueValues
  points _ r₅ := r₅
  claim := valueClaimAt view
  term x r₅ v
    | .registers =>
      lt r₅ (view x.claims).1.r₄ * v.rdWa * v.inc +
        lt r₅ (view x.claims).1.r₄ * v.rdWa * v.store * v.inc
    | .ram =>
      x.value 0 * lt r₅ (view x.claims).1.r₄ * v.ramRa * v.store * v.inc +
        x.value 1 * v.ramRa * v.store * v.inc +
        x.value 0 * protectionWeightAt (view x.claims).1.γp (view x.claims).1.aRam *
          eq (view x.claims).1.r₄ r₅ * v.store * v.inc
  makeOutput x r₅ _ v _ := ⟨(view x.claims).1.aRam, (view x.claims).1.p, r₅, v⟩
  summand x d := valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d)
  honestSent x r₅ d := valueOpenings (bitsOf d) (view x.claims).1.aRam (view x.claims).1.p r₅
  Pre x d := ∀ m, valueClaimAt view x m =
    Hosted.cubeSum (valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d) m)
  Post y d := (y, bitsOf d) ∈ valueOutputLanguage admitted

/-- **The batch of `memory.value`** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueBatch : Batch O (WithValue (ValueInput admitted) (Fin 2 → F128)) (ValueOutput admitted) :=
  valueBatchAt admitted bitsOf initialView

/-- **The draw of the RAM coefficients** `(γ_v, γ_f)` before the batch, from the three
identities of the claims of `memory.read` at an initial memory `ι` (`valueInputLanguageAt`) to
the member claims of `valueBatchAt`. It charges `1 / |F|`: if a RAM identity fails, the combined
RAM claim holds only for `(γ_v, γ_f)` on a line, and if the register identity fails, the
register claim never holds.
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::draw_ordered_challenges`
(lines 167-177) -/
def valueDrawAt {I : Type} (view : I → ValueInput admitted × F128) :
    Stage O I (WithValue I (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun x d => (view x, bitsOf d) ∈ valueInputLanguageAt admitted)
    (fun drawn d => (valueBatchAt admitted bitsOf view).Pre drawn d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The draw of the RAM coefficients** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueDraw : Stage O (ValueInput admitted) (WithValue (ValueInput admitted) (Fin 2 → F128)) :=
  valueDrawAt admitted bitsOf initialView

/-- **`memory.value`**, from the identities of the claims of `memory.read` at an initial memory
`ι` (`valueInputLanguageAt`) to the claims that the sent values are the openings at `r₅`
(`valueOutputLanguage`). The claims and `ι` are read through `view`; a public program has
`ι = M̃₀(a_ram, p)` (`memoryValueStage`). With `ℓ = lt(r₅, r₄)` and `w = γ_p C̃(a_ram)`,
and after the point checks that the record `ValueInput` makes hold by construction (see
"Interface with memory.read" in the module docstring):

1. The verifier draws the RAM coefficients `(γ_v, γ_f)` (`valueDrawAt`).
2. It draws the batching coefficients `(β_reg, β_ram)`, written `β .registers` and `β .ram` in
   `eval_memoryValueAt`.
3. The `t` rounds of degree four run from the combined claim
   `target₀ = β_reg RegistersVal + β_ram (γ_v (RamVal + ι) + γ_f (RamFinal + ι))`. In round `i`
   the prover sends `gᵢ`, of degree at most four, without its coefficient of `X`; the verifier
   recovers that coefficient from `gᵢ(0) + gᵢ(1) = targetᵢ`, draws `rᵢ` and sets
   `targetᵢ₊₁ = gᵢ(rᵢ)`. The round check therefore holds by construction, and the rounds constrain
   the prover only through the final value. The challenges are the point `r₅` and the last target
   is the final value `v'`.
4. The prover sends `rdWa, store, inc, ramRa`.
5. The verifier checks `v' = β_reg (ℓ · rdWa · inc + ℓ · rdWa · store · inc) + β_ram (γ_v ℓ ·
   ramRa · store · inc + γ_f · ramRa · store · inc + γ_v w eq(r₄, r₅) · store · inc)`.
6. It outputs the claims that the sent values are the openings at `r₅`.

The error is `1 / |F|` at `(γ_v, γ_f)`, `1 / |F|` at `(β_reg, β_ram)` and `4 / |F|` at each of
the `t` rounds (`memoryValueStageAt_errBound`). As in `Batch`, the sent values are a message before
the terminal check; Rust appends them to the transcript after it, and no challenge falls between
the two. -/
def memoryValueStageAt {I : Type} (view : I → ValueInput admitted × F128) :
    Stage O I (ValueOutput admitted) :=
  (valueDrawAt admitted bitsOf view).seq (valueBatchAt admitted bitsOf view).stage id

/-- **`memory.value` of a public program**, at the initial memory `ι = M̃₀(a_ram, p)`. -/
def memoryValueStage : Stage O (ValueInput admitted) (ValueOutput admitted) :=
  memoryValueStageAt admitted bitsOf initialView

/-- **The error of `memory.value`** is `(4t + 2) / |F|`: `1 / |F|` at `(γ_v, γ_f)`
(`valueDrawAt`), `1 / |F|` at `β` and `4 / |F|` at each of the `t` rounds of degree four. -/
theorem memoryValueStageAt_errBound {I : Type} (view : I → ValueInput admitted × F128) :
    (memoryValueStageAt admitted bitsOf view).errBound =
      (4 * admitted.logT + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (valueBatchAt admitted bitsOf view).degree j = 4 := rfl
  have rounds : (valueBatchAt admitted bitsOf view).rounds = admitted.logT := rfl
  simp only [memoryValueStageAt, Stage.seq, valueDrawAt, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The error of `memory.value` of a public program** is `(4t + 2) / |F|`. -/
theorem memoryValueStage_errBound :
    (memoryValueStage admitted bitsOf).errBound =
      (4 * admitted.logT + 2 : ℝ≥0∞) / Fintype.card F128 :=
  memoryValueStageAt_errBound admitted bitsOf initialView

/-- **The block of `memory.value`**: the draw of `(γ_v, γ_f)`, then the batch on the claims of
`memory.read` with `(γ_v, γ_f)`. -/
def memoryValue : Choreo.OracleScript (ValueInput admitted) O (ValueOutput admitted) O
    (memoryValueStage admitted bitsOf).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (valueDraw admitted bitsOf).script x
    run e, oracles o ← fun _ => (valueBatch admitted bitsOf).stage.script drawn
    output e, oracles o

/-- **The block is the script of the stage** `memoryValueStage`, the draw `valueDraw`
followed by the batch `valueBatch` (`Stage.seq`), by definition. -/
theorem memoryValue_eq_script :
    memoryValue admitted bitsOf = (memoryValueStage admitted bitsOf).script :=
  rfl

/-- **The transcript of `memory.value`**, in transcript order: the RAM coefficients `γ`, the
batching coefficients `β`, the rounds and the sent values. -/
def memoryValueTranscriptAt {I : Type} (view : I → ValueInput admitted × F128)
    (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatchAt admitted bitsOf view).roundsSpec)
    (values : ValueValues) : OracleTranscript (memoryValueStageAt admitted bitsOf view).spec :=
  (valueDrawAt admitted bitsOf view).seqTranscript (valueBatchAt admitted bitsOf view).stage
    ⟨γ, ⟨⟩⟩ ((valueBatchAt admitted bitsOf view).transcript β rounds values)

/-- The transcript of `memory.value` of a public program. -/
def memoryValueTranscript (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatch admitted bitsOf).roundsSpec) (values : ValueValues) :
    OracleTranscript (memoryValueStage admitted bitsOf).spec :=
  memoryValueTranscriptAt admitted bitsOf initialView γ β rounds values

/-- **The verifier's checks**, in transcript order (steps 1-6 of `memoryValueStageAt`). On the
draws `γ = (γ_v, γ_f)` and `β`, the rounds and the sent values, the verifier makes the round
checks of the rounds `gᵢ`, `rᵢ`, with each coefficient of `X` recovered from its target
(`decode`), from the combined claim; they give `r₅` and `v'`. It then makes the terminal check
and outputs the sent values as the openings at `r₅`. Because each coefficient of `X` is
recovered from the target, the round checks pass on every transcript
(`roundChecks_decodeRounds`), so the terminal check is the test. -/
theorem eval_memoryValueAt {I : Type} (view : I → ValueInput admitted × F128) (z : I)
    (d : O.Data) (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatchAt admitted bitsOf view).roundsSpec)
    (rdWa store inc ramRa : F128) :
    ((memoryValueStageAt admitted bitsOf view).script z).eval d
        (memoryValueTranscriptAt admitted bitsOf view γ β rounds ⟨rdWa, store, inc, ramRa⟩) =
      let x := (view z).1
      let ι := (view z).2
      let γ_v := γ 0
      let γ_f := γ 1
      let claim := β .registers * x.registersVal +
        β .ram * (γ_v * (x.ramVal + ι) + γ_f * (x.ramFinal + ι))
      let tr := (valueBatchAt admitted bitsOf view).decode claim rounds
      let r₅ := (valueBatchAt admitted bitsOf view).point tr
      let v' := (valueBatchAt admitted bitsOf view).finalValue claim tr
      let ℓ := lt r₅ x.r₄
      let w := protectionWeightAt x.γp x.aRam
      ((valueBatchAt admitted bitsOf view).roundChecks claim tr ++
          [⟨"terminal", decide (v' = β .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            β .ram * (γ_v * ℓ * ramRa * store * inc + γ_f * ramRa * store * inc +
              γ_v * w * eq x.r₄ r₅ * store * inc))⟩],
        ⟨x.aRam, x.p, r₅, ⟨rdWa, store, inc, ramRa⟩⟩, d) := by
  have split (f : (valueBatchAt admitted bitsOf view).Member → F128) :
      ∑ m, f m = f .registers + f .ram :=
    ValueMember.sum_univ f
  dsimp -zeta only [memoryValueStageAt, valueDrawAt, memoryValueTranscriptAt]
  refine (eval_drawStage_seq (valueBatchAt admitted bitsOf view) _ z d γ β rounds _).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, split,
    (valueBatchAt admitted bitsOf view).expected_of_full (fun _ => rfl) rfl _ _ β
      ⟨rdWa, store, inc, ramRa⟩,
    show (valueBatchAt admitted bitsOf view).deferred = none from rfl, ne_eq, not_true_eq_false,
    false_or, Option.map_none]
  rfl

/-- **The verifier's checks of `memory.value` of a public program**, at
`ι = M̃₀(a_ram, p)` (`eval_memoryValueAt`). -/
theorem eval_memoryValue (x : ValueInput admitted) (d : O.Data) (γ : Fin 2 → F128)
    (β : ValueMember → F128) (rounds : OracleTranscript (valueBatch admitted bitsOf).roundsSpec)
    (rdWa store inc ramRa : F128) :
    (memoryValue admitted bitsOf x).eval d
        (memoryValueTranscript admitted bitsOf γ β rounds ⟨rdWa, store, inc, ramRa⟩) =
      let γ_v := γ 0
      let γ_f := γ 1
      let ι := initialMemoryAt x.aRam x.p
      let claim := β .registers * x.registersVal +
        β .ram * (γ_v * (x.ramVal + ι) + γ_f * (x.ramFinal + ι))
      let tr := (valueBatch admitted bitsOf).decode claim rounds
      let r₅ := (valueBatch admitted bitsOf).point tr
      let v' := (valueBatch admitted bitsOf).finalValue claim tr
      let ℓ := lt r₅ x.r₄
      let w := protectionWeightAt x.γp x.aRam
      ((valueBatch admitted bitsOf).roundChecks claim tr ++
          [⟨"terminal", decide (v' = β .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            β .ram * (γ_v * ℓ * ramRa * store * inc + γ_f * ramRa * store * inc +
              γ_v * w * eq x.r₄ r₅ * store * inc))⟩],
        ⟨x.aRam, x.p, r₅, ⟨rdWa, store, inc, ramRa⟩⟩, d) :=
  eval_memoryValueAt admitted bitsOf initialView x d γ β rounds rdWa store inc ramRa

end BinaryJoltQed.Piop.Stages
