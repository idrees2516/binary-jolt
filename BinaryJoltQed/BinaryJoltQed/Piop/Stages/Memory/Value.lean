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
  run drawn ← fun _ => (valueDraw mem bitsOf).script x
  run e, oracles o ← fun _ => (valueBatch mem bitsOf).stage.script drawn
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
* `memoryValueStage_pre`, `memoryValueStage_post`: the claims before and after the stage.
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

The `At` forms take their input through a map `view : I → ValueInput mem × F128` to the
claims of `memory.read` and the initial memory `ι`. The public stage keeps its input type
`ValueInput mem` with `view = initialView`, and the committed block passes the pair itself,
with `view = id`. The tables read the public rows `rows`, by default `mem.pub`, as in
`memory.read`.

## Interface with memory.read

The stage reads `ValueInput mem`, `⟨registersVal, ramVal, ramFinal, aRam, p, r₄, γp⟩`: the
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
claims gives `(input, bitsOf d) ∈ valueInputLanguage mem`.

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
open Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (mem : MemoryView)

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
  aRam : Fin mem.logKRam → F128
  /-- The bit point `p`. -/
  p : Fin 6 → F128
  /-- The cycle point `r₄`. -/
  r₄ : Fin mem.logT → F128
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
  aRam : Fin mem.logKRam → F128
  /-- The bit point `p`. -/
  p : Fin 6 → F128
  /-- The fresh cycle point `r₅` of the round challenges. -/
  r₅ : Fin mem.logT → F128
  /-- The four sent values. -/
  values : ValueValues

variable {mem}

variable (mem) in
/-- **The initial memory** `ι = M̃₀(a_ram, p)`, the public initial RAM (for an admitted statement,
`imageRam ⊕ inputRam`) read at `(a_ram, p)`. In characteristic two this is the sum
`RamInitialInput + RamInitialImage` that Rust adds to both RAM claims, because the image and input
supports are disjoint. `RamValEvaluationSymbolic::input_expression`
(`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:251-284`) -/
abbrev MemoryView.initialMemoryAt (aRam : Fin mem.logKRam → F128) (p : Fin 6 → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  twoPartValue aRam p (Tables.initialRam mem.widths rows)

variable (mem) in
/-- **The protection weight** `w = γ_p C̃(a_ram)`, where `C` is the indicator of the protected
words (`Tables.protectedMask`).
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:252` (`protection_weight`) and the
protection term of `RamValEvaluationSymbolic::output_expression`
(`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:311-320`) -/
def MemoryView.protectionWeightAt (γp : F128) (aRam : Fin mem.logKRam → F128) : F128 :=
  γp * mleAt aRam (Tables.protectedMask mem.protectedWords)

variable (mem) in
/-- `RdWa(a_reg, j)` at each cycle `j`: the destination-register indicator of the fetched row
(`Tables.rdWa`) at the register point `a_reg` (`registerPoint`). -/
def MemoryView.writeAddressTable (bits : mem.BitTable) (aRam : Fin mem.logKRam → F128)
    (j : Fin (2 ^ mem.logT))
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  mleAt (mem.registerPoint aRam) fun k => Tables.rdWa mem.widths (bitsField bits) rows k j

variable (mem) in
/-- `Store(j)` at each cycle `j`: the store flag of the fetched row (`Tables.store`). -/
abbrev MemoryView.storeTable (bits : mem.BitTable) (j : Fin (2 ^ mem.logT))
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  Tables.store mem.widths (bitsField bits) rows j

variable (mem) in
/-- `Inc(p, j)` at each cycle `j`: the committed increment bits (`Tables.incTable`) at the bit
point `p`. -/
def MemoryView.incrementTable (bits : mem.BitTable) (p : Fin 6 → F128)
    (j : Fin (2 ^ mem.logT)) : F128 :=
  mleAt p fun i => Tables.incTable (bitsField bits) i j

variable (mem) in
/-- `RamRa(a_ram, j)` at each cycle `j`: the RAM address indicator of the cycle (`Tables.ramRa`)
at the address point `a_ram`. -/
def MemoryView.ramAddressTable (bits : mem.BitTable) (aRam : Fin mem.logKRam → F128)
    (j : Fin (2 ^ mem.logT)) : F128 :=
  mleAt aRam fun k => Tables.ramRa mem.widths (bitsField bits) k j

variable (mem) in
/-- **The true values at `r₅`**: the four cycle tables read at `r₅`. These are the honest
prover's messages: `rdWa` is an opening of the register record and `ramRa` of the RAM record,
and both records open `store` and `inc` at `r₅`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationOutputClaims`
(lines 36-47) and `RamValEvaluationOutputClaims` (lines 64-74) -/
def MemoryView.valueOpenings (bits : mem.BitTable) (aRam : Fin mem.logKRam → F128)
    (p : Fin 6 → F128) (r₅ : Fin mem.logT → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    ValueValues :=
  ⟨mleAt r₅ (mem.writeAddressTable bits aRam · rows), mleAt r₅ (mem.storeTable bits · rows),
    mleAt r₅ (mem.incrementTable bits p), mleAt r₅ (mem.ramAddressTable bits aRam)⟩

/-- **The register identity**
`RegistersVal = ∑_j lt(j, r₄) RdWa(a_reg, j) (1 + Store(j)) Inc(p, j)` over the cycles `j`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 139-194) -/
def RegisterIdentity (x : ValueInput mem) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop :=
  x.registersVal = ∑ j, lt (Protocol.bits j) x.r₄ * mem.writeAddressTable bits x.aRam j rows *
    (1 + mem.storeTable bits j rows) * mem.incrementTable bits x.p j

/-- **The RAM value identity** `RamVal + ι = ∑_j (lt(j, r₄) RamRa(a_ram, j) Store(j) Inc(p, j) +
w eq(r₄, j) Store(j) Inc(p, j))` over the cycles `j`, with the initial memory `ι` and the protection
weight `w = γ_p C̃(a_ram)`. The claim is about the protected value table, so the protection term
stays in the identity.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 251-325) -/
def RamValueIdentityAt (x : ValueInput mem) (ι : F128) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop :=
  x.ramVal + ι =
    ∑ j, (lt (Protocol.bits j) x.r₄ * mem.ramAddressTable bits x.aRam j *
      mem.storeTable bits j rows *
        mem.incrementTable bits x.p j +
      mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) * mem.storeTable bits j rows *
        mem.incrementTable bits x.p j)

/-- **The RAM value identity** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def RamValueIdentity (x : ValueInput mem) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop :=
  RamValueIdentityAt x (mem.initialMemoryAt x.aRam x.p rows) bits rows

/-- **The final RAM identity** `RamFinal + ι = ∑_j RamRa(a_ram, j) Store(j) Inc(p, j)` over the
cycles `j`, with the initial memory `ι`.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`input_expression` and `output_expression`, lines 251-325) -/
def RamFinalIdentityAt (x : ValueInput mem) (ι : F128) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop :=
  x.ramFinal + ι =
    ∑ j, mem.ramAddressTable bits x.aRam j * mem.storeTable bits j rows *
      mem.incrementTable bits x.p j

/-- **The final RAM identity** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def RamFinalIdentity (x : ValueInput mem) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop :=
  RamFinalIdentityAt x (mem.initialMemoryAt x.aRam x.p rows) bits rows

variable (mem) in
/-- **The claims before `memory.value`**: the identities hold on the bit table. -/
def valueInputLanguage
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Set (ValueInput mem × mem.BitTable) :=
  {z | RegisterIdentity z.1 z.2 rows ∧ RamValueIdentity z.1 z.2 rows ∧
    RamFinalIdentity z.1 z.2 rows}

variable (mem) in
/-- **The claims before `memory.value` at an initial memory `ι`**: the identities hold on the bit
table with `ι` in place of `M̃₀(a_ram, p)`. A committed program supplies `ι` from the sent image
value. -/
def valueInputLanguageAt
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Set ((ValueInput mem × F128) × mem.BitTable) :=
  {z | RegisterIdentity z.1.1 z.2 rows ∧ RamValueIdentityAt z.1.1 z.1.2 z.2 rows ∧
    RamFinalIdentityAt z.1.1 z.1.2 z.2 rows}

/-- The claims of `memory.read` beside the public initial memory `ι = M̃₀(a_ram, p)`. -/
def initialView (x : ValueInput mem)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    ValueInput mem × F128 :=
  (x, mem.initialMemoryAt x.aRam x.p rows)

variable (mem) in
/-- **The claims after `memory.value`**: the sent values are the true openings of the bit
table at `(a_ram, p, r₅)` (`valueOpenings`). -/
def valueOutputLanguage
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Set (ValueOutput mem × mem.BitTable) :=
  {z | z.1.values = mem.valueOpenings z.2 z.1.aRam z.1.p z.1.r₅ rows}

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
def valueClaimAt {I : Type} (view : I → ValueInput mem × F128)
    (x : WithValue I (Fin 2 → F128)) : ValueMember → F128
  | .registers => (view x.claims).1.registersVal
  | .ram =>
    x.value 0 * ((view x.claims).1.ramVal + (view x.claims).2) +
      x.value 1 * ((view x.claims).1.ramFinal + (view x.claims).2)

/-- **The input claim of each member** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueClaim (x : WithValue (ValueInput mem) (Fin 2 → F128)) (m : ValueMember) : F128 :=
  valueClaimAt initialView x m

variable (mem) in
/-- The four factor tables of the register member: `lt(j, r₄)`, `RdWa(a_reg, j)`,
`1 + Store(j)` and `Inc(p, j)`. -/
def MemoryView.registerFactors (bits : mem.BitTable) (x : ValueInput mem)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    List (Fin (2 ^ mem.logT) → F128) :=
  [fun j => lt (Protocol.bits j) x.r₄, (mem.writeAddressTable bits x.aRam · rows),
    fun j => 1 + mem.storeTable bits j rows, mem.incrementTable bits x.p]

variable (mem) in
/-- The four factor tables of the RAM writes: the weight `γ_v lt(j, r₄) + γ_f`,
`RamRa(a_ram, j)`, `Store(j)` and `Inc(p, j)`. -/
def MemoryView.ramWriteFactors (bits : mem.BitTable) (x : ValueInput mem) (γ : Fin 2 → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    List (Fin (2 ^ mem.logT) → F128) :=
  [fun j => γ 0 * lt (Protocol.bits j) x.r₄ + γ 1, mem.ramAddressTable bits x.aRam,
    (mem.storeTable bits · rows), mem.incrementTable bits x.p]

variable (mem) in
/-- The three factor tables of the protection term: the weight `γ_v w eq(r₄, j)`, `Store(j)` and
`Inc(p, j)`, with `w = γ_p C̃(a_ram)` (`protectionWeightAt`). -/
def MemoryView.protectionFactors (bits : mem.BitTable) (x : ValueInput mem) (γ : Fin 2 → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    List (Fin (2 ^ mem.logT) → F128) :=
  [fun j => γ 0 * mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j),
    (mem.storeTable bits · rows), mem.incrementTable bits x.p]

/-- **The polynomial of each member** in the `t` cycle variables, whose sum over `{0,1}ᵗ` its
claim states: products of the multilinear extensions of the factor tables, so each polynomial has
degree at most four in each variable. With `ℓ(j) = lt(j, r₄)`, the registers' is
`ℓ(j) RdWa(a_reg, j) (1 + Store(j)) Inc(p, j)` (`registerFactors`). The RAM's is
`(γ_v ℓ(j) + γ_f) RamRa(a_ram, j) Store(j) Inc(p, j) + γ_v w eq(r₄, j) Store(j) Inc(p, j)` with
the protection weight `w = γ_p C̃(a_ram)` (`ramWriteFactors`, `protectionFactors`). -/
def valuePolynomial (x : WithValue (ValueInput mem) (Fin 2 → F128))
    (bits : mem.BitTable) (m : ValueMember)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    MvPolynomial (Fin mem.logT) F128 :=
  match m with
  | .registers => onePartProd (mem.registerFactors bits x.claims rows)
  | .ram => onePartProd (mem.ramWriteFactors bits x.claims x.value rows) +
      onePartProd (mem.protectionFactors bits x.claims x.value rows)

variable (mem)
variable {O : OracleBundle} (bitsOf : O.Data → mem.BitTable)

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
def valueBatchAt {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Batch O (WithValue I (Fin 2 → F128)) (ValueOutput mem) where
  Member := ValueMember
  rounds := mem.logT
  window _ := MemberWindow.full
  degree _ := 4
  degree_pos _ := by decide
  deferred := none
  Points := Fin mem.logT → F128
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
        x.value 0 * mem.protectionWeightAt (view x.claims).1.γp (view x.claims).1.aRam *
          eq (view x.claims).1.r₄ r₅ * v.store * v.inc
  makeOutput x r₅ _ v _ := ⟨(view x.claims).1.aRam, (view x.claims).1.p, r₅, v⟩
  summand x d m := valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d) m rows
  honestSent x r₅ d :=
      mem.valueOpenings (bitsOf d) (view x.claims).1.aRam (view x.claims).1.p r₅ rows
  Pre x d := ∀ m, valueClaimAt view x m =
    Hosted.cubeSum (valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d) m rows)
  Post y d := (y, bitsOf d) ∈ valueOutputLanguage mem rows

/-- **The batch of `memory.value`** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueBatch (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Batch O (WithValue (ValueInput mem) (Fin 2 → F128)) (ValueOutput mem) :=
  valueBatchAt mem bitsOf (initialView · rows) rows

/-- **The draw of the RAM coefficients** `(γ_v, γ_f)` before the batch, from the three
identities of the claims of `memory.read` at an initial memory `ι` (`valueInputLanguageAt`) to
the member claims of `valueBatchAt`. It charges `1 / |F|`: if a RAM identity fails, the combined
RAM claim holds only for `(γ_v, γ_f)` on a line, and if the register identity fails, the
register claim never holds.
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::draw_ordered_challenges`
(lines 167-177) -/
def valueDrawAt {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O I (WithValue I (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun x d => (view x, bitsOf d) ∈ valueInputLanguageAt mem rows)
    (fun drawn d => (valueBatchAt mem bitsOf view rows).Pre drawn d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The draw of the RAM coefficients** at the public initial memory `ι = M̃₀(a_ram, p)`. -/
def valueDraw (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O (ValueInput mem) (WithValue (ValueInput mem) (Fin 2 → F128)) :=
  valueDrawAt mem bitsOf (initialView · rows) rows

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
def memoryValueStageAt {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O I (ValueOutput mem) :=
  (valueDrawAt mem bitsOf view rows).seq (valueBatchAt mem bitsOf view rows).stage id

/-- **`memory.value` of a public program**, at the initial memory `ι = M̃₀(a_ram, p)`, which
the verifier computes from the public initial RAM. It is `memoryValueStageAt` with that `ι`
(`initialView`), so the verifier makes the same steps:

1. It draws the RAM coefficients `(γ_v, γ_f)`, then the batching coefficients `(β_reg, β_ram)`.
2. The `t` rounds of degree four run from
   `β_reg RegistersVal + β_ram (γ_v (RamVal + ι) + γ_f (RamFinal + ι))` to the point `r₅` and the
   final value `v'`.
3. The prover sends `rdWa, store, inc, ramRa`, and the verifier checks `v'` against them
   (step 5 of `memoryValueStageAt`).

The claims before are the three identities at `ι = M̃₀(a_ram, p)` (`memoryValueStage_pre`), and
the claims after say that the sent values are the openings at `r₅` (`memoryValueStage_post`). The
error is `(4t + 2) / |F|` (`MemoryView.memoryValueStage_errBound`). -/
def memoryValueStage
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O (ValueInput mem) (ValueOutput mem) :=
  memoryValueStageAt mem bitsOf (initialView · rows) rows

/-- **The claims before `memory.value`** of a public program: the register identity, the RAM
value identity and the final RAM identity, at `ι = M̃₀(a_ram, p)`. -/
theorem MemoryView.memoryValueStage_pre
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub)
    (x : ValueInput mem) (d : O.Data) :
    (memoryValueStage mem bitsOf rows).Pre x d ↔
      RegisterIdentity x (bitsOf d) rows ∧ RamValueIdentity x (bitsOf d) rows ∧
        RamFinalIdentity x (bitsOf d) rows :=
  Iff.rfl

/-- **The claims after `memory.value`**: the four sent values are the openings of the bit table
at `(a_ram, p, r₅)`. -/
theorem MemoryView.memoryValueStage_post
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub)
    (y : ValueOutput mem) (d : O.Data) :
    (memoryValueStage mem bitsOf rows).Post y d ↔
      y.values = mem.valueOpenings (bitsOf d) y.aRam y.p y.r₅ rows :=
  Iff.rfl

/-- **The error of `memory.value`** is `(4t + 2) / |F|`: `1 / |F|` at `(γ_v, γ_f)`
(`valueDrawAt`), `1 / |F|` at `β` and `4 / |F|` at each of the `t` rounds of degree four. -/
theorem memoryValueStageAt_errBound {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryValueStageAt mem bitsOf view rows).errBound =
      (4 * mem.logT + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (valueBatchAt mem bitsOf view rows).degree j = 4 := rfl
  have rounds : (valueBatchAt mem bitsOf view rows).rounds = mem.logT := rfl
  simp only [memoryValueStageAt, Stage.seq, valueDrawAt, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The error of `memory.value` of a public program** is `(4t + 2) / |F|`. -/
theorem MemoryView.memoryValueStage_errBound
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryValueStage mem bitsOf rows).errBound =
      (4 * mem.logT + 2 : ℝ≥0∞) / Fintype.card F128 :=
  memoryValueStageAt_errBound mem bitsOf (initialView · rows) rows

/-- **The block of `memory.value`**: the draw of `(γ_v, γ_f)`, then the batch on the claims of
`memory.read` with `(γ_v, γ_f)`. -/
def memoryValue : Choreo.OracleScript (ValueInput mem) O (ValueOutput mem) O
    (memoryValueStage mem bitsOf).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (valueDraw mem bitsOf).script x
    run e, oracles o ← fun _ => (valueBatch mem bitsOf).stage.script drawn
    output e, oracles o

/-- **The block is the script of the stage** `memoryValueStage`, the draw `valueDraw`
followed by the batch `valueBatch` (`Stage.seq`), by definition. -/
theorem memoryValue_eq_script :
    memoryValue mem bitsOf = (memoryValueStage mem bitsOf).script :=
  rfl

/-- **The transcript of `memory.value`**, in transcript order: the RAM coefficients `γ`, the
batching coefficients `β`, the rounds and the sent values. -/
def memoryValueTranscriptAt {I : Type} (view : I → ValueInput mem × F128)
    (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatchAt mem bitsOf view).roundsSpec)
    (values : ValueValues) : OracleTranscript (memoryValueStageAt mem bitsOf view).spec :=
  (valueDrawAt mem bitsOf view).seqTranscript (valueBatchAt mem bitsOf view).stage
    ⟨γ, ⟨⟩⟩ ((valueBatchAt mem bitsOf view).transcript β rounds values)

/-- The transcript of `memory.value` of a public program. -/
def memoryValueTranscript (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatch mem bitsOf).roundsSpec) (values : ValueValues) :
    OracleTranscript (memoryValueStage mem bitsOf).spec :=
  memoryValueTranscriptAt mem bitsOf initialView γ β rounds values

/-- **The verifier's checks**, in transcript order (steps 1-6 of `memoryValueStageAt`). On the
draws `γ = (γ_v, γ_f)` and `β`, the rounds and the sent values, the verifier makes the round
checks of the rounds `gᵢ`, `rᵢ`, with each coefficient of `X` recovered from its target
(`decode`), from the combined claim; they give `r₅` and `v'`. It then makes the terminal check
and outputs the sent values as the openings at `r₅`. Because each coefficient of `X` is
recovered from the target, the round checks pass on every transcript
(`roundChecks_decodeRounds`), so the terminal check is the test. -/
theorem eval_memoryValueAt {I : Type} (view : I → ValueInput mem × F128) (z : I)
    (d : O.Data) (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valueBatchAt mem bitsOf view).roundsSpec)
    (rdWa store inc ramRa : F128) :
    ((memoryValueStageAt mem bitsOf view).script z).eval d
        (memoryValueTranscriptAt mem bitsOf view γ β rounds ⟨rdWa, store, inc, ramRa⟩) =
      let x := (view z).1
      let ι := (view z).2
      let γ_v := γ 0
      let γ_f := γ 1
      let claim := β .registers * x.registersVal +
        β .ram * (γ_v * (x.ramVal + ι) + γ_f * (x.ramFinal + ι))
      let tr := (valueBatchAt mem bitsOf view).decode claim rounds
      let r₅ := (valueBatchAt mem bitsOf view).point tr
      let v' := (valueBatchAt mem bitsOf view).finalValue claim tr
      let ℓ := lt r₅ x.r₄
      let w := mem.protectionWeightAt x.γp x.aRam
      ((valueBatchAt mem bitsOf view).roundChecks claim tr ++
          [⟨"terminal", decide (v' = β .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            β .ram * (γ_v * ℓ * ramRa * store * inc + γ_f * ramRa * store * inc +
              γ_v * w * eq x.r₄ r₅ * store * inc))⟩],
        ⟨x.aRam, x.p, r₅, ⟨rdWa, store, inc, ramRa⟩⟩, d) := by
  have split (f : (valueBatchAt mem bitsOf view).Member → F128) :
      ∑ m, f m = f .registers + f .ram :=
    ValueMember.sum_univ f
  dsimp -zeta only [memoryValueStageAt, valueDrawAt, memoryValueTranscriptAt]
  refine (eval_drawStage_seq (valueBatchAt mem bitsOf view) _ z d γ β rounds _).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, split,
    (valueBatchAt mem bitsOf view).expected_of_full (fun _ => rfl) rfl _ _ β
      ⟨rdWa, store, inc, ramRa⟩,
    show (valueBatchAt mem bitsOf view).deferred = none from rfl, ne_eq, not_true_eq_false,
    false_or, Option.map_none]
  rfl

/-- **The verifier's checks of `memory.value` of a public program**, at
`ι = M̃₀(a_ram, p)` (`eval_memoryValueAt`). -/
theorem eval_memoryValue (x : ValueInput mem) (d : O.Data) (γ : Fin 2 → F128)
    (β : ValueMember → F128) (rounds : OracleTranscript (valueBatch mem bitsOf).roundsSpec)
    (rdWa store inc ramRa : F128) :
    (memoryValue mem bitsOf x).eval d
        (memoryValueTranscript mem bitsOf γ β rounds ⟨rdWa, store, inc, ramRa⟩) =
      let γ_v := γ 0
      let γ_f := γ 1
      let ι := mem.initialMemoryAt x.aRam x.p
      let claim := β .registers * x.registersVal +
        β .ram * (γ_v * (x.ramVal + ι) + γ_f * (x.ramFinal + ι))
      let tr := (valueBatch mem bitsOf).decode claim rounds
      let r₅ := (valueBatch mem bitsOf).point tr
      let v' := (valueBatch mem bitsOf).finalValue claim tr
      let ℓ := lt r₅ x.r₄
      let w := mem.protectionWeightAt x.γp x.aRam
      ((valueBatch mem bitsOf).roundChecks claim tr ++
          [⟨"terminal", decide (v' = β .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            β .ram * (γ_v * ℓ * ramRa * store * inc + γ_f * ramRa * store * inc +
              γ_v * w * eq x.r₄ r₅ * store * inc))⟩],
        ⟨x.aRam, x.p, r₅, ⟨rdWa, store, inc, ramRa⟩⟩, d) :=
  eval_memoryValueAt mem bitsOf initialView x d γ β rounds rdWa store inc ramRa

/-! ## The helpers over an admitted RV64I proof

A caller stated over `Admitted` passes a bit table or a point, whose type does not determine a
view, so it reads the helpers above through these forms. `initialMemoryAt` keeps its body, which
callers unfold. -/

section Admitted

open BinaryJoltQed.Verifier (Admitted)

variable {admitted : Admitted}

/-- `MemoryView.initialMemoryAt` on an admitted RV64I proof. -/
abbrev initialMemoryAt (aRam : Fin admitted.logKRam → F128) (p : Fin 6 → F128)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) : F128 :=
  twoPartValue aRam p (Tables.initialRam admitted.widths rows)

/-- `MemoryView.protectionWeightAt` on an admitted RV64I proof. -/
abbrev protectionWeightAt (γp : F128) (aRam : Fin admitted.logKRam → F128) : F128 :=
  admitted.memoryView.protectionWeightAt γp aRam

/-- `MemoryView.writeAddressTable` on an admitted RV64I proof. -/
abbrev writeAddressTable (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (j : Fin (2 ^ admitted.logT))
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) : F128 :=
  admitted.memoryView.writeAddressTable bits aRam j rows

/-- `MemoryView.storeTable` on an admitted RV64I proof. -/
abbrev storeTable (bits : BitTable admitted) (j : Fin (2 ^ admitted.logT))
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) : F128 :=
  admitted.memoryView.storeTable bits j rows

/-- `MemoryView.incrementTable` on an admitted RV64I proof. -/
abbrev incrementTable (bits : BitTable admitted) (p : Fin 6 → F128)
    (j : Fin (2 ^ admitted.logT)) : F128 :=
  admitted.memoryView.incrementTable bits p j

/-- `MemoryView.ramAddressTable` on an admitted RV64I proof. -/
abbrev ramAddressTable (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (j : Fin (2 ^ admitted.logT)) : F128 :=
  admitted.memoryView.ramAddressTable bits aRam j

/-- `MemoryView.valueOpenings` on an admitted RV64I proof. -/
abbrev valueOpenings (bits : BitTable admitted) (aRam : Fin admitted.logKRam → F128)
    (p : Fin 6 → F128) (r₅ : Fin admitted.logT → F128)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) :
    ValueValues :=
  admitted.memoryView.valueOpenings bits aRam p r₅ rows

variable (admitted) in
/-- `MemoryView.memoryValueStage_errBound` on an admitted RV64I proof: the error of
`memory.value` is `(4t + 2) / |F|`. -/
theorem memoryValueStage_errBound {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) :
    (memoryValueStage admitted bitsOf rows).errBound =
      (4 * admitted.logT + 2 : ℝ≥0∞) / Fintype.card F128 :=
  MemoryView.memoryValueStage_errBound admitted bitsOf rows

end Admitted

end BinaryJoltQed.Piop.Stages
