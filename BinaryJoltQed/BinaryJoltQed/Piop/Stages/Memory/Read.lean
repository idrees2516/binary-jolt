import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.Memory.Mirror
import BinaryJoltQed.Piop.Stages.Memory.View
import BinaryJoltQed.Piop.Stages.Seq
import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The memory read stage `memory.read` as a draw and a batch

`memory.read` reduces the read claims of `router.cycles` at the bit point `p` and the cycle point
`r₃` to claims about the values it sends. A table written at a field point stands for its
multilinear extension there (`twoPartValue`, `EvalContext.mleAt`). With `a = log K_ram` and
`t = log T`, the input claims are `InputHolds` and the mirror claim:

* `rs1 = Rs1(p, r₃)`, `rs2 = Rs2(p, r₃)`, `rdPre = RdPre(p, r₃)` and `ramRead = RamRead(p, r₃)`;
* `P(p, r₃) = 0` for the protected-write residual `P` (`protectedResidual`);
* `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` at every RAM word `k` (`outputResidual`);
* for each RAM chunk `c` that Rust tests (`ramMirrorChunks`), the one-hot mirror residual of the
  chunk with its cycle variables set to `r₃` is zero in its digit variables (`RamMirrorRestricted`).

The block `memoryRead` is two stages in sequence:

```
protocol
  input x
  run drawn ← fun _ => (readDraw mem bitsOf).script x
  run y, oracles o ← fun _ => (readBatch mem bitsOf).stage.script drawn
  output y, oracles o
```

* `x` is the input claims of `router.cycles` above; `o` is the committed data, which
  `memory.read` passes on unchanged.
* The first `run` is the draw `readDraw`: the verifier draws `τ ∈ Fᵃ`, `γ = (γ₀, γ₁, γ₂)` and
  `γ_p`, and `drawn` holds them beside the claims `x`.
* The second `run` is the batch `readBatch` of its members over `a + t` rounds of degree three.
  Round `j < a` binds address bit `j` and round `a + i` binds cycle bit `i`, each least
  significant first, so the batch point is `(a_ram, r₄)`, and the top five address coordinates
  `a_reg = (a_ram)_{a−5..a−1}` are bound in rounds `a − 5` to `a − 1`.
* The output `y` is the claims that the sent values are the openings below, with `r₃`.

The members and their idle factors (`Batch.lean`) are:

* registers read checking, on rounds `a − 5` to `a + t − 1`, `s_R = ∏_{j < a−5} (1 − (a_ram)_j)`;
* RAM read checking, on all rounds, `s_M = 1`;
* the RAM output check, on rounds `0` to `a − 1`, `s_O = ∏_{i < t} (1 − (r₄)_i)`.

The output claims (`readOutputLanguage`) say that the sent values are openings at
their points: `rs1Ra = Rs1Ra(a_reg, r₄)`, `rs2Ra = Rs2Ra(a_reg, r₄)`, `rdWa = RdWa(a_reg, r₄)`,
`registersVal = RegVal(a_reg, p, r₄)`, `ramRa = RamRa(a_ram, r₄)`,
`ramVal = RamVal_{γ_p}(a_ram, p, r₄)` and `ramFinal = RamFinal(a_ram, p)`, where `RamVal_{γ_p}`
is the RAM state with the protection term of `γ_p` (`Tables.protectedRamVal`). The address rounds
also bind the digit variables of the RAM chunks, so they reduce the mirror claim, a side family
of the batch (`readMirror`, `Memory/Mirror.lean`), to the claim that each residual vanishes at
`r₃` and the chunk's slice of `a_ram` (`RamMirrorPending`), which `reduce.cycles` consumes.

This file covers RV64I with a public program: no continuation, register pairs, ports or private
inputs.

## Main definitions

* `ReadInput`, `ReadValues`, `ReadOutput`: the input claims, the sent values and the output
  claims; `InputHolds`, `readOutputLanguage`, `trueValues`: the true input and output claims.
* `protectedResidual`, `outputResidual`, `registerPoint`: the residuals of the input claims and
  the register point `a_reg`.
* `ReadDraws`, `ReadPoint`, `ReadStageOutput`, `ReadMember`: the draws before the batch, the batch
  point, the output and the members; `ReadMember.window`, `ReadMember.summand`: each member's
  rounds and its polynomial, a product of three multilinear extensions on its window.
* `ReadSumsHold`: the claims after the draws, that each member's claim equals its sum over the
  cube, which `Memory/ReadCert.lean` computes as table values.
* `readDraw`, `readBatch`, `readMirror`: the draw, the batch and the mirror claim on the batch.
* `memoryReadStage`, `memoryRead`, `readTranscript`: the stage, its block and its transcript.

## Main statements

* `memoryReadStage_pre`, `memoryReadStage_post`: the stage's input and output claims.
* `memoryReadStage_errBound`: the stage's error is `(4a + 3t + 1) / |F|`.
* `memoryRead_eq_script`: the block is the script of the stage, by `rfl`.
* `eval_memoryRead`: the verifier's checks on a full transcript, in transcript order.

`Memory/ReadCert.lean` certifies the stage (`memoryReadStage_cert`).

## Implementation notes

Here `γ 0`, `γ 1`, `γ 2` are Rust's `rs1`, `rs2`, `rd` coefficients, in draw order. Rust draws
`τ` in a first phase and `γ`, `γ_p` in a second;
here they are one draw of a triple. Apart from the grinding nonces, which this model omits, no
prover message falls between the three draws, and a uniform triple has the distribution of three
uniform draws. `from_upstream` rejects read claims that do not share one bit point and one cycle
point, which `ReadInput` absorbs by holding one `p` and one `r₃`, and a bit point other than that
of `router.slots`, which the composition absorbs by taking `p` from `router.slots`. Rust's result
also carries `protection_weight = γ_p C̃(a_ram)`, where `C` is the indicator of the protected RAM
words (`Tables.protectedMask`), and the output check's evaluation of the public inputs, both
functions of the output claims and the public program. Rust draws the batching coefficients one
scalar per member in sequence (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
lines 724-728), and the model draws them as one uniform function `β : ReadMember → F`; no prover
message falls between the scalar draws, so the two have the same distribution.

The tables read the public rows `rows`, by default the program's rows `mem.pub`. The RV64IM
tail passes the configured rows, as Rust reads one set of public rows.

## References

* `sections/04_piop.tex`, batch 3.
* `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` (lines 379-431):
  `upstream_batch` draws the output point `τ` (line 351), `finish_read` draws `γ` (lines 131-133)
  and `RamProtection::draw` draws `γ_p` (line 191, with no ports); `RamProtection::output`
  (lines 237-254).
* `crates/binary-jolt-verifier/src/stages/memory/read/mod.rs::MemoryReadBatchSumchecks`
  (lines 24-31), the batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (MLE)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (mem : MemoryView)

/-! ## The claims -/

/-- **The input claims of `memory.read`**: the bit point `p` of `router.slots`, the cycle point
`r₃` of `router.cycles`, and the read claims of `router.cycles` at `(p, r₃)`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280) -/
structure ReadInput where
  /-- The bit point `p`, the first six coordinates of the point of `router.slots`. -/
  p : Fin 6 → F128
  /-- The cycle point `r₃`. -/
  r₃ : Fin mem.logT → F128
  /-- The claimed value of `Rs1(p, r₃)`. -/
  rs1Value : F128
  /-- The claimed value of `Rs2(p, r₃)`. -/
  rs2Value : F128
  /-- The claimed value of `RdPre(p, r₃)`. -/
  rdPreValue : F128
  /-- The claimed value of `RamRead(p, r₃)`. -/
  ramReadValue : F128

/-- **The seven values that `memory.read` sends**, in wire order.
`crates/binary-jolt-verifier/src/proof/values.rs::ReadCheckingValues` (lines 4-15), without the
register-pair and port values, which RV64I does not send -/
@[ext]
structure ReadValues where
  /-- `rs1_ra`. -/
  rs1Ra : F128
  /-- `rs2_ra`. -/
  rs2Ra : F128
  /-- `rd_wa`. -/
  rdWa : F128
  /-- `registers_val`. -/
  registersVal : F128
  /-- `ram_ra`. -/
  ramRa : F128
  /-- `ram_val`, the protected RAM state. -/
  ramVal : F128
  /-- `ram_final`. -/
  ramFinal : F128

/-- **The output claims of the batch**: the bit point `p`, the batch point `(a_ram, r₄)`, the
protection coefficient `γ_p` and the sent values. The protection weight that Rust's result
also carries is a function of these and the public program.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::Output` (lines 48-60) -/
structure ReadOutput where
  /-- The bit point `p`. -/
  p : Fin 6 → F128
  /-- The address point `a_ram`, the first `a` round challenges. -/
  aRam : Fin mem.logKRam → F128
  /-- The cycle point `r₄`, the last `t` round challenges. -/
  r₄ : Fin mem.logT → F128
  /-- The protection coefficient `γ_p`, which `ramVal` carries. -/
  γp : F128
  /-- The sent values. -/
  values : ReadValues

variable {mem}

variable (mem) in
/-- **The protected-write residual** `P[i, j] = (∑_k RamRa[k, j] C[k]) Store[j] Inc[i, j]`, with
`C` the mask of the protected RAM words (`Tables.protectedMask`). It vanishes at every bit `i`
and cycle `j` exactly when no store writes a protected word with a nonzero increment. The RAM
member carries it with the coefficient `γ_p`. No earlier stage produces the claim
`P(p, r₃) = 0`: Rust's input claim of RAM read checking is the read value of `router.cycles` alone
(`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:117-126`), and the verifier draws
`γ_p` after it (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:191-211`). The
claim is true of an honest trace, in which no store changes a protected word, and a nonzero
`P(p, r₃)` passes the RAM claim with probability at most `1 / |F|`.
`crates/binary-jolt-kernels/src/ram/protection.rs::Protection` (lines 11-17) -/
def MemoryView.protectedResidual (bits : mem.BitTable) (bit : Fin 64)
    (cycle : Fin (2 ^ mem.logT))
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  (∑ k, Tables.ramRa mem.widths (bitsField bits) k cycle *
      Tables.protectedMask mem.protectedWords k) *
    Tables.store mem.widths (bitsField bits) rows cycle *
      Tables.incTable (bitsField bits) bit cycle

variable (mem) in
/-- **The output residual at the bit point `p`**:
`IoMask(k) (RamFinal(k, p) + ValIo(k, p))` at the RAM word `k`. It vanishes at every word when
the final RAM agrees with the public outputs on the I/O region. -/
def MemoryView.outputResidual (bits : mem.BitTable) (p : Fin 6 → F128)
    (k : Fin (2 ^ mem.logKRam))
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  Tables.ioMask mem.widths rows k * mleAt p fun bit =>
    Tables.ramFinal mem.widths (bitsField bits) rows k bit +
      Tables.valIo mem.widths rows k bit

/-- **The input claims hold** for the witness `bits`: the read claims are the tables
`Tables.rs1`, `Tables.rs2`, `Tables.rdPre` and `Tables.ramRead` at `(p, r₃)`, the
protected-write residual vanishes at `(p, r₃)`, and the output residual at `p` vanishes at every
RAM word. -/
structure InputHolds (x : ReadInput mem) (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop where
  /-- `rs1 = Rs1(p, r₃)`. -/
  rs1 : x.rs1Value =
    twoPartValue x.p x.r₃ (Tables.rs1 mem.widths (bitsField bits) rows)
  /-- `rs2 = Rs2(p, r₃)`. -/
  rs2 : x.rs2Value =
    twoPartValue x.p x.r₃ (Tables.rs2 mem.widths (bitsField bits) rows)
  /-- `rdPre = RdPre(p, r₃)`. -/
  rdPre : x.rdPreValue =
    twoPartValue x.p x.r₃ (Tables.rdPre mem.widths (bitsField bits) rows)
  /-- `ramRead = RamRead(p, r₃)`. -/
  ramRead : x.ramReadValue =
    twoPartValue x.p x.r₃ (Tables.ramRead mem.widths (bitsField bits) rows)
  /-- `P(p, r₃) = 0`. -/
  protectedWrites : twoPartValue x.p x.r₃ (mem.protectedResidual bits · · rows) = 0
  /-- `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` at every RAM word `k`. -/
  outputs : ∀ k, mem.outputResidual bits x.p k rows = 0

variable (mem) in
/-- **The register point** `a_reg`: the top five coordinates of `a_ram`, `a ≥ 5` by admission. -/
abbrev MemoryView.registerPoint (aRam : Fin mem.logKRam → F128) : Fin 5 → F128 :=
  fun i => aRam (Fin.cast (Nat.sub_add_cancel mem.ramFive)
    (Fin.natAdd (mem.logKRam - 5) i))

variable (mem) in
/-- **The true values of the openings** for the witness `bits`, the bit point `p`, the
coefficient `γ_p` and the batch point `(a_ram, r₄)`: `rs1Ra`, `rs2Ra` and `rdWa` at
`(a_reg, r₄)`, `registersVal` at `(a_reg, p, r₄)`, `ramRa` at `(a_ram, r₄)`, `ramVal` (the
protected state `Tables.protectedRamVal`) at `(a_ram, p, r₄)` and `ramFinal` at `(a_ram, p)`.
These are the honest prover's messages.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::Output` (lines 48-60) -/
def MemoryView.trueValues (bits : mem.BitTable) (p : Fin 6 → F128) (γp : F128)
    (aRam : Fin mem.logKRam → F128) (r₄ : Fin mem.logT → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    ReadValues :=
  let table := bitsField bits
  let aReg := mem.registerPoint aRam
  ⟨twoPartValue aReg r₄ (Tables.rs1Ra mem.widths table rows),
    twoPartValue aReg r₄ (Tables.rs2Ra mem.widths table rows),
    twoPartValue aReg r₄ (Tables.rdWa mem.widths table rows),
    threePartValue aReg p r₄ (Tables.regVal mem.widths table rows),
    twoPartValue aRam r₄ (Tables.ramRa mem.widths table),
    threePartValue aRam p r₄
      (Tables.protectedRamVal mem.widths table rows mem.protectedWords γp),
    twoPartValue aRam p (Tables.ramFinal mem.widths table rows)⟩

variable (mem) in
/-- **The true output claims**: the sent values are the true openings at their points
(`trueValues`). -/
def readOutputLanguage
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Set (ReadOutput mem × mem.BitTable) :=
  {y | y.1.values = mem.trueValues y.2 y.1.p y.1.γp y.1.aRam y.1.r₄ rows}

variable (mem)

section Batch

/-- **The challenges drawn before the batch**, in transcript order. -/
structure ReadDraws where
  /-- The output-check point `τ`, drawn in `from_upstream`. -/
  τ : Fin mem.logKRam → F128
  /-- The coefficients `γ₀, γ₁, γ₂` of the reads of `rs1`, `rs2` and `rd`, drawn in
  `finish_read`. -/
  γ : Fin 3 → F128
  /-- The protection coefficient `γ_p`, drawn in `RamProtection::draw`. -/
  γp : F128

/-- The draws are the triple `(τ, γ, γ_p)`. -/
def ReadDraws.equiv :
    (Fin mem.logKRam → F128) × (Fin 3 → F128) × F128 ≃ ReadDraws mem where
  toFun d := ⟨d.1, d.2.1, d.2.2⟩
  invFun d := (d.τ, d.γ, d.γp)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The verifier draws the triple `(τ, γ, γ_p)` uniformly. -/
instance : SampleableType (ReadDraws mem) :=
  .ofEquiv (ReadDraws.equiv mem)

/-- **The batch point** `(a_ram, r₄)`. -/
structure ReadPoint where
  /-- The address point `a_ram`, the first `a` round challenges. -/
  aRam : Fin mem.logKRam → F128
  /-- The cycle point `r₄`, the last `t` round challenges. -/
  r₄ : Fin mem.logT → F128

/-- **The output claims of the stage**: the openings and the cycle point `r₃` of the input claims,
at which the mirror claim sets the cycle variables. -/
structure ReadStageOutput where
  /-- The bit point, the batch point, `γ_p` and the sent values. -/
  openings : ReadOutput mem
  /-- The cycle point `r₃`. -/
  r₃ : Fin mem.logT → F128

/-- **The three members of the batch**, in the order of the Rust batch. -/
inductive ReadMember
  /-- Registers read checking. -/
  | registers
  /-- RAM read checking. -/
  | ram
  /-- The RAM output check. -/
  | output
  deriving DecidableEq

/-- The members form a finite type, as `BatchSpec.Member` asks. -/
instance : Fintype ReadMember :=
  ⟨{.registers, .ram, .output}, fun m => by cases m <;> simp⟩

/-- A sum over the members is the sum of its terms. -/
theorem ReadMember.sum_univ {M : Type} [AddCommMonoid M] (f : ReadMember → M) :
    ∑ m, f m = f .registers + f .ram + f .output := by
  rw [show (Finset.univ : Finset ReadMember) = {.registers, .ram, .output} from rfl]
  simp [add_assoc]

/-- **The rounds in which each member is bound.** The registers member reads only the top five
address coordinates, so it is bound in rounds `a − 5` to `a + t − 1`; the RAM member is bound in
all rounds, and the output check in the `a` address rounds.
`crates/binary-jolt-verifier/src/proof.rs::DimensionedRelation::point_offset` (lines 273-280),
`crates/binary-jolt-verifier/src/stages/memory/read/ram_output_check.rs::point_offset`
(lines 195-203) -/
def ReadMember.window : ReadMember → MemberWindow (mem.logKRam + mem.logT)
  | .registers => .range (mem.logKRam - 5) (5 + mem.logT)
      (by have : 5 ≤ mem.logKRam := mem.ramFive; omega)
  | .ram => .full
  | .output => .range 0 mem.logKRam (by omega)

/-- The registers member is idle exactly in the low `a − 5` address rounds. -/
theorem ReadMember.mem_idle_registers {j : Fin (mem.logKRam + mem.logT)} :
    j ∈ (ReadMember.window mem .registers).idle ↔ j.val < mem.logKRam - 5 := by
  have : 5 ≤ mem.logKRam := mem.ramFive
  rw [ReadMember.window, MemberWindow.mem_idle_range]
  omega

/-- The output check is idle exactly in the `t` cycle rounds. -/
theorem ReadMember.mem_idle_output {j : Fin (mem.logKRam + mem.logT)} :
    j ∈ (ReadMember.window mem .output).idle ↔ mem.logKRam ≤ j.val := by
  rw [ReadMember.window, MemberWindow.mem_idle_range]
  omega

variable {mem}

variable (mem) in
/-- **The factor tables of the registers member** at the register `k` and the cycle `j`:
`eq(r₃, j)`, `γ₀ Rs1Ra[k, j] + γ₁ Rs2Ra[k, j] + γ₂ RdWa[k, j]` and `RegVal[k, p, j]`, the
register state read at the bit point `p`.
`crates/binary-jolt-verifier/src/stages/memory/read/registers_read_checking.rs::derive_output_term`
(line 168) -/
def MemoryView.registersFactors (bits : mem.BitTable) (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γ : Fin 3 → F128) (i : Fin 3) (k : Fin (2 ^ 5)) (j : Fin (2 ^ mem.logT))
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : F128 :=
  let table := bitsField bits
  ![fun _ j => eq r₃ (Protocol.bits j),
    fun k j => γ 0 * Tables.rs1Ra mem.widths table rows k j +
      γ 1 * Tables.rs2Ra mem.widths table rows k j +
      γ 2 * Tables.rdWa mem.widths table rows k j,
    fun k j => mleAt p fun i => Tables.regVal mem.widths table rows k i j] i k j

variable (mem) in
/-- **The factor tables of the RAM member** at the RAM word `k` and the cycle `j`: `eq(r₃, j)`,
`RamRa[k, j]` and the protected state `RamVal_{γ_p}[k, p, j]` read at the bit point `p`.
`crates/binary-jolt-verifier/src/stages/memory/read/ram_read_checking.rs::derive_output_term`
(line 194) -/
def MemoryView.ramFactors (bits : mem.BitTable) (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γp : F128) (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Fin 3 → Fin (2 ^ mem.logKRam) → Fin (2 ^ mem.logT) → F128 :=
  let table := bitsField bits
  ![fun _ j => eq r₃ (Protocol.bits j), fun k j => Tables.ramRa mem.widths table k j,
    fun k j => mleAt p fun i =>
      Tables.protectedRamVal mem.widths table rows mem.protectedWords γp k i j]

variable (mem) in
/-- **The factor tables of the output check** at the RAM word `k`: `eq(τ, k)`, `IoMask[k]` and
`RamFinal[k, p] + ValIo[k, p]` read at the bit point `p`.
`crates/binary-jolt-verifier/src/stages/memory/read/ram_output_check.rs::derive_output_term`
(line 134) -/
def MemoryView.outputFactors (bits : mem.BitTable) (p : Fin 6 → F128) (τ : Fin mem.logKRam → F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Fin 3 → Fin (2 ^ mem.logKRam) → F128 :=
  ![fun k => eq τ (Protocol.bits k), fun k => Tables.ioMask mem.widths rows k,
    fun k => mleAt p fun i => Tables.ramFinal mem.widths (bitsField bits) rows k i +
      Tables.valIo mem.widths rows k i]

/-- **The polynomial of each member on its window**: the product of the multilinear extensions
of its factor tables. The registers member's window has the five register coordinates,
then the `t` cycle coordinates; the RAM member's, the `a` address coordinates, then the cycle
coordinates; the output check's, the address coordinates. -/
def ReadMember.summand (x : WithValue (ReadInput mem) (ReadDraws mem))
    (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (m : ReadMember) → MvPolynomial (Fin (ReadMember.window mem m).len) F128
  | .registers =>
    ∏ i, MLE (twoPart (mem.registersFactors bits x.claims.p x.claims.r₃ x.value.γ i · · rows))
  | .ram => ∏ i, MLE (twoPart (mem.ramFactors bits x.claims.p x.claims.r₃ x.value.γp rows i))
  | .output => ∏ i, MLE (onePart (mem.outputFactors bits x.claims.p x.value.τ rows i))

variable (mem)

/-! ## The claims after the draws -/

/-- **The claims after the draws** hold for the witness `bits`: each member's claim equals its sum
over the cube, which `Memory/ReadCert.lean` computes as the table values below
(`cubeSum_registers`, `cubeSum_ram`, `cubeSum_output`). The registers claim
`γ₀ rs1 + γ₁ rs2 + γ₂ rdPre` is the same combination of `Rs1(p, r₃)`, `Rs2(p, r₃)` and
`RdPre(p, r₃)`, the RAM claim `ramRead` is `RamRead(p, r₃) + γ_p P(p, r₃)`, and the output
residual vanishes at `τ`. -/
structure ReadSumsHold (x : WithValue (ReadInput mem) (ReadDraws mem))
    (bits : mem.BitTable)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) : Prop where
  /-- `γ₀ rs1 + γ₁ rs2 + γ₂ rdPre = γ₀ Rs1(p, r₃) + γ₁ Rs2(p, r₃) + γ₂ RdPre(p, r₃)`. -/
  registers : x.value.γ 0 * x.claims.rs1Value + x.value.γ 1 * x.claims.rs2Value +
      x.value.γ 2 * x.claims.rdPreValue =
    x.value.γ 0 * twoPartValue x.claims.p x.claims.r₃
        (Tables.rs1 mem.widths (bitsField bits) rows) +
      x.value.γ 1 * twoPartValue x.claims.p x.claims.r₃
        (Tables.rs2 mem.widths (bitsField bits) rows) +
      x.value.γ 2 * twoPartValue x.claims.p x.claims.r₃
        (Tables.rdPre mem.widths (bitsField bits) rows)
  /-- `ramRead = RamRead(p, r₃) + γ_p P(p, r₃)`. -/
  ram : x.claims.ramReadValue =
    twoPartValue x.claims.p x.claims.r₃
        (Tables.ramRead mem.widths (bitsField bits) rows) +
      x.value.γp * twoPartValue x.claims.p x.claims.r₃ (mem.protectedResidual bits · · rows)
  /-- `∑_k eq(τ, k) IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0`. -/
  output : mleAt x.value.τ (mem.outputResidual bits x.claims.p · rows) = 0

/-! ## The batch -/

variable {O : OracleBundle} (bitsOf : O.Data → mem.BitTable)

/-- **The memory read batch**, over the `a + t` rounds of degree three, on the windows
`ReadMember.window`, from the claims after the draws `ReadSumsHold` (field `Pre`). The members'
claims are `γ₀ rs1 + γ₁ rs2 + γ₂ rdPre`, `ramRead` and `0`, their polynomials are the products of
their factor tables on their windows (`ReadMember.summand`), and their terms are the field
`term` below. The honest prover sends the openings of the module docstring (`trueValues`), and
the output claims say that the sent values are those openings.
`crates/binary-jolt-verifier/src/stages/memory/read/mod.rs::MemoryReadBatchSumchecks`
(lines 24-31); in the same folder, the factors that the verifier derives, `derive_output_term`,
and the terms, `expected_output`, of `registers_read_checking.rs::RegistersReadChecking` (lines 168
and 191), `ram_read_checking.rs::RamReadChecking` (lines 194 and 226) and
`ram_output_check.rs::RamOutputCheck` (lines 134 and 168). The term formulas themselves are
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` (line 194),
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::output_expression` (line 127) and
`crates/binary-jolt-verifier/src/claims/ram/output_check.rs::output_expression` (line 69) -/
def readBatch (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Batch O (WithValue (ReadInput mem) (ReadDraws mem)) (ReadStageOutput mem) where
  Member := ReadMember
  rounds := mem.logKRam + mem.logT
  window := ReadMember.window mem
  degree _ := 3
  degree_pos _ := by omega
  deferred := none
  Points := ReadPoint mem
  SentOut := ReadValues
  points _ r :=
    ⟨fun i => r (Fin.castAdd mem.logT i), fun i => r (Fin.natAdd mem.logKRam i)⟩
  claim x
    | .registers => x.value.γ 0 * x.claims.rs1Value + x.value.γ 1 * x.claims.rs2Value +
        x.value.γ 2 * x.claims.rdPreValue
    | .ram => x.claims.ramReadValue
    | .output => 0
  term x point v
    | .registers => eq x.claims.r₃ point.r₄ *
        (x.value.γ 0 * v.rs1Ra + x.value.γ 1 * v.rs2Ra + x.value.γ 2 * v.rdWa) * v.registersVal
    | .ram => eq x.claims.r₃ point.r₄ * v.ramRa * v.ramVal
    | .output => eq x.value.τ point.aRam *
        mleAt point.aRam (Tables.ioMask mem.widths rows) *
        (v.ramFinal +
          twoPartValue point.aRam x.claims.p (Tables.valIo mem.widths rows))
  makeOutput x point _ v _ := ⟨⟨x.claims.p, point.aRam, point.r₄, x.value.γp, v⟩, x.claims.r₃⟩
  summand x d m := ReadMember.summand x (bitsOf d) rows m
  honestSent x point d := mem.trueValues (bitsOf d) x.claims.p x.value.γp point.aRam point.r₄ rows
  Pre x d := ReadSumsHold mem x (bitsOf d) rows
  Post y d := y.openings.values =
    mem.trueValues (bitsOf d) y.openings.p y.openings.γp y.openings.aRam y.openings.r₄ rows

/-- **The mirror claim as a side family of the batch**, one polynomial per RAM chunk that Rust
tests (`ramMirrorPoly`): the input claim is `RamMirrorRestricted` at `r₃`, the output claim is
`RamMirrorPending` at `r₃` and `a_ram`. The degree is at most two in each address round and zero
in each cycle round (`degreeOf_ramMirrorPoly_le`), within the batch's degree three. -/
def readMirror (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (readBatch mem bitsOf rows).Side {c // c ∈ ramMirrorChunks mem} where
  poly x d := ramMirrorPoly mem x.claims.r₃ (bitsOf d)
  degree_le _ _ j i := (degreeOf_ramMirrorPoly_le mem _ _ j i).trans (by
    show _ ≤ 3; split <;> omega)
  post y d := RamMirrorPending mem y.r₃ y.openings.aRam (bitsOf d)
  post_iff x d r _ _ _ := (ramMirrorPoly_eval_eq_zero_iff mem x.claims.r₃ (bitsOf d) r).symm

/-- The registers member's idle factor is `s_R = ∏_{j < a−5} (1 − (a_ram)_j)`. -/
theorem ReadMember.idleScale_registers (r : Fin (mem.logKRam + mem.logT) → F128) :
    (ReadMember.window mem .registers).idleScale r =
      ∏ j : Fin mem.logKRam with j.val < mem.logKRam - 5, (1 - r (Fin.castAdd _ j)) := by
  have high (i : Fin mem.logT) : ¬ mem.logKRam + i.val < mem.logKRam - 5 := by omega
  rw [MemberWindow.idleScale, ← Finset.univ_inter (MemberWindow.idle _), ← Finset.prod_ite_mem,
    Fin.prod_univ_add, Finset.prod_filter]
  simp only [ReadMember.mem_idle_registers, Fin.val_castAdd, Fin.val_natAdd, high, ite_false,
    Finset.prod_const_one, mul_one]

/-- The output check's idle factor is `s_O = ∏_{i < t} (1 − (r₄)_i)`. -/
theorem ReadMember.idleScale_output (r : Fin (mem.logKRam + mem.logT) → F128) :
    (ReadMember.window mem .output).idleScale r =
      ∏ i, (1 - r (Fin.natAdd mem.logKRam i)) := by
  have low (i : Fin mem.logKRam) : ¬ mem.logKRam ≤ i.val := by omega
  rw [MemberWindow.idleScale, ← Finset.univ_inter (MemberWindow.idle _), ← Finset.prod_ite_mem,
    Fin.prod_univ_add]
  simp only [ReadMember.mem_idle_output, Fin.val_castAdd, Fin.val_natAdd, low, ite_false,
    Nat.le_add_right, ite_true, Finset.prod_const_one, one_mul]

/-- The RAM member is never idle. -/
theorem ReadMember.idleScale_ram (r : Fin (mem.logKRam + mem.logT) → F128) :
    (ReadMember.window mem .ram).idleScale r = 1 :=
  Finset.prod_eq_one fun j hj => ((ReadMember.window mem .ram).mem_idle.mp hj j rfl).elim

end Batch

/-! ## The stage -/

section Block

variable {O : OracleBundle} (bitsOf : O.Data → mem.BitTable)

/-- **The draw of `(τ, γ, γ_p)`**, from the input claims `InputHolds` to the claims after the
draws `ReadSumsHold`, with the mirror claim `RamMirrorRestricted` beside them, which the draw
does not touch. The prover sends nothing and the verifier checks nothing. From false input
claims the draw makes the claims after the draws true with probability at most `a / |F|`: one
false claim suffices, and it passes with probability at most `1 / |F|` through `γ` (registers),
`1 / |F|` through `γ_p` (RAM) or `a / |F|` through `τ` (output), and `a ≥ 5`. -/
def readDraw (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O (ReadInput mem) (WithValue (ReadInput mem) (ReadDraws mem)) :=
  drawStage (ReadDraws mem)
    (fun x d => InputHolds x (bitsOf d) rows ∧ RamMirrorRestricted mem x.r₃ (bitsOf d))
    (fun x d => ReadSumsHold mem x (bitsOf d) rows ∧
      RamMirrorRestricted mem x.claims.r₃ (bitsOf d))
    (mem.logKRam / Fintype.card F128)

/-- **`memory.read`**, from the input claims `InputHolds` and the claim that the mirror
residuals at `r₃` of the RAM chunks that Rust tests are zero (`RamMirrorRestricted`) to the claims
that the sent values are the openings of the module docstring (`readOutputLanguage`) and that
the residuals vanish at `r₃` and the slices of `a_ram` (`RamMirrorPending`). With `e = eq(r₃, r₄)`
and the idle factors `s_R`, `s_O` of the module docstring:

1. The verifier draws `τ ∈ Fᵃ`, `γ = (γ₀, γ₁, γ₂)` and `γ_p` (`readDraw`).
2. It draws the batching coefficients `(β_R, β_M, β_O) = (β .registers, β .ram, β .output)`.
3. The `a + t` rounds of degree three run from the combined claim
   `target₀ = β_R (γ₀ rs1 + γ₁ rs2 + γ₂ rdPre) + β_M ramRead` (the output check's claim is `0`).
   In round `i` the prover sends `gᵢ`, of degree at most three, without its coefficient of `X`;
   the verifier recovers that coefficient from `gᵢ(0) + gᵢ(1) = targetᵢ`, draws `rᵢ` and sets
   `targetᵢ₊₁ = gᵢ(rᵢ)`. The round check therefore holds by construction, and the rounds
   constrain the prover only through the final value. The challenges are the point
   `(a_ram, r₄)` and the last target is the final value `v'`.
4. The prover sends `rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal, ramFinal`.
5. The verifier checks `v' = β_R s_R e (γ₀ rs1Ra + γ₁ rs2Ra + γ₂ rdWa) registersVal +
   β_M e ramRa ramVal + β_O s_O eq(τ, a_ram) IoMask(a_ram) (ramFinal + ValIo(a_ram, p))`.
6. It outputs the claims that the sent values are the openings at their points, and `r₃`.

The mirror claim adds no message and no check. `memoryReadStage_pre` and `memoryReadStage_post`
state the input and output claims; the error is `memoryReadStage_errBound`. -/
def memoryReadStage
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    Stage O (ReadInput mem) (ReadStageOutput mem) :=
  (readDraw mem bitsOf rows).seq ((readBatch mem bitsOf rows).stageWithSide
    (readMirror mem bitsOf rows)) id

/-- **The input claims of `memory.read`**: the input claims hold (`InputHolds`) and the mirror
residuals at `r₃` of the RAM chunks that Rust tests are zero (`RamMirrorRestricted`). -/
theorem memoryReadStage_pre (x : ReadInput mem) (d : O.Data)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryReadStage mem bitsOf rows).Pre x d ↔
      InputHolds x (bitsOf d) rows ∧
        RamMirrorRestricted mem x.r₃ (bitsOf d) :=
  Iff.rfl

/-- **The output claims of `memory.read`**: the sent values are the true openings at their
points (`readOutputLanguage`) and the mirror residuals vanish at `r₃` and the slices of `a_ram`
(`RamMirrorPending`). -/
theorem memoryReadStage_post (y : ReadStageOutput mem) (d : O.Data)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryReadStage mem bitsOf rows).Post y d ↔
      (y.openings, bitsOf d) ∈ readOutputLanguage mem rows ∧
        RamMirrorPending mem y.r₃ y.openings.aRam
          (bitsOf d) :=
  Iff.rfl

/-- **The error of `memory.read`** is `(4a + 3t + 1) / |F|`: `a / |F|` at `(τ, γ, γ_p)`, `1 / |F|`
at `β` and `3 / |F|` at each of the `a + t` rounds of degree three. -/
theorem MemoryView.memoryReadStage_errBound
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryReadStage mem bitsOf rows).errBound =
    (4 * mem.logKRam + 3 * mem.logT + 1 : ℝ≥0∞) /
      Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (readBatch mem bitsOf rows).degree j = 3 := rfl
  have rounds : (readBatch mem bitsOf rows).rounds =
      mem.logKRam + mem.logT := rfl
  simp only [memoryReadStage, Stage.seq, readDraw, drawStage, Batch.stageWithSide,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The block of `memory.read`**: the draw of `(τ, γ, γ_p)`, then the batch. -/
def memoryRead : Choreo.OracleScript (ReadInput mem) O
    (ReadStageOutput mem) O
    (memoryReadStage mem bitsOf).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (readDraw mem bitsOf).script x
    run y, oracles o ← fun _ => (readBatch mem bitsOf).stage.script drawn
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem memoryRead_eq_script :
    memoryRead mem bitsOf = (memoryReadStage mem bitsOf).script :=
  rfl

/-- **The transcript of `memory.read`**, in transcript order: the draws `τ`, `γ`, `γ_p`, the
batching coefficients `β`, the rounds and the sent values. -/
def readTranscript (τ : Fin mem.logKRam → F128) (γ : Fin 3 → F128)
    (γp : F128) (β : ReadMember → F128)
    (rounds : OracleTranscript (readBatch mem bitsOf).roundsSpec)
    (sent : ReadValues) : OracleTranscript (memoryReadStage mem bitsOf).spec :=
  (readDraw mem bitsOf).seqTranscript (input := id)
    (readBatch mem bitsOf).stage ⟨⟨τ, γ, γp⟩, ⟨⟩⟩
    ((readBatch mem bitsOf).transcript β rounds sent)

/-- **The verifier's checks**, in transcript order (steps 1-6 of `memoryReadStage`). On the draws
`τ`, `γ`, `γ_p` and `β`, the rounds and the sent values, the verifier makes the round checks of
the decoded rounds from the combined claim, which give `(a_ram, r₄)` and `v'`, then the terminal
check, and outputs the sent values as the openings at their points, with `r₃`. The round checks
pass on every transcript (`roundChecks_decodeRounds`), so the terminal check is the test.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` (lines 367-416) -/
theorem eval_memoryRead (x : ReadInput mem) (d : O.Data)
    (τ : Fin mem.logKRam → F128) (γ : Fin 3 → F128) (γp : F128)
    (β : ReadMember → F128)
    (rounds : OracleTranscript (readBatch mem bitsOf).roundsSpec)
    (sent : ReadValues) :
    (memoryRead mem bitsOf x).eval d (readTranscript mem bitsOf τ γ γp β rounds sent) =
      let B := readBatch mem bitsOf
      let claim := β .registers * (γ 0 * x.rs1Value + γ 1 * x.rs2Value + γ 2 * x.rdPreValue) +
        β .ram * x.ramReadValue
      let tr := B.decode claim rounds
      let r := B.point tr
      let v' := B.finalValue claim tr
      let a := mem.logKRam
      let aRam : Fin a → F128 := fun i => r (Fin.castAdd mem.logT i)
      let r₄ := fun i => r (Fin.natAdd a i)
      let e := eq x.r₃ r₄
      let s_R := ∏ j : Fin a with j.val < a - 5, (1 - aRam j)
      let s_O := ∏ i, (1 - r₄ i)
      (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' = β .registers * s_R * (e *
              (γ 0 * sent.rs1Ra + γ 1 * sent.rs2Ra + γ 2 * sent.rdWa) * sent.registersVal) +
            β .ram * (e * sent.ramRa * sent.ramVal) +
            β .output * s_O * (eq τ aRam *
              mleAt aRam (Tables.ioMask mem.widths mem.pub) * (sent.ramFinal +
                twoPartValue aRam x.p (Tables.valIo mem.widths mem.pub))))⟩],
        ⟨⟨x.p, aRam, r₄, γp, sent⟩, x.r₃⟩, d) := by
  have split (f : (readBatch mem bitsOf).Member → F128) :
      ∑ m, f m = f .registers + f .ram + f .output :=
    ReadMember.sum_univ f
  rw [memoryRead_eq_script]
  dsimp -zeta only [memoryReadStage, readDraw, readTranscript]
  refine (eval_drawStage_seq (readBatch mem bitsOf) _ x d
    (ReadDraws.mk τ γ γp) β rounds sent).trans ?_
  have output (y) : (readBatch mem bitsOf).claim y .output = 0 := rfl
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    split, output, show (readBatch mem bitsOf).deferred = none from rfl,
    reduceCtorEq, ite_false, ne_eq, not_true_eq_false, false_or, Option.map_none, mul_zero,
    add_zero]
  erw [ReadMember.idleScale_registers, ReadMember.idleScale_ram, ReadMember.idleScale_output]
  rw [mul_one]
  rfl

end Block

/-! ## The helpers over an admitted RV64I proof

A caller stated over `Admitted` passes a bit table or a point, whose type does not determine a
view, so it reads the helpers above through these forms. `outputResidual`, `registerPoint` and
`trueValues` keep their bodies, which callers unfold; each equals the view's helper by `rfl`. -/

section Admitted

open BinaryJoltQed.Verifier (Admitted)

variable {admitted : Admitted}

/-- `MemoryView.protectedResidual` on an admitted RV64I proof. -/
abbrev protectedResidual (bits : BitTable admitted) (bit : Fin 64)
    (cycle : Fin (2 ^ admitted.logT))
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) : F128 :=
  admitted.memoryView.protectedResidual bits bit cycle rows

/-- `MemoryView.outputResidual` on an admitted RV64I proof. -/
def outputResidual (bits : BitTable admitted) (p : Fin 6 → F128)
    (k : Fin (2 ^ admitted.logKRam))
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) : F128 :=
  Tables.ioMask admitted.widths rows k * mleAt p fun bit =>
    Tables.ramFinal admitted.widths (fieldTable bits) rows k bit +
      Tables.valIo admitted.widths rows k bit

/-- `MemoryView.registerPoint` on an admitted RV64I proof. -/
abbrev registerPoint (aRam : Fin admitted.logKRam → F128) : Fin 5 → F128 :=
  fun i => aRam (Fin.cast (Nat.sub_add_cancel admitted.dims.ram.1)
    (Fin.natAdd (admitted.logKRam - 5) i))

/-- `MemoryView.trueValues` on an admitted RV64I proof. -/
def trueValues (bits : BitTable admitted) (p : Fin 6 → F128) (γp : F128)
    (aRam : Fin admitted.logKRam → F128) (r₄ : Fin admitted.logT → F128)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) :
    ReadValues :=
  let table := bitsField bits
  let aReg := registerPoint aRam
  ⟨twoPartValue aReg r₄ (Tables.rs1Ra admitted.widths table rows),
    twoPartValue aReg r₄ (Tables.rs2Ra admitted.widths table rows),
    twoPartValue aReg r₄ (Tables.rdWa admitted.widths table rows),
    threePartValue aReg p r₄ (Tables.regVal admitted.widths table rows),
    twoPartValue aRam r₄ (Tables.ramRa admitted.widths table),
    threePartValue aRam p r₄
      (Tables.protectedRamVal admitted.widths table rows admitted.protectedWords γp),
    twoPartValue aRam p (Tables.ramFinal admitted.widths table rows)⟩

/-- `outputResidual` is the helper of the admitted proof's view. -/
theorem outputResidual_eq (bits : BitTable admitted) (p : Fin 6 → F128)
    (k : Fin (2 ^ admitted.logKRam)) (rows : Tables.PublicRows admitted.logKRam
      admitted.logKBytecode) :
    outputResidual bits p k rows = admitted.memoryView.outputResidual bits p k rows :=
  rfl

/-- `registerPoint` is the helper of the admitted proof's view. -/
theorem registerPoint_eq (aRam : Fin admitted.logKRam → F128) :
    registerPoint aRam = admitted.memoryView.registerPoint aRam :=
  rfl

/-- `trueValues` is the helper of the admitted proof's view. -/
theorem trueValues_eq (bits : BitTable admitted) (p : Fin 6 → F128) (γp : F128)
    (aRam : Fin admitted.logKRam → F128) (r₄ : Fin admitted.logT → F128)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode) :
    trueValues bits p γp aRam r₄ rows = admitted.memoryView.trueValues bits p γp aRam r₄ rows :=
  rfl

variable (admitted) in
/-- `MemoryView.memoryReadStage_errBound` on an admitted RV64I proof: the error of `memory.read`
is `(4a + 3t + 1) / |F|`. -/
theorem memoryReadStage_errBound {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) :
    (memoryReadStage admitted bitsOf rows).errBound =
      (4 * admitted.logKRam + 3 * admitted.logT + 1 : ℝ≥0∞) / Fintype.card F128 :=
  MemoryView.memoryReadStage_errBound admitted bitsOf rows

end Admitted

end BinaryJoltQed.Piop.Stages
