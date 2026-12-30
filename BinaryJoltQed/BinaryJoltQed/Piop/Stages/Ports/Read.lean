import BinaryJoltQed.Piop.Stages.Memory.Read
import BinaryJoltQed.Piop.Stages.Ports.Memory

/-!
# `memory.read` with port families

With port families (`PortMemoryHooks`) the RAM checks of `memory.read` also read RAM through the
ports. Each accessor `P` opens its read-address table `RA_P` and each writer its write table
`WA_P`; RAM before each cycle is `RamVal⁺ = portRamVal`, the native state plus the earlier port
writes, and the final RAM is `RamFinal⁺ = portRamFinal`. Over `memoryReadStage`
(`Memory/Read.lean`) the stage changes in four places:

* the input claims gain the virtual read `c_mem` of `router.slots`, the claim
  `c_mem = Σ_P Σ_{k,j} RA_P[k, j] RamVal⁺(k, p, j)` (`readVirtualRead`), and the claim that the port
  reads miss the native protected stores at the bit point, `E(p) = 0` (`readOverlap`);
* the draw also takes the writer address `q ∈ Fᵃ`, only with a store family, and the virtual-read
  fold `γ_mem`, only with a virtual reader. The joint draw is `(τ, γ, q, γ_p, γ_mem)`;
* the RAM member's claim is `ramRead + γ_mem c_mem` and its polynomial gains the port reads
  `γ_mem Σ_P RA_P[k, j] · RamVal⁺_{γ_p}[k, p, j]` and, with a store family, the protected port
  writes `γ_p eq(q, k) eq(r₃, j) C[k] WA[k, p, j]`, with `WA = Σ_P WA_P`;
* the prover also sends `port_ra[i] = γ_mem RA_i(a_ram, r₄)` per accessor and, with a store
  family, `port_wa[w] = WA_w(a_ram, p, r₄)` per writer.

After the draws the RAM claim reads (`PortSumsHold.ram`)

`ramRead + γ_mem c_mem = RamRead⁺(p, r₃) + γ_p B + γ_mem (V(p) + γ_p E(p))`,

with `B = P(p, r₃)` without a store family and `B = Σ_k eq(q, k) (P(p, r₃) + C[k] WA(k, p, r₃))`
with one (`readProtectionValue`). The overlap `E(p)` enters with the product `γ_p γ_mem`
(`sum_portRa_mul_protected`), so the draws test a polynomial of degree two in `(γ_p, γ_mem)`: one
joint draw lets a false RAM claim pass with probability at most `2 / |F|` without a store family
and `(a + 1) / |F|` with one, where the writer address `q` adds the degree `a`. Since `a ≥ 5`
(`MemoryView.ramFive`, from `check_layout`'s `RamExponentTooSmall` at
`crates/binary-jolt-verifier/src/statement.rs:610-612`), the draw's error is `a / |F|` without a
store family and `(a + 1) / |F|` with one (`Ports/ReadCert.lean`).

The batch keeps the three members, the `a + t` rounds of degree three and the mirror side
family of `memoryReadStage`. The registers member is unchanged.

## Scope

The draws follow Rust's `RamProtection::draw`
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:190-209`): the writer address `q`
only with a store family, and the fold `γ_mem` and the virtual read `c_mem` only when a family
reads virtually (`PortMemoryHooks.readsVirtually`). Without a port family `q` and `γ_mem` have no
coordinates, so the draw has the distribution of the draw `(τ, γ, γ_p)` of `memoryReadStage` (see
the implementation notes); no lemma here states that equivalence. Here the read-address hooks do
not depend on the stage's input; `memoryReadPortsIndexedStage` (`Ports/IndexedHooks.lean`) runs
this batch at the hooks of each input's port input and bit point.

## Main definitions

* `readPortRam`, `readPortRamRead`, `readVirtualRead`, `readOverlap`, `readProtectionResidual`,
  `readPortOutputResidual`: the RAM state and the residuals with the port writes.
* `ReadPortsInput`, `PortInputHolds`, `ReadPortsDraws`, `PortSumsHold`: the input claims, the
  draws and the claims after the draws.
* `ReadPortsValues`, `ReadPortsOutput`, `readPortTrueValues`, `readHonestRa`, `readHonestWa`:
  the sent values, the output and the true openings.
* `readPortsBatch`, `readPortsMirror`, `readPortsDraw`, `memoryReadPortsStage`: the batch, its
  mirror side family, the draw and the stage.
* `memoryReadPorts`, `readPortsTranscript`: the stage as a block and its transcript.
* `readPortsCombinedClaim`, `readPortsTerminalValue`: the claim the rounds start from and the
  value the terminal check compares the final value with.

## Main statements

* `memoryReadPortsStage_pre`, `memoryReadPortsStage_post`: the stage's claims.
* `memoryReadPortsStage_errBound`: the error is `(4a + 3t + 1 + [store]) / |F|`.
* `eval_memoryReadPorts`: the verifier's checks, the round checks from `readPortsCombinedClaim`
  and the terminal check `v' = readPortsTerminalValue`.

## Implementation notes

The occupancy is the hooks `H` (the accessors and the writers) and `hasStore`, which decides
whether `q` is drawn and the writes are sent and checked. The straddle plan has one accessor per
occupied family, since a straddling store also reads its old words
(`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::old_word`,
lines 107-110), and one writer, the store family, exactly when `hasStore`. The model draws
`γ_mem`, and the input carries `c_mem`, exactly when some family reads virtually
(`PortMemoryHooks.readsVirtually`, an accessor exists), which every straddle family does. The
writer address `q` has `cond hasStore a 0` coordinates and the fold `cond virtual 1 0`, so
without a store family the draw has the distribution of `(τ, γ, γ_p, γ_mem)` and without any
family that of `(τ, γ, γ_p)`, as in Rust.

## References

* `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`
  (lines 167-215): the phase `RamProtect` draws `q` (only with a writer), `γ_p` and `γ_mem`;
  `finish_read` (lines 120-147) draws `γ` before it, and `upstream_batch` draws `τ` (line 351).
* `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
  (lines 53-146): the input `read + γ_mem c_mem` (lines 117-125) and the terminal with
  `Σ_P port_ra[P] · ramVal` and `eq(r₃, r₄) γ_p eq(q, a_ram) C̃(a_ram) Σ_P port_wa[P]`
  (`port_output`, lines 72-89).
* `crates/binary-jolt-verifier/src/proof/ports.rs::ReadPortValues` (lines 32-37): the sent port
  values, `ra` then `wa`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (MLE)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {mem : MemoryView} {O : OracleBundle}

/-! ## The tables with the port writes -/

section Tables

variable (H : PortMemoryHooks O mem.logKRam mem.logT) (bits : mem.BitTable)
  (d : O.Data)

/-- **RAM before each cycle with the port writes**, `RamVal⁺ = RamVal + Σ_{ℓ<j} WA[k, i, ℓ]`. -/
def readPortRam : Fin (2 ^ mem.logKRam) → Fin 64 → Fin (2 ^ mem.logT) → F128 :=
  portRamVal H (Tables.ramVal mem.widths (bitsField bits) mem.pub) d

/-- **The protected state with the port writes**, `RamVal⁺ + γ_p C[k] Store[j] Inc[i, j]`, the
table that Rust opens as `RamVal` (`Tables.protectedRamVal` without ports). -/
def readPortProtected (γp : F128) (k : Fin (2 ^ mem.logKRam)) (bit : Fin 64)
    (cycle : Fin (2 ^ mem.logT)) : F128 :=
  readPortRam H bits d k bit cycle + γp * Tables.protectedMask mem.protectedWords k *
    Tables.store mem.widths (bitsField bits) mem.pub cycle *
      Tables.incTable (bitsField bits) bit cycle

/-- **The native read with the port writes**, `RamRead⁺[i, j] = Σ_k RamRa[k, j] RamVal⁺[k, i, j]`.
-/
def readPortRamRead (bit : Fin 64) (cycle : Fin (2 ^ mem.logT)) : F128 :=
  ∑ k, Tables.ramRa mem.widths (bitsField bits) k cycle * readPortRam H bits d k bit cycle

/-- **The virtual read at the bit point `p`**, `V(p) = Σ_P Σ_{k,j} RA_P[k, j] RamVal⁺(k, p, j)`,
the true value of `c_mem`. -/
def readVirtualRead (p : Fin 6 → F128) : F128 :=
  ∑ i, ∑ k, ∑ cycle, H.portRa i d k cycle * mleAt p fun bit => readPortRam H bits d k bit cycle

/-- **The overlap at the bit point `p`**, `E(p)`, the coefficient of `γ_p γ_mem` in the RAM
claim (`portOverlapValue` of the native protected stores). -/
def readOverlap (p : Fin 6 → F128) : F128 :=
  portOverlapValue H (Tables.protectedMask mem.protectedWords)
    (Tables.store mem.widths (bitsField bits) mem.pub)
    (Tables.incTable (bitsField bits)) d p

/-- **The combined protection residual at word `k`**, `P(p, r₃) + C[k] WA(k, p, r₃)`
(`combinedProtectionResidual` of the native residual `protectedResidual`). -/
def readProtectionResidual (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (k : Fin (2 ^ mem.logKRam)) : F128 :=
  combinedProtectionResidual H (mem.protectedResidual bits)
    (Tables.protectedMask mem.protectedWords) d p r₃ k

/-- **The protection claim**: without a store family the native residual vanishes at `(p, r₃)`;
with one, the combined residual vanishes at `(p, r₃)` at every word. -/
def ReadProtectionHolds (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) : Bool → Prop
  | false => twoPartValue p r₃ (mem.protectedResidual bits) = 0
  | true => ∀ k, readProtectionResidual H bits d p r₃ k = 0

/-- **The coefficient `B` of `γ_p` in the RAM claim**: `P(p, r₃)` without a store family, and
`Σ_k eq(q, k) (P(p, r₃) + C[k] WA(k, p, r₃))` with one. -/
def readProtectionValue (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) :
    (hasStore : Bool) → (Fin (cond hasStore mem.logKRam 0) → F128) → F128
  | false, _ => twoPartValue p r₃ (mem.protectedResidual bits)
  | true, q => mleAt q (readProtectionResidual H bits d p r₃)

/-- **The output residual with the port writes**, `IoMask(k) (RamFinal⁺(k, p) + ValIo(k, p))`. -/
def readPortOutputResidual (p : Fin 6 → F128) (k : Fin (2 ^ mem.logKRam)) : F128 :=
  Tables.ioMask mem.widths mem.pub k * mleAt p fun bit =>
    portRamFinal H (Tables.ramFinal mem.widths (bitsField bits) mem.pub) d k bit +
      Tables.valIo mem.widths mem.pub k bit

end Tables

/-! ## The claims -/

/-- **Some port family reads its old words virtually**: there is an accessor. Exactly then
`router.slots` sends the virtual read `c_mem` and `memory.read` draws the fold `γ_mem`.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`
(lines 356-378) accepts `c_mem` exactly when a family reads virtually, and
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`
(lines 190-209) draws the fold only when `c_mem` was read. -/
def PortMemoryHooks.readsVirtually {a t : ℕ} (H : PortMemoryHooks O a t) : Bool :=
  decide (H.accessors ≠ 0)

variable (mem) in
/-- **The input claims of `memory.read` with ports**: those of `memoryReadStage` and, when a
family reads virtually (`virtual`), the virtual read `c_mem` of `router.slots`.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`
(lines 356-378) -/
structure ReadPortsInput (virtual : Bool) where
  /-- The input claims of `memoryReadStage`. -/
  base : ReadInput mem
  /-- The claimed virtual read `c_mem`, one value with a virtual reader and none without. -/
  virtualRead : Fin (cond virtual 1 0) → F128

/-- **The claimed virtual read** `c_mem`, zero when no family reads virtually. -/
def ReadPortsInput.cMem {virtual : Bool} (x : ReadPortsInput mem virtual) : F128 :=
  ∑ i, x.virtualRead i

section Claims

variable (H : PortMemoryHooks O mem.logKRam mem.logT) (hasStore : Bool)

/-- **The input claims hold**: the register reads as in `InputHolds`, the native read with the
port writes, the virtual read, the overlap, the protection claim and the output residual with
the port writes. -/
structure PortInputHolds (x : ReadPortsInput mem H.readsVirtually) (bits : mem.BitTable)
    (d : O.Data) : Prop where
  /-- `rs1 = Rs1(p, r₃)`. -/
  rs1 : x.base.rs1Value =
    twoPartValue x.base.p x.base.r₃ (Tables.rs1 mem.widths (bitsField bits) mem.pub)
  /-- `rs2 = Rs2(p, r₃)`. -/
  rs2 : x.base.rs2Value =
    twoPartValue x.base.p x.base.r₃ (Tables.rs2 mem.widths (bitsField bits) mem.pub)
  /-- `rdPre = RdPre(p, r₃)`. -/
  rdPre : x.base.rdPreValue =
    twoPartValue x.base.p x.base.r₃ (Tables.rdPre mem.widths (bitsField bits) mem.pub)
  /-- `ramRead = RamRead⁺(p, r₃)`. -/
  ramRead : x.base.ramReadValue = twoPartValue x.base.p x.base.r₃ (readPortRamRead H bits d)
  /-- `c_mem = V(p)`. -/
  cMem : x.cMem = readVirtualRead H bits d x.base.p
  /-- `E(p) = 0`. -/
  overlap : readOverlap H bits d x.base.p = 0
  /-- The protection claim. -/
  protection : ReadProtectionHolds H bits d x.base.p x.base.r₃ hasStore
  /-- `IoMask(k) (RamFinal⁺(k, p) + ValIo(k, p)) = 0` at every RAM word `k`. -/
  outputs : ∀ k, readPortOutputResidual H bits d x.base.p k = 0

variable (mem) in
/-- **The draws before the batch**, in transcript order: `τ`, `γ`, the writer address `q` (with
`a` coordinates with a store family, none without), `γ_p` and the virtual-read fold `γ_mem`
(one value with a virtual reader, none without). Without a port family the draws are
`(τ, γ, γ_p)`, as Rust draws only `γ_p` in `RamProtection::draw` on an empty plan
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:190-195`). -/
structure ReadPortsDraws (virtual hasStore : Bool) where
  /-- The output-check point `τ`. -/
  τ : Fin mem.logKRam → F128
  /-- The register coefficients `γ₀, γ₁, γ₂`. -/
  γ : Fin 3 → F128
  /-- The writer address `q`. -/
  q : Fin (cond hasStore mem.logKRam 0) → F128
  /-- The protection coefficient `γ_p`. -/
  γp : F128
  /-- The virtual-read fold `γ_mem`, drawn only with a virtual reader. -/
  fold : Fin (cond virtual 1 0) → F128

/-- **The virtual-read fold** `γ_mem`, zero when it is not drawn. -/
def ReadPortsDraws.γmem {virtual hasStore : Bool} (d : ReadPortsDraws mem virtual hasStore) :
    F128 :=
  ∑ i, d.fold i

variable (mem) in
/-- The draws are the tuple `(τ, γ, q, γ_p, γ_mem)`. -/
def ReadPortsDraws.equiv (virtual : Bool) :
    (Fin mem.logKRam → F128) × (Fin 3 → F128) ×
        (Fin (cond hasStore mem.logKRam 0) → F128) × F128 × (Fin (cond virtual 1 0) → F128) ≃
      ReadPortsDraws mem virtual hasStore where
  toFun d := ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩
  invFun d := (d.τ, d.γ, d.q, d.γp, d.fold)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The verifier draws the tuple uniformly. -/
instance {virtual : Bool} : SampleableType (ReadPortsDraws mem virtual hasStore) :=
  .ofEquiv (ReadPortsDraws.equiv mem hasStore virtual)

/-- **The claims after the draws**: the registers claim as in `ReadSumsHold`, the RAM claim
`ramRead + γ_mem c_mem = RamRead⁺(p, r₃) + γ_p B + γ_mem (V(p) + γ_p E(p))` and the output
residual with the port writes at `τ`. -/
structure PortSumsHold (x : WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore))
    (bits : mem.BitTable) (d : O.Data) : Prop where
  /-- `γ₀ rs1 + γ₁ rs2 + γ₂ rdPre = γ₀ Rs1(p, r₃) + γ₁ Rs2(p, r₃) + γ₂ RdPre(p, r₃)`. -/
  registers : x.value.γ 0 * x.claims.base.rs1Value + x.value.γ 1 * x.claims.base.rs2Value +
      x.value.γ 2 * x.claims.base.rdPreValue =
    x.value.γ 0 * twoPartValue x.claims.base.p x.claims.base.r₃
        (Tables.rs1 mem.widths (bitsField bits) mem.pub) +
      x.value.γ 1 * twoPartValue x.claims.base.p x.claims.base.r₃
        (Tables.rs2 mem.widths (bitsField bits) mem.pub) +
      x.value.γ 2 * twoPartValue x.claims.base.p x.claims.base.r₃
        (Tables.rdPre mem.widths (bitsField bits) mem.pub)
  /-- The RAM claim. -/
  ram : x.claims.base.ramReadValue + x.value.γmem * x.claims.cMem =
    twoPartValue x.claims.base.p x.claims.base.r₃ (readPortRamRead H bits d) +
      x.value.γp * readProtectionValue H bits d x.claims.base.p x.claims.base.r₃ hasStore
        x.value.q +
      x.value.γmem * (readVirtualRead H bits d x.claims.base.p +
        x.value.γp * readOverlap H bits d x.claims.base.p)
  /-- `Σ_k eq(τ, k) IoMask(k) (RamFinal⁺(k, p) + ValIo(k, p)) = 0`. -/
  output : mleAt x.value.τ (readPortOutputResidual H bits d x.claims.base.p) = 0

end Claims

/-- **The sent values**: the seven native values, `port_ra` per accessor and `port_wa` per
sent writer, in wire order. -/
@[ext]
structure ReadPortsValues (accessors writers : ℕ) where
  /-- The native values. -/
  base : ReadValues
  /-- `port_ra[i] = γ_mem RA_i(a_ram, r₄)`. -/
  portRa : Fin accessors → F128
  /-- `port_wa[w] = WA_w(a_ram, p, r₄)`. -/
  portWa : Fin writers → F128

variable (mem) in
/-- **The output claims of the stage**: those of `memoryReadStage`, the port draws that the
later stages read, and the sent port values. -/
structure ReadPortsOutput (hasStore : Bool) (accessors writers : ℕ) where
  /-- The bit point, the batch point, `γ_p` and the native values. -/
  openings : ReadOutput mem
  /-- The cycle point `r₃`. -/
  r₃ : Fin mem.logT → F128
  /-- The writer address `q`. -/
  q : Fin (cond hasStore mem.logKRam 0) → F128
  /-- The virtual-read fold `γ_mem`. -/
  γmem : F128
  /-- `port_ra`. -/
  portRa : Fin accessors → F128
  /-- `port_wa`. -/
  portWa : Fin writers → F128

/-- The output claims of `memoryReadStage` inside the output. -/
def ReadPortsOutput.toStage {hasStore : Bool} {accessors writers : ℕ}
    (y : ReadPortsOutput mem hasStore accessors writers) : ReadStageOutput mem :=
  ⟨y.openings, y.r₃⟩

section Values

variable (H : PortMemoryHooks O mem.logKRam mem.logT) (bits : mem.BitTable)
  (d : O.Data)

/-- **The true native openings with the port writes**: those of `trueValues`, with `ramVal` the
protected state with the port writes at `(a_ram, p, r₄)` and `ramFinal` the final RAM with the
port writes at `(a_ram, p)`. -/
def readPortTrueValues (p : Fin 6 → F128) (γp : F128) (aRam : Fin mem.logKRam → F128)
    (r₄ : Fin mem.logT → F128) : ReadValues :=
  { mem.trueValues bits p γp aRam r₄ with
    ramVal := threePartValue aRam p r₄ (readPortProtected H bits d γp)
    ramFinal := twoPartValue aRam p
      (portRamFinal H (Tables.ramFinal mem.widths (bitsField bits) mem.pub) d) }

/-- **The true `port_ra`**: `γ_mem RA_i(a_ram, r₄)`. -/
def readHonestRa {a t : ℕ} (H : PortMemoryHooks O a t) (d : O.Data) (γmem : F128)
    (aRam : Fin a → F128) (r₄ : Fin t → F128) : Fin H.accessors → F128 :=
  fun i => γmem * twoPartValue aRam r₄ (H.portRa i d)

/-- **The true `port_wa`**: `WA_w(a_ram, p, r₄)` per writer with a store family, nothing without.
-/
def readHonestWa {a t : ℕ} (H : PortMemoryHooks O a t) (d : O.Data) (p : Fin 6 → F128)
    (aRam : Fin a → F128) (r₄ : Fin t → F128) :
    (hasStore : Bool) → Fin (cond hasStore H.writers 0) → F128
  | true, w => threePartValue aRam p r₄ (H.portWa w d)
  | false, w => w.elim0

/-! ## The members -/

/-- **The native factors of the RAM member**: `eq(r₃, j)`, `RamRa[k, j]` and
`RamVal⁺_{γ_p}[k, p, j]`. -/
def readPortRamFactors (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128) :
    Fin 3 → Fin (2 ^ mem.logKRam) → Fin (2 ^ mem.logT) → F128 :=
  ![fun _ j => eq r₃ (Protocol.bits j),
    fun k j => Tables.ramRa mem.widths (bitsField bits) k j,
    fun k j => mleAt p fun i => readPortProtected H bits d γp k i j]

/-- **The port-read factors of the RAM member**: `γ_mem Σ_P RA_P[k, j]` and
`RamVal⁺_{γ_p}[k, p, j]`. -/
def readVirtualFactors (p : Fin 6 → F128) (γp γmem : F128) :
    Fin 2 → Fin (2 ^ mem.logKRam) → Fin (2 ^ mem.logT) → F128 :=
  ![fun k j => γmem * ∑ i, H.portRa i d k j,
    fun k j => mleAt p fun i => readPortProtected H bits d γp k i j]

/-- **The protected-write factors of the RAM member**: `γ_p eq(q, k) eq(r₃, j)`, `C[k]` and
`WA[k, p, j]`. -/
def readWriteFactors (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128)
    (q : Fin mem.logKRam → F128) :
    Fin 3 → Fin (2 ^ mem.logKRam) → Fin (2 ^ mem.logT) → F128 :=
  ![fun k j => γp * eq q (Protocol.bits k) * eq r₃ (Protocol.bits j),
    fun k _ => Tables.protectedMask mem.protectedWords k,
    fun k j => mleAt p fun i => H.portWrites d k i j]

/-- **The protected-write part of the RAM member**: zero without a store family. -/
def readWriteSummand (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128) :
    (hasStore : Bool) → (Fin (cond hasStore mem.logKRam 0) → F128) →
      MvPolynomial (Fin (mem.logKRam + mem.logT)) F128
  | false, _ => 0
  | true, q => ∏ i, MLE (twoPart (readWriteFactors H d p r₃ γp q i))

/-- **The factors of the output check** with the port writes: `eq(τ, k)`, `IoMask[k]` and
`RamFinal⁺[k, p] + ValIo[k, p]`. -/
def readPortOutputFactors (p : Fin 6 → F128) (τ : Fin mem.logKRam → F128) :
    Fin 3 → Fin (2 ^ mem.logKRam) → F128 :=
  ![fun k => eq τ (Protocol.bits k), fun k => Tables.ioMask mem.widths mem.pub k,
    fun k => mleAt p fun i =>
      portRamFinal H (Tables.ramFinal mem.widths (bitsField bits) mem.pub) d k i +
        Tables.valIo mem.widths mem.pub k i]

/-- **The protected-write term of the RAM terminal**:
`eq(r₃, r₄) γ_p eq(q, a_ram) C̃(a_ram) Σ_w port_wa[w]`, zero without a store family. -/
def readWriteTerm (r₃ : Fin mem.logT → F128) (γp : F128) (aRam : Fin mem.logKRam → F128)
    (r₄ : Fin mem.logT → F128) : (hasStore : Bool) →
      (Fin (cond hasStore mem.logKRam 0) → F128) →
        (Fin (cond hasStore H.writers 0) → F128) → F128
  | false, _, _ => 0
  | true, q, wa => eq r₃ r₄ * (γp * eq q aRam *
      mleAt aRam (Tables.protectedMask mem.protectedWords)) * ∑ w, wa w

end Values

variable (H : PortMemoryHooks O mem.logKRam mem.logT) (hasStore : Bool)

/-- **The polynomial of each member on its window.** The registers member and the output check
are products of three extensions as in `ReadMember.summand`; the RAM member is the native
product plus the port reads plus, with a store family, the protected writes. -/
def readPortsSummand
    (x : WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore))
    (bits : mem.BitTable) (d : O.Data) :
    (m : ReadMember) → MvPolynomial (Fin (ReadMember.window mem m).len) F128
  | .registers =>
    ∏ i, MLE (twoPart (mem.registersFactors bits x.claims.base.p x.claims.base.r₃ x.value.γ i))
  | .ram =>
    ∏ i, MLE (twoPart (readPortRamFactors H bits d x.claims.base.p x.claims.base.r₃
        x.value.γp i)) +
      ∏ i, MLE (twoPart (readVirtualFactors H bits d x.claims.base.p x.value.γp x.value.γmem i)) +
      readWriteSummand H d x.claims.base.p x.claims.base.r₃ x.value.γp hasStore x.value.q
  | .output => ∏ i, MLE (onePart (readPortOutputFactors H bits d x.claims.base.p x.value.τ i))

/-! ## The batch and the stage -/

variable (bitsOf : O.Data → mem.BitTable)

/-- **The memory read batch with ports**, over the `a + t` rounds of degree three on the windows
`ReadMember.window`, from the claims after the draws `PortSumsHold`. The registers member and
the output check are those of `readBatch` (with `RamFinal⁺`); the RAM member's claim is
`ramRead + γ_mem c_mem`, and its term is
`eq(r₃, r₄) ramRa ramVal + (Σ_i port_ra[i]) ramVal + eq(r₃, r₄) γ_p eq(q, a_ram) C̃(a_ram) Σ_w
port_wa[w]`, the last summand only with a store family.
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
(lines 117-146) -/
def readPortsBatch :
    Batch O (WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore))
      (ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) where
  Member := ReadMember
  rounds := mem.logKRam + mem.logT
  window := ReadMember.window mem
  degree _ := 3
  degree_pos _ := by omega
  deferred := none
  Points := ReadPoint mem
  SentOut := ReadPortsValues H.accessors (cond hasStore H.writers 0)
  points _ r :=
    ⟨fun i => r (Fin.castAdd mem.logT i), fun i => r (Fin.natAdd mem.logKRam i)⟩
  claim x
    | .registers => x.value.γ 0 * x.claims.base.rs1Value + x.value.γ 1 * x.claims.base.rs2Value +
        x.value.γ 2 * x.claims.base.rdPreValue
    | .ram => x.claims.base.ramReadValue + x.value.γmem * x.claims.cMem
    | .output => 0
  term x point v
    | .registers => eq x.claims.base.r₃ point.r₄ *
        (x.value.γ 0 * v.base.rs1Ra + x.value.γ 1 * v.base.rs2Ra + x.value.γ 2 * v.base.rdWa) *
          v.base.registersVal
    | .ram => eq x.claims.base.r₃ point.r₄ * v.base.ramRa * v.base.ramVal +
        (∑ i, v.portRa i) * v.base.ramVal +
        readWriteTerm H x.claims.base.r₃ x.value.γp point.aRam point.r₄ hasStore x.value.q v.portWa
    | .output => eq x.value.τ point.aRam *
        mleAt point.aRam (Tables.ioMask mem.widths mem.pub) *
        (v.base.ramFinal +
          twoPartValue point.aRam x.claims.base.p (Tables.valIo mem.widths mem.pub))
  makeOutput x point _ v _ := ⟨⟨x.claims.base.p, point.aRam, point.r₄, x.value.γp, v.base⟩,
    x.claims.base.r₃, x.value.q, x.value.γmem, v.portRa, v.portWa⟩
  summand x d m := readPortsSummand H hasStore x (bitsOf d) d m
  honestSent x point d :=
    ⟨readPortTrueValues H (bitsOf d) d x.claims.base.p x.value.γp point.aRam point.r₄,
      readHonestRa H d x.value.γmem point.aRam point.r₄,
      readHonestWa H d x.claims.base.p point.aRam point.r₄ hasStore⟩
  Pre x d := PortSumsHold H hasStore x (bitsOf d) d
  Post y d := y.openings.values = readPortTrueValues H (bitsOf d) d y.openings.p y.openings.γp
      y.openings.aRam y.openings.r₄ ∧
    y.portRa = readHonestRa H d y.γmem y.openings.aRam y.openings.r₄ ∧
    y.portWa = readHonestWa H d y.openings.p y.openings.aRam y.openings.r₄ hasStore

/-- **The mirror claim as a side family of the batch**, as `readMirror` on `readBatch`. -/
def readPortsMirror :
    (readPortsBatch H hasStore bitsOf).Side {c // c ∈ ramMirrorChunks mem} where
  poly x d := ramMirrorPoly mem x.claims.base.r₃ (bitsOf d)
  degree_le _ _ j i := (degreeOf_ramMirrorPoly_le mem _ _ j i).trans (by
    show _ ≤ 3; split <;> omega)
  post y d := RamMirrorPending mem y.r₃ y.openings.aRam (bitsOf d)
  post_iff x d r _ _ _ :=
    (ramMirrorPoly_eval_eq_zero_iff mem x.claims.base.r₃ (bitsOf d) r).symm

/-- **The joint draw of `(τ, γ, q, γ_p, γ_mem)`**, from the input claims `PortInputHolds` to the
claims after the draws `PortSumsHold`, with the mirror claim beside them. Its error is `a / |F|`
without a store family and `(a + 1) / |F|` with one. -/
def readPortsDraw : Stage O (ReadPortsInput mem H.readsVirtually)
    (WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) :=
  drawStage (ReadPortsDraws mem H.readsVirtually hasStore)
    (fun x d => PortInputHolds H hasStore x (bitsOf d) d ∧
      RamMirrorRestricted mem x.base.r₃ (bitsOf d))
    (fun x d => PortSumsHold H hasStore x (bitsOf d) d ∧
      RamMirrorRestricted mem x.claims.base.r₃ (bitsOf d))
    ((mem.logKRam + hasStore.toNat : ℕ) / Fintype.card F128)

/-- **`memory.read` with port families**: the joint draw `readPortsDraw`, then the batch
`readPortsBatch` with the mirror side family. The verifier draws `(τ, γ, q, γ_p, γ_mem)`, then
`β`, runs the `a + t` rounds of degree three from
`β_R (γ₀ rs1 + γ₁ rs2 + γ₂ rdPre) + β_M (ramRead + γ_mem c_mem)`, reads the native values,
`port_ra` and `port_wa`, and checks the final value against the terms of `readPortsBatch`. -/
def memoryReadPortsStage : Stage O (ReadPortsInput mem H.readsVirtually)
    (ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) :=
  (readPortsDraw H hasStore bitsOf).seq ((readPortsBatch H hasStore bitsOf).stageWithSide
    (readPortsMirror H hasStore bitsOf)) id

/-- **The input claims**: `PortInputHolds` and the mirror claim `RamMirrorRestricted`. -/
theorem memoryReadPortsStage_pre (x : ReadPortsInput mem H.readsVirtually) (d : O.Data) :
    (memoryReadPortsStage H hasStore bitsOf).Pre x d ↔
      PortInputHolds H hasStore x (bitsOf d) d ∧
        RamMirrorRestricted mem x.base.r₃ (bitsOf d) :=
  Iff.rfl

/-- **The output claims**: the sent values are the true openings with the port writes, and the
mirror residuals vanish at `r₃` and the slices of `a_ram`. -/
theorem memoryReadPortsStage_post
    (y : ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) (d : O.Data) :
    (memoryReadPortsStage H hasStore bitsOf).Post y d ↔
      (y.openings.values = readPortTrueValues H (bitsOf d) d y.openings.p y.openings.γp
          y.openings.aRam y.openings.r₄ ∧
        y.portRa = readHonestRa H d y.γmem y.openings.aRam y.openings.r₄ ∧
        y.portWa = readHonestWa H d y.openings.p y.openings.aRam y.openings.r₄ hasStore) ∧
      RamMirrorPending mem y.r₃ y.openings.aRam (bitsOf d) :=
  Iff.rfl

/-- **The error of `memory.read` with ports** is `(4a + 3t + 1 + [store]) / |F|`: the joint draw
`(a + [store]) / |F|`, `β` `1 / |F|` and `3 / |F|` at each of the `a + t` rounds. The fold
`γ_mem` adds no term: without a virtual reader it is not drawn, and with one it raises the RAM
check to degree two, below the output check's `a` at `τ`. -/
theorem memoryReadPortsStage_errBound : (memoryReadPortsStage H hasStore bitsOf).errBound =
    (4 * mem.logKRam + 3 * mem.logT + 1 + hasStore.toNat : ℝ≥0∞) /
      Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (readPortsBatch H hasStore bitsOf).degree j = 3 := rfl
  have rounds : (readPortsBatch H hasStore bitsOf).rounds =
      mem.logKRam + mem.logT := rfl
  simp only [memoryReadPortsStage, Stage.seq, readPortsDraw, drawStage, Batch.stageWithSide,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-! ## The verifier's checks -/

/-- **The block of `memory.read` with ports**: the draw of `(τ, γ, q, γ_p, γ_mem)`, then the
batch. -/
def memoryReadPorts : Choreo.OracleScript (ReadPortsInput mem H.readsVirtually) O
    (ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) O
    (memoryReadPortsStage H hasStore bitsOf).spec Unit Unit :=
  protocol
    input x
    run drawn ← fun _ => (readPortsDraw H hasStore bitsOf).script x
    run y, oracles o ← fun _ => (readPortsBatch H hasStore bitsOf).stage.script drawn
    output y, oracles o

/-- **The block is the script of the stage**, by definition. -/
theorem memoryReadPorts_eq_script :
    memoryReadPorts H hasStore bitsOf = (memoryReadPortsStage H hasStore bitsOf).script :=
  rfl

/-- **The transcript of `memory.read` with ports**, in transcript order: the draws
`(τ, γ, q, γ_p, γ_mem)`, the batching coefficients `β`, the rounds and the sent values. -/
def readPortsTranscript (draws : ReadPortsDraws mem H.readsVirtually hasStore)
    (β : ReadMember → F128)
    (rounds : OracleTranscript (readPortsBatch H hasStore bitsOf).roundsSpec)
    (sent : ReadPortsValues H.accessors (cond hasStore H.writers 0)) :
    OracleTranscript (memoryReadPortsStage H hasStore bitsOf).spec :=
  (readPortsDraw H hasStore bitsOf).seqTranscript (input := id)
    (readPortsBatch H hasStore bitsOf).stage ⟨draws, ⟨⟩⟩
    ((readPortsBatch H hasStore bitsOf).transcript β rounds sent)

/-- **The combined claim of `memory.read` with ports**, the value the rounds start from:
`σ = β_R (γ₀ rs1 + γ₁ rs2 + γ₂ rdPre) + β_M (ramRead + γ_mem c_mem)`. The output check claims
zero. `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
(lines 117-125) -/
def readPortsCombinedClaim (x : ReadPortsInput mem H.readsVirtually)
    (draws : ReadPortsDraws mem H.readsVirtually hasStore) (β : ReadMember → F128) : F128 :=
  β .registers * (draws.γ 0 * x.base.rs1Value + draws.γ 1 * x.base.rs2Value +
    draws.γ 2 * x.base.rdPreValue) + β .ram * (x.base.ramReadValue + draws.γmem * x.cMem)

/-- **The terminal value of `memory.read` with ports** at the batch point `(a_ram, r₄)`, the
value the last round must reach:

`β_R s_R e (γ₀ rs1Ra + γ₁ rs2Ra + γ₂ rdWa) registersVal`
`+ β_M (e ramRa ramVal + (Σ_i port_ra[i]) ramVal + W)`
`+ β_O s_O eq(τ, a_ram) IoMask(a_ram) (ramFinal + ValIo(a_ram, p))`,

with `e = eq(r₃, r₄)`, the idle scales `s_R = Π_{j < a-5} (1 - a_ram[j])` of the registers member
(its window is the top five address variables) and `s_O = Π_i (1 - r₄[i])` of the output check
(its window is the address variables), and `W = e γ_p eq(q, a_ram) C̃(a_ram) Σ_w port_wa[w]` the
protected writes with a store family and zero without (`readWriteTerm`).
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
(lines 126-146) -/
def readPortsTerminalValue (x : ReadPortsInput mem H.readsVirtually)
    (draws : ReadPortsDraws mem H.readsVirtually hasStore) (β : ReadMember → F128)
    (aRam : Fin mem.logKRam → F128) (r₄ : Fin mem.logT → F128)
    (sent : ReadPortsValues H.accessors (cond hasStore H.writers 0)) : F128 :=
  let e := eq x.base.r₃ r₄
  let s_R := ∏ j : Fin mem.logKRam with j.val < mem.logKRam - 5, (1 - aRam j)
  let s_O := ∏ i, (1 - r₄ i)
  β .registers * s_R * (e * (draws.γ 0 * sent.base.rs1Ra + draws.γ 1 * sent.base.rs2Ra +
      draws.γ 2 * sent.base.rdWa) * sent.base.registersVal) +
    β .ram * (e * sent.base.ramRa * sent.base.ramVal + (∑ i, sent.portRa i) * sent.base.ramVal +
      readWriteTerm H x.base.r₃ draws.γp aRam r₄ hasStore draws.q sent.portWa) +
    β .output * s_O * (eq draws.τ aRam * mleAt aRam (Tables.ioMask mem.widths mem.pub) *
      (sent.base.ramFinal + twoPartValue aRam x.base.p (Tables.valIo mem.widths mem.pub)))

/-- **The verifier's checks of `memory.read` with ports**, in transcript order. On the draws
`(τ, γ, q, γ_p, γ_mem)`, the batching coefficients `β`, the rounds and the sent values:

* the round checks of the `a + t` decoded rounds from the combined claim `σ`
  (`readPortsCombinedClaim`), which give the batch point `(a_ram, r₄)` and the final value `v'`;
* `"terminal"`: `v' = readPortsTerminalValue`, the native terms plus the port reads
  `(Σ_i port_ra[i]) ramVal` and, with a store family, the protected port writes.

It outputs the native values as the openings at `(a_ram, r₄)` with the bit point `p` and `γ_p`,
and `r₃`, `q`, `γ_mem`, `port_ra` and `port_wa`. The round checks pass on every transcript, so
the terminal check is the test.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` (lines 379-431),
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
(lines 117-146) -/
theorem eval_memoryReadPorts (x : ReadPortsInput mem H.readsVirtually) (d : O.Data)
    (draws : ReadPortsDraws mem H.readsVirtually hasStore) (β : ReadMember → F128)
    (rounds : OracleTranscript (readPortsBatch H hasStore bitsOf).roundsSpec)
    (sent : ReadPortsValues H.accessors (cond hasStore H.writers 0)) :
    (memoryReadPorts H hasStore bitsOf x).eval d
        (readPortsTranscript H hasStore bitsOf draws β rounds sent) =
      let B := readPortsBatch H hasStore bitsOf
      let σ := readPortsCombinedClaim H hasStore x draws β
      let tr := B.decode σ rounds
      let r := B.point tr
      let aRam : Fin mem.logKRam → F128 := fun i => r (Fin.castAdd mem.logT i)
      let r₄ := fun i => r (Fin.natAdd mem.logKRam i)
      (B.roundChecks σ tr ++ [⟨"terminal", decide (B.finalValue σ tr =
          readPortsTerminalValue H hasStore x draws β aRam r₄ sent)⟩],
        ⟨⟨x.base.p, aRam, r₄, draws.γp, sent.base⟩, x.base.r₃, draws.q, draws.γmem, sent.portRa,
          sent.portWa⟩, d) := by
  have split (f : (readPortsBatch H hasStore bitsOf).Member → F128) :
      ∑ m, f m = f .registers + f .ram + f .output :=
    ReadMember.sum_univ f
  rw [memoryReadPorts_eq_script]
  dsimp -zeta only [memoryReadPortsStage, readPortsDraw, readPortsTranscript]
  refine (eval_drawStage_seq (readPortsBatch H hasStore bitsOf) _ x d draws β rounds sent).trans
    ?_
  have output (y) : (readPortsBatch H hasStore bitsOf).claim y .output = 0 := rfl
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, BatchSpec.expected,
    split, output, show (readPortsBatch H hasStore bitsOf).deferred = none from rfl,
    reduceCtorEq, ite_false, ne_eq, not_true_eq_false, false_or, Option.map_none, mul_zero,
    add_zero]
  erw [ReadMember.idleScale_registers, ReadMember.idleScale_ram, ReadMember.idleScale_output]
  rw [mul_one]
  rfl

end BinaryJoltQed.Piop.Stages
