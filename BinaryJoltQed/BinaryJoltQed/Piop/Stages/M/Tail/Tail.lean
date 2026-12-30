import BinaryJoltQed.Piop.Stages.Tail
import BinaryJoltQed.Piop.Stages.M.Outer.AuxOpening
import BinaryJoltQed.Piop.Stages.M.Tail.RecordReductionCert

/-!
# The RV64IM tail

The RV64IM tail runs six stages after the router stages (`rv64imTail_eq_bind`):

```
protocol
  input x
  run y ← memory.read (mReadInputOf x)
  run z ← memory.value (valueInputOfRead y.openings)
  run b ← memory.bytecode with the record reduction (mBytecodeInputOf x y z)
  run c ← reduce.cycles (mCycleInputOf family x y z b)
  run u ← open.columns c
  run w ← the auxiliary opening x.aux
  output w
```

The two memory stages are those of RV64I run on the configured rows, as Rust reads one set of
public rows. `memory.bytecode` is the configured stage with the `Advice` term and the hosted
record reduction (`configuredBytecodeWithM`); its input carries the run's gather weights and the
record reduction's input claim. `reduce.cycles` is the RV64I stage on a batch shape whose added
column claims come from the tail input and whose tensor claims a parameter `family` builds from
the tail input and the record reduction's output; `M.pointerFamily` puts the pointer claims that
the record reduction leaves among them. `open.columns` is the RV64I stage, with the deferred
branch when the family record is live and the table grows (`familyDeferred`) and the direct
branch otherwise. The auxiliary opening checks the partials that the auxiliary member of
`spartan.outer` sent against the auxiliary oracle; it is empty when the exponent schedule has
one level.
`M/Tail/Checks.lean` states the verifier's checks on a full transcript (`eval_rv64imTail`).

## Main definitions

* `MTailInput`: the points and claims that the router stages and the bridge leave for the tail.
* `mReadInputOf`, `mBytecodeInputOf`, `mCycleRecordOf`, `mCycleInputOf`: the input of each stage
  from the tail input and the outputs before it.
* `rv64imTailSpec`, `rv64imTail`: the block of six stages.
* `rv64imTailErrBound`: the sum of the six stage errors.
* `MTailInputHolds`: the claims before the tail, the pointer claims excluded.
* `rv64imTailStage`, `rv64imTailOStage`: the block as a stage and as an oracle stage that commits
  nothing.
* `PointerTensorsHold`, `PointerTensorsDetermine`: the pointer claims hold when the record
  reduction's reads are true, and only then (`M/Tail/PointerFamily.lean` proves both for the
  RV64IM tensor claims).

## Main statements

* `rv64imTail_eq_bind`: the block is the six stage scripts bound in order.
* `auxOpeningStage_errBound`: the auxiliary opening draws nothing.
* `rv64imTailErrBound_eq`: the error in closed form.
* `MRouterCycleClaims.routerCycleClaims`, `RouterCycleClaims.mRouterCycleClaims`: the claims of
  `reduce.cycles` are the router claims and the tensor claims.
* `rv64imTailOStage_cErrBound`, `rv64imTailOStage_errBound`: the oracle stage has completeness
  error zero and soundness error `rv64imTailErrBound`.

## Scope

* `memory.read` and `memory.value` run at the configured public rows `bview.bytecode.pub`, the
  rows Rust reads; the dimensions, `protectedWords` and layout come from `bview.admitted`, whose
  rows share `initialRam`, `ioMask` and `valIo` with the configured ones.
* The pointer claims: the tail certificate (`rv64imTailOStage_cert`) takes `PointerTensorsHold`
  and `PointerTensorsDetermine` for any `family`, and `M.pointerFamily_holds` and
  `M.pointerFamily_determine` prove them for the family that Rust builds from
  `PointerCellsAgree`. `M.bridgeTable_pointerCellsAgree` proves `PointerCellsAgree` for the
  bridge's committed table `M.bridgeTable bview`; for any other table view it stays a premise
  (`rv64imTailOStage_cert_pointerFamily`).

* The tail input is an intended input of a future composition with the bridge, which this
  module does not state. `MTailInput` takes any added column claims (`shape.addedCount` may be 0)
  and a record input independent of the router points, and `MTailInputHolds` ties neither to the
  bridge. Before reading the tail as the continuation of the Rust bridge, a caller must supply
  that the added column claims include the bridge's folded read-plan claim, and that the record
  input's points are the tail's: `x.record.cyclePoint = x.r₃` and
  `x.record.bitPoint = slice x.x 0 6`.

## Implementation notes

The tensor claims of `reduce.cycles` are assembled by a parameter `family` from the tensor claims
of the tail input (`MTailInput.others`) and the output of the record reduction, whose reads at
the record point `ρ` become the pointer claims. Rust turns the reads into linear functionals on
the committed cells (`RecordReduction::verifier_claims`); that these functionals hold when the
reads are true is `PointerTensorsHold`, and the converse is `PointerTensorsDetermine`. The tail
certificate takes them as premises for any `family`; `M.pointerFamily_holds` and
`M.pointerFamily_determine` prove them for the family that Rust builds.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs:42-54` runs `memory.read`, lines
  81-104 `memory.value` and lines 189-234 `memory.bytecode` with its hosted senders.
* `crates/binary-jolt-verifier/src/verifier/openings.rs:118-127` runs `reduce.cycles`, lines
  119-143 `open.columns`, and lines 276-298 the auxiliary opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Piop.Integer (ExponentSchedule)
open BinaryJoltQed.Piop.Integer.Bridge
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {O : OracleBundle} (bview : BridgeView O) (certificate : PointerCertificateView bview)
  (view : TableView bview.admitted O) (shape : CycleBatchShape bview.admitted)
  {logBits : ℕ} (levels : ExponentSchedule logBits) (otherCount : ℕ)

/-! ## The input of the tail -/

/-- **The input of the RV64IM tail**: the points and claims that the router stages leave, as for
RV64I (`TailInput`), with the claim `Advice(r₃)` of `router.cycles` that `memory.bytecode` reads,
the run's gather weights and the input claim of the record reduction, the tensor claims of
`reduce.cycles` other than the pointer claims, and the claim of the auxiliary opening.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 131-153) and `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 175-288) -/
structure MTailInput where
  /-- The slot point `x_s` of `router.slots`; its first six coordinates are the bit point `p`. -/
  x : Fin 17 → F128
  /-- The cycle point `r₃` of `router.cycles`. -/
  r₃ : Fin bview.admitted.logT → F128
  /-- The claimed value of `Rs1(p, r₃)`, read by `memory.read`. -/
  rs1Value : F128
  /-- The claimed value of `Rs2(p, r₃)`. -/
  rs2Value : F128
  /-- The claimed value of `RdPre(p, r₃)`. -/
  rdPreValue : F128
  /-- The claimed value of `RamRead(p, r₃)`. -/
  ramReadValue : F128
  /-- The fetched claims of `router.cycles` at `r₃` that `memory.bytecode` reads; the fields
  `rs1Ra` to `store` are filled from `memory.read` and `memory.value` (`mBytecodeInputOf`). -/
  fetched : Verifier.Stages.Memory.Bytecode.Claims
  /-- The claim `Advice(r₃)` of `router.cycles`, the added term of `memory.bytecode`. -/
  advice : F128
  /-- The claim `VariantBits(x_{s,0:10}, r₃)` of `router.cycles`, read by `reduce.cycles`. -/
  variantBits : F128
  /-- The claim `Pos₀(x_{s,6:9}, r₃)` of `router.cycles`. -/
  posRa0 : F128
  /-- The claim `Pos₁(x_{s,9:12}, r₃)` of `router.cycles`. -/
  posRa1 : F128
  /-- The claim `ShouldBranch(r₃)` of `router.cycles`. -/
  shouldBranch : F128
  /-- The added column claims of `reduce.cycles`. Any array is accepted; in the intended
  composition the bridge's folded read-plan claim is among them. -/
  added : Fin shape.addedCount → AddedColumnClaim view.traceColumns
  /-- The tensor claims of `reduce.cycles` that the record reduction does not leave. -/
  others : Fin otherCount → TensorClaim view
  /-- The gather weight tables `Ω_j` that registration drew in this run, at which the record
  reduction reads `c_rec` (`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90`). -/
  weights : MRecordWeights bview
  /-- The input claim `c_rec` of the record reduction, with its public challenges. Its points
  are independent fields; in the intended composition they are `r₃` and the bit point of `x`. -/
  record : MRecordInput bview certificate
  /-- The point and partials that the auxiliary member of `spartan.outer` left. -/
  aux : AuxOpeningClaim levels

variable {bview certificate view shape levels otherCount}

/-! ## The input of each stage -/

/-- **The input of `memory.read`**: the bit point `p = x_{s,0:6}`, the cycle point `r₃` and the
four read claims of `router.cycles`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280) -/
def mReadInputOf (x : MTailInput bview certificate view shape levels otherCount) :
    ReadInput bview.admitted :=
  ⟨slice x.x 0 6, x.r₃, x.rs1Value, x.rs2Value, x.rdPreValue, x.ramReadValue⟩

/-- **The input of `memory.bytecode` with the M record reduction**: the RV64I input built from
the tail input `x`, the output `y` of `memory.read` and the output `z` of `memory.value`, with
the `Advice` claim as the added term, beside the run's gather weights and the input claim of the
record reduction.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 131-153) -/
def mBytecodeInputOf (x : MTailInput bview certificate view shape levels otherCount)
    (y : ReadStageOutput bview.admitted) (z : ValueOutput bview.admitted) :
    ConfiguredBytecodeInput bview.admitted Unit ×
      (MRecordWeights bview × MRecordInput bview certificate) :=
  (⟨{ x := x.x
      aRam := y.openings.aRam
      r₃ := x.r₃
      r₄ := y.openings.r₄
      r₅ := z.r₅
      claims := { x.fetched with
        rs1Ra := y.openings.values.rs1Ra
        rs2Ra := y.openings.values.rs2Ra
        rdWaRead := y.openings.values.rdWa
        rdWaWrite := z.values.rdWa
        store := z.values.store } }, fun _ => x.advice⟩, (x.weights, x.record))

/-- **The cycle record of `reduce.cycles`**, as for RV64I (`cycleRecordOf`), with the address
claim, the address point and the folds of the configured `memory.bytecode` output `b`: the folds
`h_e` include the `Advice` term in the router fold (`configuredFold`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 175-288) -/
def mCycleRecordOf (x : MTailInput bview certificate view shape levels otherCount)
    (y : ReadStageOutput bview.admitted) (z : ValueOutput bview.admitted)
    (b : ConfiguredBytecodeOutput bview.admitted Unit) : CycleRecord bview.admitted where
  claims :=
    { addressClaim := b.zBc
      ramRaRead := y.openings.values.ramRa
      ramRaVal := z.values.ramRa
      variantBits := x.variantBits
      posRa0 := x.posRa0
      posRa1 := x.posRa1
      shouldBranch := x.shouldBranch
      inc := z.values.inc }
  x := Vector.ofFn x.x
  r₃ := Vector.ofFn x.r₃
  r₄ := Vector.ofFn y.openings.r₄
  r₅ := Vector.ofFn z.r₅
  aRam := Vector.ofFn y.openings.aRam
  aBc := Vector.ofFn b.aBc
  folds := Vector.ofFn fun i : Fin 5 =>
    configuredFold bview.bytecode (rv64imAdvice bview.bytecode) b.input b.γ b.aBc
      (#v[.router, .read, .value, .entry, .next] : Vector BytecodeGroup 5)[i]

variable (family : (Fin otherCount → TensorClaim view) → MRecordOutput bview certificate →
  Fin (familySize shape) → TensorClaim view)

/-- **The input of `reduce.cycles`**: the cycle record, the added column claims of the tail input,
and the tensor claims assembled by `family` from the other tensor claims and the record
reduction's output `r`. -/
def mCycleInputOf (x : MTailInput bview certificate view shape levels otherCount)
    (y : ReadStageOutput bview.admitted) (z : ValueOutput bview.admitted)
    (b : ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate) :
    CycleInput view shape :=
  ⟨mCycleRecordOf x y z b.1, x.added, family x.others b.2⟩

/-- **The pointer claims hold when the reads are true**: if the record reduction's output `r`
has true reads at its record point (`MRecordPointerClaims`), then every tensor claim that
`family` builds from `r` and true other tensor claims is true of the committed table. It links
the reads to Rust's linear functionals on the committed cells
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::claims`);
`M.pointerFamily_holds` proves it for the family that Rust builds. -/
def PointerTensorsHold (holds : TensorClaim view → O.Data → Prop) : Prop :=
  ∀ (others : Fin otherCount → TensorClaim view) (r : MRecordOutput bview certificate) d,
    (∀ j, holds (others j) d) → MRecordPointerClaims bview certificate r d →
      ∀ j, holds (family others r j) d

/-- **True tensor claims make the reads true**, the converse of `PointerTensorsHold`: if every
tensor claim that `family` builds from the other tensor claims and the record reduction's output
`r` is true of the committed table, then the other tensor claims are true and so are the reads at
the record point (`MRecordPointerClaims`). Soundness needs it: `reduce.cycles` is the only stage
that tests the reads, through the pointer claims. Without it the tail is unsound: a `family`
that ignores `r` and returns claims that always hold (weight and value zero) satisfies
`PointerTensorsHold`, and then a false `c_rec` passes with false reads. Each read is the value
of a pointer claim whose weight is the read's linear functional on the committed cells
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375`), and the family keeps the
other tensor claims; `M.pointerFamily_determine` proves it for the family that Rust builds. -/
def PointerTensorsDetermine (holds : TensorClaim view → O.Data → Prop) : Prop :=
  ∀ (others : Fin otherCount → TensorClaim view) (r : MRecordOutput bview certificate) d,
    (∀ j, holds (family others r j) d) →
      (∀ j, holds (others j) d) ∧ MRecordPointerClaims bview certificate r d

/-! ## The claims before the tail -/

variable (view) in
/-- **A tensor claim holds** of the committed data `d`: its value is
`∑_j ∑_z ω(j, z) Cells(j, z)`, the field `family` of `CycleInputClaims`. -/
def TensorClaimHolds (t : TensorClaim view) (d : O.Data) : Prop :=
  t.value = ∑ j, ∑ z, t.weight j z * view.cells d j z

variable (view shape) in
/-- **The claims of `reduce.cycles` that hold before the tail, other than the tensor claims**, at
the cycle input `c`: the router claims, the added column claims and the untested mirror
identities, the fields of `RouterCycleClaims` other than `family`. The tensor claims are split
off because under RV64IM some of them, the pointer claims, are read at the output of
`memory.bytecode` (`PointerTensorsHold`). -/
structure MRouterCycleClaims (c : CycleInput view shape) (d : O.Data) : Prop where
  /-- `VariantBits(x_{s,0:10}, r₃)`. -/
  variantBits : c.base.claims.variantBits =
    tableAt (slice (pointOf c.base.x) 0 10) (pointOf c.base.r₃)
      (Tables.variantBits bview.admitted.widths (tableBits view d))
  /-- `Pos₀(x_{s,6:9}, r₃)`. -/
  pos₀ : c.base.claims.posRa0 =
    tableAt (slice (pointOf c.base.x) 6 3) (pointOf c.base.r₃)
      (Tables.posTable (tableBits view d) 0)
  /-- `Pos₁(x_{s,9:12}, r₃)`. -/
  pos₁ : c.base.claims.posRa1 =
    tableAt (slice (pointOf c.base.x) 9 3) (pointOf c.base.r₃)
      (Tables.posTable (tableBits view d) 1)
  /-- `ShouldBranch(r₃)`. -/
  shouldBranch : c.base.claims.shouldBranch =
    ∑ j, Protocol.eq (pointOf c.base.r₃) (Protocol.bits j) * Tables.sbTable (tableBits view d) j
  /-- Each added column claim. -/
  added : ∀ i, (c.added i).value = ∑ j, Protocol.eq (pointOf c.base.r₃) (Protocol.bits j) *
    ∑ y, (c.added i).columnWeight y * view.traceRow d j y
  /-- The mirror identity of each chunk of the mirror set outside the tested RAM and bytecode
  chunks. -/
  mirror : ∀ k, mirrorIndex shape.mirror k ∉ ramMirrorChunks bview.admitted →
    mirrorIndex shape.mirror k ∉ bytecodeMirrorChunks bview.admitted →
    mirrorSum view shape c d k = ∏ p, digitPoint c.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint c.base (mirrorIndex shape.mirror k) p)

/-- **The claims of `reduce.cycles` before the tail are the router claims and the tensor claims**:
the router claims, the added column claims and the mirror identities, with true tensor claims,
are all the input claims of `reduce.cycles`. -/
theorem MRouterCycleClaims.routerCycleClaims {c : CycleInput view shape} {d : O.Data}
    (h : MRouterCycleClaims view shape c d) (family : ∀ i, TensorClaimHolds view (c.family i) d) :
    RouterCycleClaims view shape c d :=
  ⟨h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.added, family, h.mirror⟩

/-- **The input claims of `reduce.cycles` give its router claims**: the router claims, the added
column claims and the mirror identities, whatever the tensor claims. -/
theorem RouterCycleClaims.mRouterCycleClaims {c : CycleInput view shape} {d : O.Data}
    (h : RouterCycleClaims view shape c d) : MRouterCycleClaims view shape c d :=
  ⟨h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.added, h.mirror⟩

variable (bview certificate view shape levels otherCount)
  (bitsOf : O.Data → BitTable bview.admitted) (oracle : TraceOracle view)
  (aux : AuxClaimOracle levels O)

/-- **The claims before the RV64IM tail**, about the committed data `d`, read as the bit table
`bitsOf d` by the memory stages, as the table `view` by the cycle stages and through `aux` by the
auxiliary opening. They are the claims of `TailInputHolds` with these changes:

* the claims of `memory.read` are read on the configured rows;
* the terms of `memory.bytecode` that no stage of the tail leaves include the `Advice` term, and
  are read on the configured rows;
* the claimed halt is read on the configured rows;
* the input claim `c_rec` of the record reduction holds at the run's gather weights
  (`MRecordClaimHolds`);
* of the tensor claims of `reduce.cycles`, only those fixed at the tail input (`others`) are
  claims before the tail. The pointer claims depend on the reads that `memory.bytecode` outputs
  at the record point, so they are not claims before the tail; the certificate derives them from
  the true reads with `PointerTensorsHold`;
* the auxiliary partials are those of the committed payload (`AuxOpeningHolds`). -/
structure MTailInputHolds (x : MTailInput bview certificate view shape levels otherCount)
    (d : O.Data) : Prop where
  /-- The claims of `memory.read`. -/
  read : InputHolds (mReadInputOf x) (bitsOf d) bview.bytecode.pub ∧
    RamMirrorRestricted bview.admitted (mReadInputOf x).r₃ (bitsOf d)
  /-- The terms of `memory.bytecode` that `memory.read` and `memory.value` do not leave. -/
  bytecode : ∀ y z s, configuredGroup s ≠ some .read → configuredGroup s ≠ some .value →
    configuredClaimedValue bview.bytecode (mBytecodeInputOf x y z).1 s =
      configuredTrueValue bview.bytecode (rv64imAdvice bview.bytecode)
        (mBytecodeInputOf x y z).1 (bitsOf d) s
  /-- The bytecode mirror claim at `r₃`. -/
  bytecodeMirror : BytecodeMirrorRestricted bview.admitted x.r₃ (bitsOf d)
  /-- The final row of the configured rows is the claimed halt. -/
  halts : ConfiguredFinalRowHalts bview.bytecode
  /-- The input claim `c_rec` of the record reduction. -/
  record : MRecordClaimHolds bview certificate x.weights x.record d
  /-- The tensor claims of `reduce.cycles` other than the pointer claims. -/
  others : ∀ j, TensorClaimHolds view (x.others j) d
  /-- The claims of `reduce.cycles` that no stage of the tail leaves, other than the tensor
  claims. -/
  cycles : ∀ y z b, MRouterCycleClaims view shape (mCycleInputOf family x y z b) d
  /-- The partials of the auxiliary member are those of the committed payload. -/
  aux : AuxOpeningHolds levels aux x.aux d

/-! ## The block -/

/-- **The messages and challenges of the RV64IM tail**: those of the six stages, in order, and
the output line. -/
abbrev rv64imTailSpec : OracleProtocolSpec :=
  (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).spec.append fun _ =>
    (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).spec.append fun _ =>
      (configuredBytecodeWithM bview certificate bitsOf).spec.append fun _ =>
        (cycleReductionStage view shape).spec.append fun _ =>
          (columnOpeningStage view shape oracle).spec.append fun _ =>
            (auxOpeningStage levels aux).specThenOutput

/-- **The RV64IM tail**: `memory.read`, `memory.value`, `memory.bytecode` with the M record
reduction, `reduce.cycles`, `open.columns` and the auxiliary opening, each on the input built
from the tail input and the earlier outputs. The two memory stages read the configured public
rows `bview.bytecode.pub`, as Rust does (see the module's scope). -/
def rv64imTail : Choreo.OracleScript (MTailInput bview certificate view shape levels otherCount)
    O Unit O (rv64imTailSpec bview certificate view shape levels bitsOf oracle aux)
    Unit Unit :=
  protocol
    input x
    run y ← fun _ => (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).script
      (mReadInputOf x)
    run z ← fun _ => (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).script
      (valueInputOfRead y.openings)
    run b ← fun _ => (configuredBytecodeWithM bview certificate bitsOf).script
      (mBytecodeInputOf x y z)
    run c ← fun _ => (cycleReductionStage view shape).script (mCycleInputOf family x y z b)
    run u ← fun _ => (columnOpeningStage view shape oracle).script c
    run w, oracles o ← fun _ => (auxOpeningStage levels aux).script x.aux
    output w, oracles o

/-- **The block is six `run` lines and the output line**, by definition. -/
theorem rv64imTail_eq_bind (x : MTailInput bview certificate view shape levels otherCount) :
    rv64imTail bview certificate view shape levels otherCount family bitsOf oracle aux x =
      ((memoryReadStage bview.admitted bitsOf bview.bytecode.pub).script
        (mReadInputOf x)).bind fun y =>
        ((memoryValueStage bview.admitted bitsOf bview.bytecode.pub).script
          (valueInputOfRead y.openings)).bind fun z =>
          ((configuredBytecodeWithM bview certificate bitsOf).script
            (mBytecodeInputOf x y z)).bind fun b =>
              ((cycleReductionStage view shape).script (mCycleInputOf family x y z b)).bind
                fun c => ((columnOpeningStage view shape oracle).script c).bind fun _ =>
                  ((auxOpeningStage levels aux).script x.aux).bind fun w => outputLine w :=
  rfl

/-! ## The error -/

/-- **The auxiliary opening draws nothing**, with one level or more. -/
theorem auxOpeningStage_errBound : (auxOpeningStage levels aux).errBound = 0 := by
  unfold auxOpeningStage
  split <;> rfl

/-- **The error of the RV64IM tail**: the sum of the six stage errors, each challenge charged by
the stage that draws it. -/
def rv64imTailErrBound : ℝ≥0∞ :=
  (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).errBound +
    (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).errBound +
    (configuredBytecodeWithM bview certificate bitsOf).errBound +
    (cycleReductionStage view shape).errBound + (columnOpeningStage view shape oracle).errBound +
    (auxOpeningStage levels aux).errBound

/-- **The error of the RV64IM tail in closed form**: `(4a + 3t + 1) / |F|` for `memory.read`,
`(4t + 2) / |F|` for `memory.value`, `(2 + 2 (n_bc − m) + m D_rec) / |F|` for `memory.bytecode`
with the record reduction (`n_bc = max b m`), `(2 + t D) / |F|` for `reduce.cycles`, for
`open.columns` `(2 + 2 n) / |F|` when the family defers and `(s + 1) / |F|` otherwise, and `0`
for the auxiliary opening. Here `a = log K_ram`, `t = log T`, `b = log K_bc`,
`m = log_records`, `D_rec = max(d + 1, 3)` for `d` pointer digits, `D` the cycle degree, `n` the
rounds of the deferred opening and `s = log P_T`.

Nothing here bounds `n = 8 + log P_C`: `view.logCommittedSheets` is unrestricted, and for
`M.bridgeTable bview` it is the pointer layout's `committedSheetsLog`, so the bound need not be
below one. Rust's allocator rejects a committed table with `log T + log P_C > 32`
(`crates/binary-jolt-arith/src/family/segments.rs:19`, `MAX_LOG_ROWS`, checked at line 387),
which keeps `n` at most 40; the model does not carry that bound. -/
theorem rv64imTailErrBound_eq :
    rv64imTailErrBound bview certificate view shape levels bitsOf oracle aux =
      (4 * bview.admitted.logKRam + 3 * bview.admitted.logT + 1 : ℝ≥0∞) / Fintype.card F128 +
        (4 * bview.admitted.logT + 2 : ℝ≥0∞) / Fintype.card F128 +
        ((2 + 2 * (max bview.admitted.logKBytecode bview.logRecords - bview.logRecords) +
          bview.logRecords * mRecordReductionDegree bview certificate : ℕ) : ℝ≥0∞) /
          Fintype.card F128 +
        (2 + bview.admitted.logT * cycleDegree bview.admitted : ℝ≥0∞) / Fintype.card F128 +
        if familyDeferred view shape then
          (2 + 2 * openingRounds view : ℝ≥0∞) / Fintype.card F128
        else (view.logTraceSheets + 1 : ℝ≥0∞) / Fintype.card F128 := by
  rw [rv64imTailErrBound, memoryReadStage_errBound (rows := bview.bytecode.pub),
    memoryValueStage_errBound (rows := bview.bytecode.pub),
    configuredBytecodeWithM_errBound_eq, cycleReductionStage_errBound,
    columnOpeningStage_errBound, auxOpeningStage_errBound, add_zero]

/-! ## The tail as a stage -/

/-- **The RV64IM tail as a stage**, from the claims before the tail (`MTailInputHolds`) to nothing
pending: `open.columns` and the auxiliary opening leave no claim. Each challenge is charged by
the stage that draws it, and the error bound is `rv64imTailErrBound`. -/
def rv64imTailStage :
    Stage O (MTailInput bview certificate view shape levels otherCount) Unit where
  spec := rv64imTailSpec bview certificate view shape levels bitsOf oracle aux
  script :=
    rv64imTail bview certificate view shape levels otherCount family bitsOf oracle aux
  Pre x d :=
    MTailInputHolds bview certificate view shape levels otherCount family bitsOf aux x d
  Post _ _ := True
  err := (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).errThen <|
    (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).errThen <|
      (configuredBytecodeWithM bview certificate bitsOf).errThen <|
        (cycleReductionStage view shape).errThen <|
          (columnOpeningStage view shape oracle).errThen (auxOpeningStage levels aux).errThenOutput
  errBound := rv64imTailErrBound bview certificate view shape levels bitsOf oracle aux

/-- **The RV64IM tail as an oracle stage**: it commits nothing and keeps the committed data. Its
completeness error is zero (`rv64imTailOStage_cErrBound`): from true claims before the tail
every honest run accepts. -/
abbrev rv64imTailOStage :
    OStage O O (MTailInput bview certificate view shape levels otherCount) Unit :=
  OStage.ofStage (rv64imTailStage bview certificate view shape levels otherCount family
    bitsOf oracle aux)

/-- **The completeness error of the RV64IM tail is zero.** -/
theorem rv64imTailOStage_cErrBound :
    (rv64imTailOStage bview certificate view shape levels otherCount family bitsOf oracle
      aux).cErrBound = 0 :=
  rfl

/-- **The soundness error of the RV64IM tail is `rv64imTailErrBound`**, in closed form by
`rv64imTailErrBound_eq`. -/
theorem rv64imTailOStage_errBound :
    (rv64imTailOStage bview certificate view shape levels otherCount family bitsOf oracle
      aux).errBound =
        rv64imTailErrBound bview certificate view shape levels bitsOf oracle aux :=
  rfl

end BinaryJoltQed.Piop.Stages
