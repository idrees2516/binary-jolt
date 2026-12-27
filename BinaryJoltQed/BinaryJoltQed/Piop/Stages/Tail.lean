import BinaryJoltQed.Piop.Stages.Memory.Block
import BinaryJoltQed.Piop.Stages.Memory.BytecodeCert
import BinaryJoltQed.Piop.Stages.Memory.BytecodeCycles
import BinaryJoltQed.Piop.Stages.Cycles.ReduceCert
import BinaryJoltQed.Piop.Stages.OpeningsCert

/-!
# The RV64I tail: five stages in one block

The tail is the part of the RV64I verifier after the router stages: `memory.read`,
`memory.value`, `memory.bytecode`, `reduce.cycles` and `open.columns`, in transcript order, for a
public program and no continuation. On the wire other steps can sit between these stages
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`): `memory.image` for a
committed program, the advice reduction with a genesis and the continuation snapshots
(lines 52-76), and the Keccak records, product records and port preparation before
`memory.bytecode` verifies (lines 110-197). This block covers the configuration without them.
The block `rv64iTail` is

```
protocol
  input x
  run y ← fun _ => (memoryReadStage admitted bitsOf).script (readInputOf x)
  run z ← fun _ => (memoryValueStage admitted bitsOf).script (valueInputOfRead y.openings)
  run b ← fun _ => (memoryBytecodeStage admitted bitsOf).script (bytecodeInputOf x y z)
  run c ← fun _ => (cycleReductionStage view shape).script (cycleInputOf view shape x y z b)
  run u, oracles o ← fun _ => (columnOpeningStage view shape oracle).script c
  output u, oracles o
```

* `x` is the tail input `TailInput`: the slot point `x_s` of `router.slots`, the cycle point
  `r₃` of `router.cycles`, and the claims that the router stages leave for the tail.
* `memory.read` runs on the read claims of `router.cycles` at `(p, r₃)`, with the bit point
  `p = x_{s,0:6}` (`readInputOf`). Its output `y` holds the batch point `(a_ram, r₄)`, `γ_p` and
  the seven sent values.
* `memory.value` runs on the value claims `registersVal`, `ramVal`, `ramFinal` of `y`
  (`valueInputOfRead`, `Memory/Block.lean`). Its output `z` holds `r₅` and `rdWa`, `store`, `inc`,
  `ramRa` at `r₅`.
* `memory.bytecode` runs on the fetched claims: those of `router.cycles` from `x`, `rs1Ra`,
  `rs2Ra`, `rdWa` at `r₄` from `y` and `rdWa`, `store` at `r₅` from `z` (`bytecodeInputOf`). It
  first checks that the final row of the public program is the claimed halt. Its output `b` holds
  the address point `a_bc`, the coefficients `γ` and the address claim `z_bc`.
* `reduce.cycles` runs on the cycle record (`cycleRecordOf`): `z_bc`, `a_bc` and the folds
  `h_e` from `b`, `ramRa` at `r₄` from `y`, `ramRa` and `inc` at `r₅` from `z`, and the router
  claims, the added column claims and the tensor claims from `x` (`cycleInputOf`). Its output `c`
  holds `r₆`, the column values `C` and the family endpoint when the family defers.
* `open.columns` closes the claims of `c` against the oracles of the trace commitment
  (`TraceOracle`): without a deferred family it folds the sheets, draws the column point and
  checks the trace claim. The output line passes on the committed data.

Each later stage reads claims that several earlier stages make, so each input is built from
named fields of the earlier outputs, never by position. The error of the block is the sum of the
five stage errors (`rv64iTailStage_errBound`):
`(4a + 3t + 1)/|F| + (4t + 2)/|F| + (2b + 2)/|F| + (2 + t·D)/|F| + ε_open`, with `a = log K_ram`,
`t = log T`, `b = log K_bc`, `D` the cycle degree, and `ε_open` the error of `open.columns`: that
of the deferred opening when the family defers, and `(s + 1) / |F|` for the sheet fold and the
column point otherwise, with `s = log P_T`.

## Main definitions

* `TailInput`, `readInputOf`, `bytecodeInputOf`, `cycleRecordOf`, `cycleInputOf`: the input of the
  tail and the input of each stage from the outputs before it.
* `RouterCycleClaims`: the claims of `reduce.cycles` that no stage of the tail leaves.
* `TailInputHolds`: the claims before the tail.
* `rv64iTailSpec`, `rv64iTail`, `rv64iTailStage`, `rv64iTailTranscript`: the block, its stage and
  its transcript.

## Main statements

* `rv64iTail_eq_script`: the block is the script of the stage.
* `rv64iTail_eq_bind`: the block is the five stage scripts bound in order.
* `eval_stage_bind`: the checks of a `run` line followed by the rest of a block are the checks of
  the stage, then those of the rest at the stage's output.
* `recordMatchesBytecode_cycleRecordOf`: the cycle record carries the output of
  `memory.bytecode` when that output keeps the input it was given.
* `eval_rv64iTail`: the verifier's checks on a full transcript, in transcript order.
* `rv64iTailStage_errBound`: the error is the sum of the five stage errors.
* `rv64iTail_cert` (`Piop/Stages/TailCert.lean`): the tail is certified.

## Implementation notes

The certificate of the tail, `rv64iTail_cert`, is in `Piop/Stages/TailCert.lean`, and the
wiring between the claims of the stages in `Piop/Stages/TailClaims.lean`. The inputs built here
need that an output keeps the points of its input: `memory.read` outputs the `p` and `r₃` it was
given, `memory.value` the `a_ram` and `p`, and `memory.bytecode` its whole input (`Stage.Keeps`,
`memoryReadStage_keeps` and after). The read and value terms of `memory.bytecode` are the
openings of `memory.read` at `r₄` and of `memory.value` at `r₅`, and the input claims of
`reduce.cycles` are the claims that the memory stages leave, when the two readings of the
committed data agree (`TableAgrees`). The fields of `TailInputHolds` that range over the outputs
of the memory stages hold at every output once they hold at one. For the untested mirror
identities this holds because each reads only `x_s` and `r₃` (`untestedMirror_transport`). So the
certificate assumes only `TableAgrees`.

## References

* `crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) calls
  `verify_stages` (line 98), which runs `router.cycles` (lines 137-138) and then
  `memory::stream::verify` (line 142), and then calls `openings::verify_stream` (line 99).
* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` runs `memory.read`
  (lines 42-54), `memory.value` (81-104) and `memory.bytecode` (`upstream_cells` at line 113,
  `verify` at line 208).
* `crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages`, which
  `openings::verify_stream` calls, runs `reduce.cycles` (lines 101-109) and then `open.columns`
  (lines 127-151, the deferred and the direct branch).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {admitted : Admitted} {O : OracleBundle} (view : TableView admitted O)
  (shape : CycleBatchShape admitted)

/-! ## The input of the tail -/

/-- **The input of the tail**: the points and claims that the router stages leave for the five
stages of the tail. They are read by
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 124-146) and
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 171-279). -/
structure TailInput where
  /-- The slot point `x_s` of `router.slots`; its first six coordinates are the bit point `p`. -/
  x : Fin 17 → F128
  /-- The cycle point `r₃` of `router.cycles`. -/
  r₃ : Fin admitted.logT → F128
  /-- The claimed value of `Rs1(p, r₃)`, read by `memory.read`. -/
  rs1Value : F128
  /-- The claimed value of `Rs2(p, r₃)`. -/
  rs2Value : F128
  /-- The claimed value of `RdPre(p, r₃)`. -/
  rdPreValue : F128
  /-- The claimed value of `RamRead(p, r₃)`. -/
  ramReadValue : F128
  /-- The fetched claims of `router.cycles` at `r₃` that `memory.bytecode` reads: `Imm`,
  `FallThroughPC`, `PCPlusImm`, `PC`, `NextPC`, `Variant`, `ShiftKind`, `AccessKind`,
  `KeyKind`, `Branch`. The fields `rs1Ra` to `store` of this record are not read: the tail
  fills them from `memory.read` and `memory.value` (`bytecodeInputOf`). -/
  fetched : Verifier.Stages.Memory.Bytecode.Claims
  /-- The claim `VariantBits(x_{s,0:10}, r₃)` of `router.cycles`, read by `reduce.cycles`. -/
  variantBits : F128
  /-- The claim `Pos₀(x_{s,6:9}, r₃)` of `router.cycles`. -/
  posRa0 : F128
  /-- The claim `Pos₁(x_{s,9:12}, r₃)` of `router.cycles`. -/
  posRa1 : F128
  /-- The claim `ShouldBranch(r₃)` of `router.cycles`. -/
  shouldBranch : F128
  /-- The added column claims of `reduce.cycles` (IncLink, straddle, bridge). -/
  added : Fin shape.addedCount → AddedColumnClaim view.traceColumns
  /-- The tensor claims of the family records. -/
  family : Fin (familySize shape) → TensorClaim view

variable {view shape}

/-! ## The input of each stage -/

/-- **The input of `memory.read`** from the tail input: the bit point `p = x_{s,0:6}`, the cycle
point `r₃` and the four read claims of `router.cycles`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280) -/
def readInputOf (x : TailInput view shape) : ReadInput admitted :=
  ⟨slice x.x 0 6, x.r₃, x.rs1Value, x.rs2Value, x.rdPreValue, x.ramReadValue⟩

/-- **The input of `memory.bytecode`** from the tail input `x`, the output `y` of `memory.read`
and the output `z` of `memory.value`: the slot point and `r₃` of `x`, the address point `a_ram`
and `r₄` of `y`, `r₅` of `z`; the fetched claims of `router.cycles` from `x`, `rs1Ra`, `rs2Ra`,
`rdWa` at `r₄` from `y`, and `rdWa`, `store` at `r₅` from `z`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 124-146) -/
def bytecodeInputOf (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) : BytecodeInput admitted where
  x := x.x
  aRam := y.openings.aRam
  r₃ := x.r₃
  r₄ := y.openings.r₄
  r₅ := z.r₅
  claims := { x.fetched with
    rs1Ra := y.openings.values.rs1Ra
    rs2Ra := y.openings.values.rs2Ra
    rdWaRead := y.openings.values.rdWa
    rdWaWrite := z.values.rdWa
    store := z.values.store }

/-- **The cycle record of `reduce.cycles`** from the tail input `x` and the outputs `y`, `z`, `b`
of `memory.read`, `memory.value` and `memory.bytecode`: the address claim `z_bc`, the address
point `a_bc` and the folds `h_e = bytecodeFold` in the group order router, read, value, entry,
next from `b`; `ramRa` at `(a_ram, r₄)` and the points `a_ram`, `r₄` from `y`; `ramRa` and `inc`
at `r₅` and `r₅` from `z`; the router claims, `x_s` and `r₃` from `x`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 171-279) -/
def cycleRecordOf (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeOutput admitted) : CycleRecord admitted where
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
  folds := #v[bytecodeFold b.input b.γ b.aBc .router, bytecodeFold b.input b.γ b.aBc .read,
    bytecodeFold b.input b.γ b.aBc .value, bytecodeFold b.input b.γ b.aBc .entry,
    bytecodeFold b.input b.γ b.aBc .next]

/-- **The input of `reduce.cycles`**: the cycle record `cycleRecordOf`, and the added column
claims and tensor claims of the tail input. -/
def cycleInputOf (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeOutput admitted) : CycleInput view shape :=
  ⟨cycleRecordOf x y z b, x.added, x.family⟩

/-- A vector built from a point reads back as that point. -/
theorem pointOf_ofFn {n : ℕ} (u : Fin n → F128) : pointOf (Vector.ofFn u) = u :=
  funext fun i => Vector.getElem_ofFn i.isLt

/-- **The cycle record carries the output of `memory.bytecode`** (`RecordMatchesBytecode`) when
that output keeps the input `bytecodeInputOf x y z` it was given: the points `r₃`, `r₄`, `r₅`
are those of that input, and `a_bc`, the folds and `z_bc` are read from the output. -/
theorem recordMatchesBytecode_cycleRecordOf (x : TailInput view shape)
    (y : ReadStageOutput admitted) (z : ValueOutput admitted) (b : BytecodeOutput admitted)
    (keeps : b.input = bytecodeInputOf x y z) :
    RecordMatchesBytecode b (cycleRecordOf x y z b) where
  r₃ := by rw [keeps]; exact pointOf_ofFn _
  r₄ := by rw [keeps]; exact pointOf_ofFn _
  r₅ := by rw [keeps]; exact pointOf_ofFn _
  aBc := pointOf_ofFn _
  folds := rfl
  address := rfl

/-! ## The claims before the tail -/

variable (view shape) in
/-- **The claims of `reduce.cycles` that no stage of the tail leaves**, at the cycle input `c`:
the router claims `VariantBits`, `Pos₀`, `Pos₁`, `ShouldBranch`, the added column claims, the
tensor claims, and the mirror identities of the chunks that neither memory stage tests (outside
`ramMirrorChunks`, left by `memory.read`, and `bytecodeMirrorChunks`, left by `memory.bytecode`).
These untested chunks are the `Pos` chunks, whose digit points are slices of `x_s`, and the
bytecode and RAM chunks with a one-bit digit (`digitWidth_eq_one_of_untested`). No stage of the
tail leaves their mirror identities. In this model `router.cycles` leaves them at `r₃` from its
input claim that every chunk is one-hot (`ChunkMirrorsRestricted`, `routerCycleClaims_of_post`);
the Rust verifier tests one-hotness only in `reduce.cycles`. Each field is the field of the same
name of `CycleInputClaims`. -/
structure RouterCycleClaims (c : CycleInput view shape) (d : O.Data) : Prop where
  /-- `VariantBits(x_{s,0:10}, r₃)`. -/
  variantBits : c.base.claims.variantBits =
    tableAt (slice (pointOf c.base.x) 0 10) (pointOf c.base.r₃)
      (Tables.variantBits admitted.widths (tableBits view d))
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
  /-- Each tensor claim. -/
  family : ∀ i, (c.family i).value = ∑ j, ∑ z, (c.family i).weight j z * view.cells d j z
  /-- The mirror identity of each chunk of the mirror set outside the tested RAM and bytecode
  chunks. -/
  mirror : ∀ k, mirrorIndex shape.mirror k ∉ ramMirrorChunks admitted →
    mirrorIndex shape.mirror k ∉ bytecodeMirrorChunks admitted →
    mirrorSum view shape c d k = ∏ p, digitPoint c.base (mirrorIndex shape.mirror k) p *
      (1 + digitPoint c.base (mirrorIndex shape.mirror k) p)

variable (bitsOf : O.Data → BitTable admitted)

variable (view shape) in
/-- **The claims before the tail**, about the committed data `d`, read as the bit table
`bitsOf d` by the memory stages and as the table `view` by the cycle stages:

* the claims of `memory.read` at `readInputOf x` (`ReadValueInputHolds`);
* the terms of `memory.bytecode` that no stage of the tail leaves: the fetched claims of
  `router.cycles`, the next term, the entry term and the membership term. They do not depend on
  the outputs of `memory.read` and `memory.value`, which the statement quantifies over;
* the bytecode mirror claim at `r₃` (`BytecodeMirrorRestricted`), which `router.cycles` leaves
  from its one-hot input claim (`bytecodeMirrorRestricted_of_post`);
* the claimed halt (`FinalRowHalts`): the final row of the public program is the halt that the
  statement's panic bit claims, which the halt check of `memory.bytecode` tests. This claim
  does not depend on the committed data;
* the claims of `reduce.cycles` that no stage of the tail leaves (`RouterCycleClaims`), which
  depend only on `x` and the data. -/
structure TailInputHolds (x : TailInput view shape) (d : O.Data) : Prop where
  /-- The claims of `memory.read`. -/
  read : ReadValueInputHolds (readInputOf x) (bitsOf d)
  /-- The terms of `memory.bytecode` that `memory.read` and `memory.value` do not leave. -/
  bytecode : ∀ y z t, t.group ≠ some .read → t.group ≠ some .value →
    claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) (bitsOf d) t
  /-- The bytecode mirror claim at `r₃`. -/
  bytecodeMirror : BytecodeMirrorRestricted admitted x.r₃ (bitsOf d)
  /-- The final row is the claimed halt, the claim of the halt check of `memory.bytecode`. -/
  halts : FinalRowHalts admitted.widths admitted.pub admitted.statement.panic
  /-- The claims of `reduce.cycles` that no stage of the tail leaves: the router claims, the
  added column and tensor claims, and the untested mirror identities. -/
  cycles : ∀ y z b, RouterCycleClaims view shape (cycleInputOf x y z b) d

/-! ## The block -/

variable (admitted view shape) (oracle : TraceOracle view)

/-- **The messages and challenges of the tail**: those of the five stages, in order, and the
output line. -/
abbrev rv64iTailSpec : OracleProtocolSpec :=
  (memoryReadStage admitted bitsOf).spec.append fun _ =>
    (memoryValueStage admitted bitsOf).spec.append fun _ =>
      (memoryBytecodeStage admitted bitsOf).spec.append fun _ =>
        (cycleReductionStage view shape).spec.append fun _ =>
          (columnOpeningStage view shape oracle).specThenOutput

/-- **The RV64I tail**: `memory.read`, `memory.value`, `memory.bytecode`, `reduce.cycles` and
`open.columns`, each on the input built from the tail input and the earlier outputs. -/
def rv64iTail : Choreo.OracleScript (TailInput view shape) O Unit O
    (rv64iTailSpec admitted view shape bitsOf oracle) Unit Unit :=
  protocol
    input x
    run y ← fun _ => (memoryReadStage admitted bitsOf).script (readInputOf x)
    run z ← fun _ => (memoryValueStage admitted bitsOf).script (valueInputOfRead y.openings)
    run b ← fun _ => (memoryBytecodeStage admitted bitsOf).script (bytecodeInputOf x y z)
    run c ← fun _ => (cycleReductionStage view shape).script (cycleInputOf x y z b)
    run u, oracles o ← fun _ => (columnOpeningStage view shape oracle).script c
    output u, oracles o

/-- **The tail as a stage**, from the claims before the tail (`TailInputHolds`) to nothing
pending: `open.columns` leaves no claim. Each challenge is charged by the stage that draws it, and
the error bound is the sum of the five stage bounds. -/
def rv64iTailStage : Stage O (TailInput view shape) Unit where
  spec := rv64iTailSpec admitted view shape bitsOf oracle
  script := rv64iTail admitted view shape bitsOf oracle
  Pre x d := TailInputHolds view shape bitsOf x d
  Post _ _ := True
  err := (memoryReadStage admitted bitsOf).errThen <|
    (memoryValueStage admitted bitsOf).errThen <|
      (memoryBytecodeStage admitted bitsOf).errThen <|
        (cycleReductionStage view shape).errThen
          (columnOpeningStage view shape oracle).errThenOutput
  errBound := (memoryReadStage admitted bitsOf).errBound +
    (memoryValueStage admitted bitsOf).errBound + (memoryBytecodeStage admitted bitsOf).errBound +
    (cycleReductionStage view shape).errBound + (columnOpeningStage view shape oracle).errBound

/-- **The block is the script of the stage**, by definition. -/
theorem rv64iTail_eq_script :
    rv64iTail admitted view shape bitsOf oracle =
      (rv64iTailStage admitted view shape bitsOf oracle).script :=
  rfl

/-- **The transcript of the tail**: the transcripts of `memory.read` (`trRead`), `memory.value`
(`trValue`), `memory.bytecode` (`trBytecode`), `reduce.cycles` (`trCycles`) and `open.columns`
(`trOpen`), in order. -/
def rv64iTailTranscript (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape oracle).spec) :
    OracleTranscript (rv64iTailSpec admitted view shape bitsOf oracle) :=
  Generic.Transcript.append _ (fun _ => _) trRead <|
    Generic.Transcript.append _ (fun _ => _) trValue <|
      Generic.Transcript.append _ (fun _ => _) trBytecode <|
        Generic.Transcript.append _ (fun _ => _) trCycles <|
          Generic.Transcript.append _ (fun _ => _) trOpen ⟨⟩

/-- **The checks of a `run` line followed by the rest of a block**: on the transcripts `tr₁` of
the stage `s` and `tr` of the rest `k`, the checks of `s`, then those of `k` at the output of
`s`; the rest's output and data come out. The stage keeps the committed data, so the rest runs on
the data it was given. -/
theorem eval_stage_bind {In Out B : Type} {q : OracleProtocolSpec} {s : Stage O In Out}
    (cs : s.Cert) (k : Out → Choreo .oracle (.base O) O Unit Unit B q) (x : In) (d : O.Data)
    (tr₁ : OracleTranscript s.spec) (tr : OracleTranscript q) :
    ((s.script x).bind k).eval d (Generic.Transcript.append _ (fun _ => _) tr₁ tr) =
      (((s.script x).eval d tr₁).1 ++ ((k ((s.script x).eval d tr₁).2.1).eval d tr).1,
        ((k ((s.script x).eval d tr₁).2.1).eval d tr).2) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [cs.keeps x d tr₁]

/-- **The block is five `run` lines and the output line**, by definition. -/
theorem rv64iTail_eq_bind (x : TailInput view shape) :
    rv64iTail admitted view shape bitsOf oracle x =
      ((memoryReadStage admitted bitsOf).script (readInputOf x)).bind fun y =>
        ((memoryValueStage admitted bitsOf).script (valueInputOfRead y.openings)).bind fun z =>
          ((memoryBytecodeStage admitted bitsOf).script (bytecodeInputOf x y z)).bind fun b =>
            ((cycleReductionStage view shape).script (cycleInputOf x y z b)).bind fun c =>
              ((columnOpeningStage view shape oracle).script c).bind fun u => outputLine u :=
  rfl

/-- **The verifier's checks**, in transcript order: those of `memory.read` (`eval_memoryRead`),
of `memory.value` on its output (`eval_memoryValue`), of `memory.bytecode` on the input built from
both (`eval_memoryBytecode`), of `reduce.cycles` on the cycle input (`eval_cycleReduction`) and
of `open.columns` on its output (`eval_columnOpeningStage`). The tail outputs nothing and keeps
the committed data. -/
theorem eval_rv64iTail (x : TailInput view shape) (d : O.Data)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape oracle).spec) :
    (rv64iTail admitted view shape bitsOf oracle x).eval d
        (rv64iTailTranscript admitted view shape bitsOf oracle trRead trValue trBytecode trCycles
          trOpen) =
      let read := ((memoryReadStage admitted bitsOf).script (readInputOf x)).eval d trRead
      let value := ((memoryValueStage admitted bitsOf).script
        (valueInputOfRead read.2.1.openings)).eval d trValue
      let bytecode := ((memoryBytecodeStage admitted bitsOf).script
        (bytecodeInputOf x read.2.1 value.2.1)).eval d trBytecode
      let cycles := ((cycleReductionStage view shape).script
        (cycleInputOf x read.2.1 value.2.1 bytecode.2.1)).eval d trCycles
      let opening := ((columnOpeningStage view shape oracle).script cycles.2.1).eval d trOpen
      (read.1 ++ (value.1 ++ (bytecode.1 ++ (cycles.1 ++ opening.1))), (), d) := by
  rw [rv64iTail_eq_bind, rv64iTailTranscript,
    eval_stage_bind (memoryReadStage_cert admitted bitsOf),
    eval_stage_bind (memoryValueStage_cert admitted bitsOf),
    eval_stage_bind (memoryBytecodeStage_cert admitted bitsOf),
    eval_stage_bind (cycleReductionStage_cert view shape),
    eval_stage_bind (columnOpeningStage_cert view shape oracle)]
  exact Prod.ext (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·)
    (congrArg (_ ++ ·) (List.append_nil _))))) rfl

/-- **The error of the tail** is the sum of the five stage errors: `(4a + 3t + 1) / |F|` for
`memory.read`, `(4t + 2) / |F|` for `memory.value`, `(2b + 2) / |F|` for `memory.bytecode`,
`(2 + t D) / |F|` for `reduce.cycles` and, for `open.columns`, `(2 + 2 n) / |F|` for the
deferred opening when the family defers and `(s + 1) / |F|` for the sheet fold and the column
point otherwise, with `a = log K_ram`, `t = log T`, `b = log K_bc`, the cycle degree `D`, the `n`
rounds of the deferred opening and `s = log P_T`. -/
theorem rv64iTailStage_errBound :
    (rv64iTailStage admitted view shape bitsOf oracle).errBound =
      (4 * admitted.logKRam + 3 * admitted.logT + 1 : ℝ≥0∞) / Fintype.card F128 +
        (4 * admitted.logT + 2 : ℝ≥0∞) / Fintype.card F128 +
        (2 * admitted.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 +
        (2 + admitted.logT * cycleDegree admitted : ℝ≥0∞) / Fintype.card F128 +
        if familyDeferred view shape then
          (2 + 2 * openingRounds view : ℝ≥0∞) / Fintype.card F128
        else (view.logTraceSheets + 1 : ℝ≥0∞) / Fintype.card F128 := by
  rw [show (rv64iTailStage admitted view shape bitsOf oracle).errBound = _ + _ + _ + _ + _ from rfl,
    memoryReadStage_errBound, memoryValueStage_errBound, memoryBytecodeStage_errBound,
    cycleReductionStage_errBound, columnOpeningStage_errBound]

end BinaryJoltQed.Piop.Stages
