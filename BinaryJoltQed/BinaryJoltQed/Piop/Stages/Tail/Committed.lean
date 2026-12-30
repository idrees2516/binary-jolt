import BinaryJoltQed.Piop.Stages.Tail
import BinaryJoltQed.Piop.Stages.Memory.BlockCommitted
import BinaryJoltQed.Piop.Stages.Memory.Bytecode.CommittedCert

/-!
# The RV64I tail of a committed program

For a committed program the verifier holds no bytecode row and no image word: it holds the
committed metadata and the commitment to the static table. The tail then differs from the public
tail (`Piop/Stages/Tail.lean`) in four places. As the public tail, it covers a single segment
with no continuation, where `memory.image` always runs
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:55`).

* `memory.image` runs between `memory.read` and `memory.value`, and `memory.value` reads the
  initial memory `RamInitialInput + v` with the image value `v` that `memory.image` sends. The
  three stages run as the block `memoryReadImageValueStage` (`Memory/BlockCommitted.lean`).
* `memory.bytecode` is the committed stage `memoryBytecodeCommittedStage`: the prover sends the
  static bytecode columns at `a_bc`, and the verifier computes the folds `h_e` from them.
* `reduce.cycles` reads these folds, the prover-sent ones, in its cycle record
  (`committedCycleRecordOf`), never folds computed from the program. The verifier compares the
  sent columns with the static table only at the end of the tail, in the static opening of the
  bytecode face (`b.opening`); until then `reduce.cycles` reduces its address claim with the
  sent folds, whether or not the columns are true (`committedCycleInputClaims_iff`,
  `Piop/Stages/Tail/CommittedClaims.lean`).
* After `open.columns` the verifier checks the face claims of the bytecode face and the image face
  against the static commitment (`staticOpeningsStage`).

The block `rv64iCommittedTail` is

```
protocol
  input x
  run w ← fun _ => (memoryReadImageValueStage admitted bitsOf staticOf).script (readInputOf x)
  run b ← fun _ => (memoryBytecodeCommittedStage admitted bitsOf staticOf).script
    (bytecodeInputOf x w.read w.value)
  run c ← fun _ => (cycleReductionStage view shape).script
    (committedCycleInputOf x w.read w.value b)
  run _ ← fun _ => (columnOpeningStage view shape traceOracle).script c
  run u, oracles o ← fun _ => (staticOpeningsStage staticOracle).script
    (b.opening, w.image.opening)
  output u, oracles o
```

and the static openings `staticOpeningsStage` are the block

```
protocol
  input c
  run _ ← fun _ => (staticFaceCheckStage staticOracle .bytecode).script c.1
  run u, oracles o ← fun _ => (staticFaceCheckStage staticOracle .image).script c.2
  output u, oracles o
```

* `x` is the tail input `TailInput` of the public tail.
* `w` holds the outputs of `memory.read`, `memory.image` and `memory.value`: the read openings at
  `(a_ram, r₄)`, the image value and the face claim of the image face, and the value openings at
  `r₅`.
* `b` holds `a_bc`, `γ`, `z_bc`, the folds from the sent columns and the face claim of the
  bytecode face.
* `c` holds `r₆`, the column values and the family endpoint, as in the public tail.
* The static openings query the static oracle at exactly the two face claims `b.opening` and
  `w.image.opening` (`eval_staticOpenings`).

No script of the tail reads a bytecode row or an image word: the inputs of each stage are built
from the tail input, the earlier outputs and the committed metadata. The scripts read four fields
of `admitted.pub`, which admission builds from the program's entry PC, the header's final PC and
the statement's I/O layout and words (`Verifier/Admit.lean:489-496` and `545-548`): the I/O mask
`ioMask` and the I/O words `valIo` in the terminal check of `memory.read`
(`Piop/Stages/Memory/Read.lean:642-643`), and the entry PC `entry` and the final PC `final` in
the input claim of committed `memory.bytecode` (`claimedValue`,
`Piop/Stages/Memory/Bytecode.lean:396-397`). The error of the block is the sum of
the stage errors (`rv64iCommittedTailStage_errBound`):
`(4a + 2m + 7t + 5)/|F| + (2b + 3)/|F| + (2 + t·D)/|F| + ε_open`, with `a = log K_ram`,
`m = log` of the image words, `t = log T`, `b = log K_bc`, `D` the cycle degree and `ε_open` the
error of `open.columns`. The static openings draw nothing and add no error.

## Main definitions

* `committedCycleRecordOf`, `committedCycleInputOf`: the input of `reduce.cycles`, with the folds
  of committed `memory.bytecode`.
* `staticOpeningsStage`: the checks of the two face claims.
* `CommittedTailInputHolds`: the claims before the tail.
* `rv64iCommittedTailSpec`, `rv64iCommittedTail`, `rv64iCommittedTailStage`,
  `rv64iCommittedTailTranscript`: the block, its stage and its transcript.

## Main statements

* `staticOpenings_eq_bind`, `eval_staticOpenings`, `staticOpeningsStage_errBound`: the static
  openings are two `run` lines, check the two face claims they are given and add no error.
* `rv64iCommittedTail_eq_script`, `rv64iCommittedTail_eq_bind`: the block is the script of the
  stage and the five stage scripts bound in order.
* `eval_rv64iCommittedTail`: the verifier's checks on a full transcript, in transcript order.
* `rv64iCommittedTailStage_errBound`: the error is the sum of the stage errors.
* `rv64iCommittedTail_cert` (`Piop/Stages/Tail/CommittedCert.lean`): the tail is certified.

## Implementation notes

Rust opens the trace claim and the two face claims together, in one call of
`verify_trace_stream` at the end of `open`
(`crates/binary-jolt-verifier/src/verifier/openings.rs:263-270`). The model stands an
oracle for each opening, `TraceOracle` for the trace and `StaticFaceOracle` for the static
commitment, and checks the two face claims in a stage of their own after `open.columns`. That
stage draws nothing, so its place changes no challenge and its error is zero; the WHIR proof of
the joint opening is outside the model, as for the trace. The claims that the stages pass to
`reduce.cycles` are proved in `Piop/Stages/Tail/CommittedClaims.lean`, and the certificate is in
`Piop/Stages/Tail/CommittedCert.lean`.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-267) runs
  `memory.read` (lines 42-54), `memory.image` (55-60), `memory.value` (80-103) and
  `memory.bytecode` (105-240).
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:61-68` (`BytecodeFolds`) and
  `finish` (lines 460-494): a committed program outputs the folds of the sent columns as
  `BytecodeFolds::Sent` (lines 484-487), which
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 185-188) passes to the cycle record.
* `crates/binary-jolt-verifier/src/verifier/openings.rs::open` (lines 230-328) opens the trace
  claim together with the static face claims, which `request` (lines 345-375, called at
  line 251) gathers from the output of `memory.bytecode` and of `memory.image`.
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

variable {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}
  {shape : CycleBatchShape admitted}

/-! ## The input of `reduce.cycles` -/

/-- **The cycle record of `reduce.cycles` for a committed program**, from the tail input `x` and
the outputs `y`, `z`, `b` of `memory.read`, `memory.value` and committed `memory.bytecode`: as
`cycleRecordOf`, but the folds `h_e` are the folds `b.folds` that the verifier computed from the
prover-sent static columns, in the group order router, read, value, entry, next.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 171-279; the sent folds at lines 185-188) -/
def committedCycleRecordOf (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeCommittedOutput admitted) : CycleRecord admitted where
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
  folds := #v[b.folds .router, b.folds .read, b.folds .value, b.folds .entry, b.folds .next]

/-- **The input of `reduce.cycles` for a committed program**: the cycle record
`committedCycleRecordOf`, and the added column claims and tensor claims of the tail input. -/
def committedCycleInputOf (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeCommittedOutput admitted) : CycleInput view shape :=
  ⟨committedCycleRecordOf x y z b, x.added, x.family⟩

/-! ## The static openings -/

/-- **The static openings**: the checks of the face claim of the bytecode face and then of the
image face against the static commitment, at the end of the opening. They draw nothing, so their
error is zero. Input claims: both face claims hold. Output claims: none.
`crates/binary-jolt-verifier/src/verifier/openings.rs::open` (lines 230-328) with the face claims
of `request` (lines 345-375, called at line 251) -/
def staticOpeningsStage {shape : StaticShape} {staticOf : O.Data → StaticTable shape}
    (staticOracle : StaticFaceOracle staticOf) :
    Stage O (StaticFaceClaim shape .bytecode × StaticFaceClaim shape .image) Unit where
  spec := (staticFaceCheckStage staticOracle .bytecode).spec.append fun _ =>
    (staticFaceCheckStage staticOracle .image).specThenOutput
  script :=
    protocol
      input c
      run _ ← fun _ => (staticFaceCheckStage staticOracle .bytecode).script c.1
      run u, oracles o ← fun _ => (staticFaceCheckStage staticOracle .image).script c.2
      output u, oracles o
  Pre c d := c.1.Holds staticOf d ∧ c.2.Holds staticOf d
  Post _ _ := True
  err := (staticFaceCheckStage staticOracle .bytecode).errThen
    (staticFaceCheckStage staticOracle .image).errThenOutput
  errBound := (staticFaceCheckStage staticOracle .bytecode).errBound +
    (staticFaceCheckStage staticOracle .image).errBound

section StaticOpenings

variable {shape : StaticShape} {staticOf : O.Data → StaticTable shape}
  (staticOracle : StaticFaceOracle staticOf)

/-- **The static openings are two `run` lines and the output line**, by definition. -/
theorem staticOpenings_eq_bind
    (c : StaticFaceClaim shape .bytecode × StaticFaceClaim shape .image) :
    (staticOpeningsStage staticOracle).script c =
      ((staticFaceCheckStage staticOracle .bytecode).script c.1).bind fun _ =>
        ((staticFaceCheckStage staticOracle .image).script c.2).bind fun u => outputLine u :=
  rfl

/-- **The checks of the static openings**: on their one transcript, the check that the 128
partials of the true bytecode face at the row point of `c.1` and at `ρ_7`, the last coordinate
of the column point `ρ_col` of `c.1`, are the claimed partials of `c.1`, and then the same check
for the image face and `c.2` (`eval_staticFaceCheck`). These are the only face claims that the
verifier queries. -/
theorem eval_staticOpenings (c : StaticFaceClaim shape .bytecode × StaticFaceClaim shape .image)
    (d : O.Data) :
    ((staticOpeningsStage staticOracle).script c).eval d
        (Generic.Transcript.append _ (fun _ => _) ⟨⟩
          (Generic.Transcript.append _ (fun _ => _) ⟨⟩ ⟨⟩)) =
      ([⟨"static opening", decide (∀ i, columnPartials
          (staticFaceColumns (staticOf d) .bytecode c.1.rowPoint) (c.1.columnPoint 7) i =
            c.1.partials i)⟩,
        ⟨"static opening", decide (∀ i, columnPartials
          (staticFaceColumns (staticOf d) .image c.2.rowPoint) (c.2.columnPoint 7) i =
            c.2.partials i)⟩], (), d) := by
  rw [staticOpenings_eq_bind]
  erw [Choreo.eval_bind]
  dsimp only
  rw [eval_staticFaceCheck]
  erw [Choreo.eval_bind]
  dsimp only
  rw [eval_staticFaceCheck]
  rfl

/-- **The static openings keep the committed data**: so does each check. -/
private theorem staticOpenings_keeps
    (c : StaticFaceClaim shape .bytecode × StaticFaceClaim shape .image) (d : O.Data)
    (tr : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    (((staticOpeningsStage staticOracle).script c).eval d tr).2.2 = d :=
  eval_bind_keeps ((staticFaceCheckStage_cert staticOracle .bytecode).keeps c.1 d)
    (fun _ => eval_bind_keeps ((staticFaceCheckStage_cert staticOracle .image).keeps c.2 d)
      fun _ _ => rfl) tr

/-- **The error of the static openings** is zero: they draw nothing. -/
theorem staticOpeningsStage_errBound : (staticOpeningsStage staticOracle).errBound = 0 :=
  add_zero 0

end StaticOpenings

/-! ## The claims before the tail -/

variable (view shape) (bitsOf : O.Data → BitTable admitted)

/-- **The claims before the committed tail**, about the committed data `d`, read as the bit table
`bitsOf d` by the memory stages and as the table `view` by the cycle stages. They are those of the
public tail (`TailInputHolds`) with the membership term `κ` of `memory.bytecode` left out: in
committed `memory.bytecode` `κ` reads the halt table of the static rows, and on the honest key its
claim is the claimed halt `FinalRowHalts`, which stays (`bytecodeCommittedInputHolds_iff`).

* the claims of `memory.read` at `readInputOf x` (`ReadValueInputHolds`);
* the terms of `memory.bytecode` outside the read and value groups and other than the membership
  term: the fetched claims of `router.cycles`, the next term and the entry term;
* the bytecode mirror claim at `r₃` (`BytecodeMirrorRestricted`);
* the claimed halt (`FinalRowHalts`): the final row of the program is the halt that the
  statement's panic bit claims. It is a claim about the admitted program, which the verifier
  tests through the membership term of the static rows;
* the claims of `reduce.cycles` that no stage of the tail leaves (`RouterCycleClaims`) at the
  committed cycle input. -/
structure CommittedTailInputHolds (x : TailInput view shape) (d : O.Data) : Prop where
  /-- The claims of `memory.read`. -/
  read : ReadValueInputHolds (readInputOf x) (bitsOf d)
  /-- The terms of `memory.bytecode` that no stage of the tail leaves, other than the membership
  term `κ`. -/
  bytecode : ∀ y z t, t.group ≠ some .read → t.group ≠ some .value → t ≠ .kappa →
    claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) (bitsOf d) t
  /-- The bytecode mirror claim at `r₃`. -/
  bytecodeMirror : BytecodeMirrorRestricted admitted x.r₃ (bitsOf d)
  /-- The final row is the claimed halt. -/
  halts : FinalRowHalts admitted.widths admitted.pub admitted.statement.panic
  /-- The claims of `reduce.cycles` that no stage of the tail leaves. -/
  cycles : ∀ y z b, RouterCycleClaims view shape (committedCycleInputOf x y z b) d

/-! ## The block -/

variable (admitted) (staticOf : O.Data → StaticTable admitted.committedMeta.shape)
  (traceOracle : TraceOracle view) (staticOracle : StaticFaceOracle staticOf)

/-- **The messages and challenges of the committed tail**: those of the block
`memory.read -> memory.image -> memory.value`, of committed `memory.bytecode`, of
`reduce.cycles`, of `open.columns` and of the static openings, and the output line. -/
abbrev rv64iCommittedTailSpec : OracleProtocolSpec :=
  (memoryReadImageValueStage admitted bitsOf staticOf).spec.append fun _ =>
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec.append fun _ =>
      (cycleReductionStage view shape).spec.append fun _ =>
        (columnOpeningStage view shape traceOracle).spec.append fun _ =>
          (staticOpeningsStage staticOracle).specThenOutput

/-- **The RV64I tail of a committed program**: the memory block, committed `memory.bytecode`,
`reduce.cycles`, `open.columns` and the static openings, each on the input built from the tail
input and the earlier outputs. -/
def rv64iCommittedTail : Choreo.OracleScript (TailInput view shape) O Unit O
    (rv64iCommittedTailSpec admitted view shape bitsOf staticOf traceOracle staticOracle)
    Unit Unit :=
  protocol
    input x
    run w ← fun _ => (memoryReadImageValueStage admitted bitsOf staticOf).script (readInputOf x)
    run b ← fun _ => (memoryBytecodeCommittedStage admitted bitsOf staticOf).script
      (bytecodeInputOf x w.read w.value)
    run c ← fun _ => (cycleReductionStage view shape).script
      (committedCycleInputOf x w.read w.value b)
    run _ ← fun _ => (columnOpeningStage view shape traceOracle).script c
    run u, oracles o ← fun _ => (staticOpeningsStage staticOracle).script
      (b.opening, w.image.opening)
    output u, oracles o

/-- **The committed tail as a stage**, from the claims before the tail
(`CommittedTailInputHolds`) to nothing pending. Each challenge is charged by the stage that draws
it, and the error bound is the sum of the stage bounds. -/
def rv64iCommittedTailStage : Stage O (TailInput view shape) Unit where
  spec := rv64iCommittedTailSpec admitted view shape bitsOf staticOf traceOracle staticOracle
  script := rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle
  Pre x d := CommittedTailInputHolds view shape bitsOf x d
  Post _ _ := True
  err := (memoryReadImageValueStage admitted bitsOf staticOf).errThen <|
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).errThen <|
      (cycleReductionStage view shape).errThen <|
        (columnOpeningStage view shape traceOracle).errThen
          (staticOpeningsStage staticOracle).errThenOutput
  errBound := (memoryReadImageValueStage admitted bitsOf staticOf).errBound +
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).errBound +
    (cycleReductionStage view shape).errBound +
    (columnOpeningStage view shape traceOracle).errBound +
    (staticOpeningsStage staticOracle).errBound

/-- **The block is the script of the stage**, by definition. -/
theorem rv64iCommittedTail_eq_script :
    rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle =
      (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle
        staticOracle).script :=
  rfl

/-- **The block is five `run` lines and the output line**, by definition. -/
theorem rv64iCommittedTail_eq_bind (x : TailInput view shape) :
    rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle x =
      ((memoryReadImageValueStage admitted bitsOf staticOf).script (readInputOf x)).bind fun w =>
        ((memoryBytecodeCommittedStage admitted bitsOf staticOf).script
          (bytecodeInputOf x w.read w.value)).bind fun b =>
          ((cycleReductionStage view shape).script
            (committedCycleInputOf x w.read w.value b)).bind fun c =>
            ((columnOpeningStage view shape traceOracle).script c).bind fun _ =>
              ((staticOpeningsStage staticOracle).script (b.opening, w.image.opening)).bind
                fun u => outputLine u :=
  rfl

/-- **The transcript of the committed tail**: the transcripts of the memory block (`trBlock`),
committed `memory.bytecode` (`trBytecode`), `reduce.cycles` (`trCycles`), `open.columns`
(`trOpen`) and the static openings (`trStatic`), in order. -/
def rv64iCommittedTailTranscript
    (trBlock : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape traceOracle).spec)
    (trStatic : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    OracleTranscript
      (rv64iCommittedTailSpec admitted view shape bitsOf staticOf traceOracle staticOracle) :=
  Generic.Transcript.append _ (fun _ => _) trBlock <|
    Generic.Transcript.append _ (fun _ => _) trBytecode <|
      Generic.Transcript.append _ (fun _ => _) trCycles <|
        Generic.Transcript.append _ (fun _ => _) trOpen <|
          Generic.Transcript.append _ (fun _ => _) trStatic ⟨⟩

/-- **The checks of a `run` line followed by the rest of a block**, for a stage `s` that keeps
the committed data on every transcript, as `Stage.Cert.eval_bind`. -/
private theorem eval_bind_of_keeps {In Out B : Type} {q : OracleProtocolSpec} {s : Stage O In Out}
    (keeps : ∀ x d tr, ((s.script x).eval d tr).2.2 = d)
    (k : Out → Choreo .oracle (.base O) O Unit Unit B q) (x : In) (d : O.Data)
    (tr₁ : OracleTranscript s.spec) (tr : OracleTranscript q) :
    ((s.script x).bind k).eval d (Generic.Transcript.append _ (fun _ => _) tr₁ tr) =
      (((s.script x).eval d tr₁).1 ++ ((k ((s.script x).eval d tr₁).2.1).eval d tr).1,
        ((k ((s.script x).eval d tr₁).2.1).eval d tr).2) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [keeps x d tr₁]

/-- **The memory block keeps the committed data**: so does each of its stages. -/
private theorem memoryReadImageValueStage_keepsData (x : ReadInput admitted) (d : O.Data)
    (tr : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec) :
    (((memoryReadImageValueStage admitted bitsOf staticOf).script x).eval d tr).2.2 = d := by
  rw [show (memoryReadImageValueStage admitted bitsOf staticOf).script x =
    memoryReadImageValue admitted bitsOf staticOf x from rfl, memoryReadImageValue_eq_bind]
  exact eval_bind_keeps ((memoryReadStage_cert admitted bitsOf).keeps x d)
    (fun y => eval_bind_keeps (memoryImage_keeps _ staticOf (imageInputOfRead y.openings) d)
      fun _ => eval_bind_keeps ((memoryValueStageAt_cert admitted bitsOf id).keeps _ d)
        fun _ _ => rfl) tr

/-- **Committed `memory.bytecode` keeps the committed data**: so do the address reduction and the
draw of `ρ_col`. -/
private theorem memoryBytecodeCommittedStage_keepsData (x : BytecodeInput admitted) (d : O.Data)
    (tr : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec) :
    (((memoryBytecodeCommittedStage admitted bitsOf staticOf).script x).eval d tr).2.2 = d :=
  eval_bind_keeps (s := (bytecodeCommittedAddressStage admitted bitsOf staticOf).script x)
    ((bytecodeCommittedAddressStage_cert admitted bitsOf staticOf).keeps x d)
    (fun y => eval_bind_keeps (s := (bytecodeStaticColDrawStage admitted bitsOf staticOf).script y)
      (by rintro ⟨_, ⟨⟩⟩; rfl) fun _ _ => rfl) tr

/-- **The verifier's checks**, in transcript order: those of the memory block
(`eval_memoryReadImageValue`), of committed `memory.bytecode` on the input built from the read
and value outputs (`eval_memoryBytecodeCommitted`), of `reduce.cycles` on the committed cycle
input, whose folds are the output folds of `memory.bytecode` (`eval_cycleReduction`), of
`open.columns` on its output (`eval_columnOpeningStage`), and of the static openings at the face
claim of `memory.bytecode` and that of `memory.image` (`eval_staticOpenings`). The tail outputs
nothing and keeps the committed data. -/
theorem eval_rv64iCommittedTail (x : TailInput view shape) (d : O.Data)
    (trBlock : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape traceOracle).spec)
    (trStatic : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    (rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle x).eval d
        (rv64iCommittedTailTranscript admitted view shape bitsOf staticOf traceOracle staticOracle
          trBlock trBytecode trCycles trOpen trStatic) =
      let block := ((memoryReadImageValueStage admitted bitsOf staticOf).script
        (readInputOf x)).eval d trBlock
      let bytecode := ((memoryBytecodeCommittedStage admitted bitsOf staticOf).script
        (bytecodeInputOf x block.2.1.read block.2.1.value)).eval d trBytecode
      let cycles := ((cycleReductionStage view shape).script
        (committedCycleInputOf x block.2.1.read block.2.1.value bytecode.2.1)).eval d trCycles
      let opening := ((columnOpeningStage view shape traceOracle).script cycles.2.1).eval d trOpen
      let statics := ((staticOpeningsStage staticOracle).script
        (bytecode.2.1.opening, block.2.1.image.opening)).eval d trStatic
      (block.1 ++ (bytecode.1 ++ (cycles.1 ++ (opening.1 ++ statics.1))), (), d) := by
  rw [rv64iCommittedTail_eq_bind, rv64iCommittedTailTranscript,
    eval_bind_of_keeps (memoryReadImageValueStage_keepsData admitted bitsOf staticOf),
    eval_bind_of_keeps (memoryBytecodeCommittedStage_keepsData admitted bitsOf staticOf),
    Stage.Cert.eval_bind (cycleReductionStage_cert view shape),
    Stage.Cert.eval_bind (columnOpeningStage_cert view shape traceOracle),
    eval_bind_of_keeps (staticOpenings_keeps staticOracle)]
  exact Prod.ext (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·)
    (congrArg (_ ++ ·) (List.append_nil _))))) rfl

/-- **The error of the committed tail** is the sum of the stage errors: `(4a + 2m + 7t + 5) / |F|`
for the memory block (`memoryReadImageValueStage_errBound`), `(2b + 3) / |F|` for committed
`memory.bytecode`, `(2 + t D) / |F|` for `reduce.cycles` and, for `open.columns`,
`(2 + 2 n) / |F|` when the family defers and `(s + 1) / |F|` otherwise, with `a = log K_ram`,
`m` the log of the number of image words, `t = log T`, `b = log K_bc`, the cycle degree `D`, the
`n` rounds of the deferred opening and `s = log P_T`. The static openings add nothing. -/
theorem rv64iCommittedTailStage_errBound :
    (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle
        staticOracle).errBound =
      (4 * admitted.logKRam + 2 * admitted.program.logImageWords + 7 * admitted.logT + 5 :
          ℝ≥0∞) / Fintype.card F128 +
        (2 * admitted.logKBytecode + 3 : ℝ≥0∞) / Fintype.card F128 +
        (2 + admitted.logT * cycleDegree admitted : ℝ≥0∞) / Fintype.card F128 +
        if familyDeferred view shape then
          (2 + 2 * openingRounds view : ℝ≥0∞) / Fintype.card F128
        else (view.logTraceSheets + 1 : ℝ≥0∞) / Fintype.card F128 := by
  rw [show (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle
      staticOracle).errBound = _ + _ + _ + _ + _ from rfl,
    memoryReadImageValueStage_errBound, memoryBytecodeCommittedStage_errBound,
    cycleReductionStage_errBound, columnOpeningStage_errBound, staticOpeningsStage_errBound,
    add_zero]

end BinaryJoltQed.Piop.Stages
