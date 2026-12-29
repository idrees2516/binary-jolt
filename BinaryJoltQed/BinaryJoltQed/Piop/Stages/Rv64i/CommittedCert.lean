import BinaryJoltQed.Piop.Stages.Rv64i.Cert
import BinaryJoltQed.Piop.Stages.Tail.CommittedCert

/-!
# The certificate of the committed RV64I PIOP

This file composes the RV64I PIOP of a committed program into one certified stage,
`rv64iCommittedStage`, from the empty input of `spartan.outer` to nothing pending. The verifier
holds the committed metadata and the commitment to the static table, not the program rows. Its
script is the block `rv64iCommitted` (`rv64iCommitted_eq_script`), the front chain of the public
mode and then the committed tail:

```
protocol
  input x
  run w ← fun _ => (frontChain admitted bitsOf).script x
  run u, oracles o ← fun _ =>
    (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle staticOracle).script
      (tailInputOf mirror w)
  output u, oracles o
```

with `shape = plainRv64iShape mirror` (no added column claim, no family). Unfolded through
`frontChain` and `rv64iCommittedTail`, the block runs, in transcript order,

```
  run y ← fun _ => (spartanOuterStage admitted bitsOf).script x
  run s ← fun _ => (routerSlotsDeferredStage admitted bitsOf).script y
  run w ← fun _ => (routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput
  run r ← fun _ => (memoryReadImageValueStage admitted bitsOf staticOf).script
    (readInputOf (tailInputOf mirror w))
  run b ← fun _ => (memoryBytecodeCommittedStage admitted bitsOf staticOf).script
    (bytecodeInputOf (tailInputOf mirror w) r.read r.value)
  run c ← fun _ => (cycleReductionStage view shape).script
    (committedCycleInputOf (tailInputOf mirror w) r.read r.value b)
  run _ ← fun _ => (columnOpeningStage view shape traceOracle).script c
  run u, oracles o ← fun _ => (staticOpeningsStage staticOracle).script
    (b.opening, r.image.opening)
```

The first three lines are the front chain (`frontChain`), the rest the committed tail
(`rv64iCommittedTailStage`); `r` holds the outputs of `memory.read`, `memory.image` and
`memory.value`. The verifier's checks are those of these stages in this order
(`eval_rv64iCommitted`). `spartan.outer`, `router.slots`, `router.cycles`, `memory.read`,
`memory.value`, `reduce.cycles` and `open.columns` make the checks of the public mode
(`Rv64i/Cert.lean`), with these differences:

* `memory.image` runs after `memory.read`, at its point `(a_ram, p)`: the prover sends
  `v = RamInitialImage`; the verifier draws `β`, runs `m` rounds of degree two to `u`, receives
  the 256 columns of the image face at the row point `u_row`, checks the terminal equation
  (`eval_memoryImage`) and draws the column point `ρ_col` of the image face. `memory.value` then
  runs at the initial memory `ι = RamInitialInput(a_ram, p) + v`.
* Committed `memory.bytecode` has no halt check. The verifier draws `γ` and `β`, runs `b` rounds
  of degree two to `a_bc`, receives `z_bc` and the 256 static bytecode columns `c` at `a_bc`,
  checks `v' = β (z_bc + γ_κ eq(f, a_bc) H(c))`, with `f` the final row of the committed
  metadata and `H(c)` the halt term of `c` (`eval_memoryBytecodeCommitted`), draws `ρ_col` of the
  bytecode face, and outputs the folds `h_e` computed from `c` and the face claim of `c`.
* `reduce.cycles` weighs the bytecode read with these folds `h_e`, not with folds of the program
  rows (`committedCycleRecordOf`).
* The static openings draw nothing. For the bytecode face and then the image face, the verifier
  checks that the 128 partials of the static face at the row point of the face claim and at
  `ρ_7`, the last coordinate of its `ρ_col`, are the claimed partials (`eval_staticOpenings`).

The committed scripts read four fields of `admitted.pub` and no program row: the terminal check
of `memory.read` reads the I/O mask `ioMask` and the I/O words `valIo`
(`Piop/Stages/Memory/Read.lean:642-643`), and the input claim of committed `memory.bytecode`
reads the entry PC `entry` and the final PC `final` (`claimedValue`,
`Piop/Stages/Memory/Bytecode.lean:396-397`). Admission builds these four fields from the
program's entry PC, the header's final PC and the statement's I/O layout and words
(`Admitted.ioMask`, `Admitted.valIo`, `Admitted.pubAt`, `Verifier/Admit.lean:489-496` and
`545-548`), all of which the committed verifier holds. No script reads a bytecode row or an image
word: the committed tail builds each stage input from the tail input, the earlier outputs and the
committed metadata, and the router stages of the front chain read the admitted rows only in the
honest factors of their batches (for example `sourceFactor`,
`Piop/Stages/Router/Cycles.lean:188-190`), which are the prover's.

The input claims are those of the public mode, `Rv64iPre` (`rv64iCommittedStage_pre`): the claims
of the front chain and `FinalRowHalts`, the claim that the final row of the admitted program is the
halt that the statement's panic bit claims. In the committed mode the verifier tests that claim
through the membership term `κ` of committed `memory.bytecode`, which reads the halt table of the
static rows at the final row; the verifier adds this halt check to the address batch
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:310-316`). On the honest key
the claim of `κ` is `FinalRowHalts` (`bytecodeCommittedInputHolds_iff`). The seam
`routerCyclesDeferred_post_iff_committedTailPre` shows that the output claims of `router.cycles`
with `FinalRowHalts` are exactly the claims before the committed tail.

The error is the sum of the stage errors (`rv64iCommittedStage_errBound`),

```
((4t + 25) + 36 + (5t + 1) + (4a + 2m + 7t + 5) + (2b + 3) + (2 + t D) + (s + 1)) / |F|
  = (4a + 2b + 2m + (16 + D) t + s + 73) / |F|
```

for `a = log K_ram`, `b = log K_bc`, `m` the log of the number of image words, `t = log T`,
`s = log P_T` and the cycle degree `D`. Against the public mode, `memory.image` adds `2m + 2`,
committed `memory.bytecode` adds one for the draw of `ρ_col` of the bytecode face, and the static
openings draw nothing.

These caveats bound what this certificate says.

* **The static table is the honest key, by trusted key generation.** `rv64iCommitted_cert`
  assumes `StaticEncodes`: the static table that the static commitment holds is the packed sheet
  of the admitted rows and the admitted image words. No verifier check gives this. Rust derives
  the key from the program in the trusted preprocessing
  (`crates/binary-jolt-prover/src/key.rs:330-341`, `derive_program_key`, which commits the
  static rows through `commit_described` in `commit_static_rows`,
  `crates/binary-jolt-prover/src/key.rs:438-461`), and the verifier retains a key derived
  locally or supplied by that pipeline
  (`crates/binary-jolt-verifier/src/preprocessing.rs:62-69`,
  `VerifierPreprocessing::committed`). A key that decodes is not trusted by that alone
  (`crates/binary-jolt-prover/src/key.rs:333-334`).
* **The commitment openings stay outside the model.** As in `Rv64i/Cert.lean`, `TableAgrees`
  (the trace view and the bit table read the same committed data) is a hypothesis, and
  `open.columns` and the static openings check their claims against ideal oracles (`TraceOracle`,
  `StaticFaceOracle`). Rust opens the trace claim and the two face claims in one WHIR call
  (`crates/binary-jolt-verifier/src/verifier/openings.rs:263-270`), whose soundness error
  is not in `rv64iCommittedStage_errBound`.
* **The segment is single.** `memory.image` runs only for a committed program whose role has no
  input (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:55`), and the committed halt
  check only when the role has no output
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:310-316`). The stage models
  one segment with no continuation: a chunk that receives a memory snapshot skips `memory.image`,
  and a chunk that passes its state on skips the halt check.
* **Some caveats of `Rv64i/Cert.lean` carry over.** Grinding and the wire format sit below the
  model; `TableAgrees` also forces every sheet-0 cell of the committed data to be 0 or 1; on the
  plain shape `open.columns` never queries the oracle of the committed table; and the
  configuration is plain RV64I, with no advice, exit cell, Keccak, port or product family. The
  program is committed, not public: the verifier retains a committed key, `memory.image` and the
  static openings run, and `check_final_pc` enters through admission
  (`CommittedMeta.finalChecked`). Rust runs `Bytecode::check_aperture` for a committed program
  too, when it validates the key (`crates/binary-jolt-verifier/src/key.rs:247-258`, in
  `ProgramMetadata::validate_words`) and again, with `check_final_pc`, when it builds the
  bytecode address relation
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:59-63`,
  `BytecodeReadAddress::new`, which `batch_from_points` calls for both program kinds,
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:292-303`).
  No committed script models it, as in the public mode: it reads no prover message and no
  challenge, and admission gives its alignment and no-wrap conditions (`Admitted.pcRange`,
  `PcRangeFits`), which `CommittedMeta` does not keep.
* **The Sail bridge is in `Piop/Stages/Sail/Committed.lean`.** With `rv64iCommitted_cert`, it
  proves the stage round-by-round sound whenever the instance has no halting Sail run
  (`rv64iCommittedStage_haltingSailRun_sound`). It has no analogue of
  `rv64iStage_haltingSailRun_sound_of_admit`, because the model has no admission of a committed
  program.

## Main definitions

* `rv64iCommittedStage`: the front chain, then the committed tail, under `FinalRowHalts`.
* `rv64iCommitted`, `rv64iCommittedSpec`: the block of the stage and its messages and challenges.
* `rv64iCommittedTranscript`: the transcript of the block, from the transcripts of the stages.

## Main statements

* `routerCyclesDeferred_post_iff_committedTailPre`: the seam between the front chain and the
  committed tail.
* `committedTailInputHolds_iff`: the claims before the committed tail are those before the
  public tail.
* `rv64iCommitted_eq_script`, `eval_rv64iCommitted`: the block is the script of the stage, and the
  verifier's checks are those of the stages in transcript order.
* `rv64iCommittedStage_pre`, `rv64iCommittedStage_post`, `rv64iCommittedStage_errBound`: the
  claims and the error.
* `rv64iCommitted_cert`: the stage is certified under `TableAgrees` and `StaticEncodes`.
* `rv64iCommitted_cert_rust`: `rv64iCommitted_cert` at the mirror set of Rust (`rustMirrorSet`).

## Implementation notes

The seam does not take `StaticEncodes`: the claims before the committed tail contain
`FinalRowHalts` itself (`CommittedTailInputHolds.halts`), and the certificate of the tail uses
`StaticEncodes` to turn the claim of `κ` into it (`rv64iCommittedTail_cert`). The stage puts
`FinalRowHalts` beside the whole sequence, as `rv64iStage` does, so that `Stage.Cert.seq_assuming`
composes the two certificates.

## References

* `crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100): the stages, then the
  openings.
* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-267): the memory
  stages of the committed tail, `memory.image` at lines 55-60.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ## The seam -/

section Seam

variable {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}
  {shape : CycleBatchShape admitted}

/-- **The cycle input `c` carries the router part of the tail input `x`**: the slot point, `r₃`,
the four router claims, the added column claims and the tensor claims. The cycle inputs of the
public and of the committed tail carry it at every output of the memory stages. -/
private structure RouterPartOf (x : TailInput view shape) (c : CycleInput view shape) : Prop where
  /-- The slot point `x_s` of `router.slots`. -/
  slotPoint : c.base.x = Vector.ofFn x.x
  /-- The cycle point `r₃`. -/
  cyclePoint : c.base.r₃ = Vector.ofFn x.r₃
  /-- The claim `VariantBits(x_{s,0:10}, r₃)` of `router.cycles`. -/
  variantBits : c.base.claims.variantBits = x.variantBits
  /-- The claim `Pos₀(x_{s,6:9}, r₃)` of `router.cycles`. -/
  posRa0 : c.base.claims.posRa0 = x.posRa0
  /-- The claim `Pos₁(x_{s,9:12}, r₃)` of `router.cycles`. -/
  posRa1 : c.base.claims.posRa1 = x.posRa1
  /-- The claim `ShouldBranch(r₃)` of `router.cycles`. -/
  shouldBranch : c.base.claims.shouldBranch = x.shouldBranch
  /-- The added column claims of `reduce.cycles`. -/
  added : c.added = x.added
  /-- The tensor claims of the family records. -/
  family : c.family = x.family

/-- **The claims of `reduce.cycles` that no stage of the tail leaves read only the router part of
the cycle input** (`untestedMirror_transport` for the mirror identities), so they pass between
two cycle inputs that carry the router part of the same tail input. -/
private theorem routerCycleClaims_of_routerPartOf (x : TailInput view shape)
    {c c' : CycleInput view shape} {d : O.Data} (h : RouterCycleClaims view shape c d)
    (p : RouterPartOf x c) (q : RouterPartOf x c') : RouterCycleClaims view shape c' d := by
  have hx := p.slotPoint.trans q.slotPoint.symm
  have hr := p.cyclePoint.trans q.cyclePoint.symm
  exact
    { variantBits := by rw [q.variantBits, ← hx, ← hr, ← p.variantBits]; exact h.variantBits
      pos₀ := by rw [q.posRa0, ← hx, ← hr, ← p.posRa0]; exact h.pos₀
      pos₁ := by rw [q.posRa1, ← hx, ← hr, ← p.posRa1]; exact h.pos₁
      shouldBranch := by rw [q.shouldBranch, ← hr, ← p.shouldBranch]; exact h.shouldBranch
      added := by rw [q.added, ← hr, ← p.added]; exact h.added
      family := by rw [q.family, ← p.family]; exact h.family
      mirror := fun k n₁ n₂ => untestedMirror_transport c c' d k hx hr n₁ n₂ (h.mirror k n₁ n₂) }

variable (bitsOf : O.Data → BitTable admitted)

/-- **The claims before the committed tail are those before the public tail**: the public claims
add the membership term `κ`, which `FinalRowHalts` implies (`finalRowValid_of_finalRowHalts`,
`bytecodeTerm_kappa_iff`), and the claims of `reduce.cycles` that no stage of the tail leaves read
neither the folds nor the outputs of `memory.bytecode` (`routerCycleClaims_of_routerPartOf`). -/
theorem committedTailInputHolds_iff (x : TailInput view shape) (d : O.Data) :
    CommittedTailInputHolds view shape bitsOf x d ↔ TailInputHolds view shape bitsOf x d := by
  constructor
  · rintro ⟨read, bytecode, mirror, halts, cycles⟩
    refine ⟨read, fun y z t h₁ h₂ => ?_, mirror, halts, fun y z b =>
      routerCycleClaims_of_routerPartOf x
        (cycles y z ⟨b.input, b.γ, b.aBc, b.zBc, fun _ => 0, ⟨0, 0, 0⟩⟩)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    by_cases hk : t = .kappa
    · subst hk
      exact (bytecodeTerm_kappa_iff x y z (bitsOf d)).2 (finalRowValid_of_finalRowHalts halts)
    · exact bytecode y z t h₁ h₂ hk
  · rintro ⟨read, bytecode, mirror, halts, cycles⟩
    exact ⟨read, fun y z t h₁ h₂ _ => bytecode y z t h₁ h₂, mirror, halts, fun y z b =>
      routerCycleClaims_of_routerPartOf x (cycles y z ⟨b.input, b.γ, b.aBc, b.zBc⟩)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **The output claims of `router.cycles` with the claims it binds at `r₃`, and the claimed halt
of the final row, are exactly the claims before the committed RV64I tail**, at the tail input
`tailInputOf mirror y`, when the two readings of the committed data agree: they are the claims
before the public tail (`routerCyclesDeferred_post_iff_tailPre`), which are those before the
committed tail (`committedTailInputHolds_iff`). -/
theorem routerCyclesDeferred_post_iff_committedTailPre (agrees : TableAgrees view bitsOf)
    (mirror : MirrorSet admitted.widths) (y : RouterCyclesOutput admitted) (d : O.Data) :
    (routerCyclesDeferredStage admitted bitsOf).Post y d ∧
        FinalRowHalts admitted.widths admitted.pub admitted.statement.panic ↔
      CommittedTailInputHolds view (plainRv64iShape mirror) bitsOf (tailInputOf mirror y) d :=
  (routerCyclesDeferred_post_iff_tailPre bitsOf agrees mirror y d).trans
    (committedTailInputHolds_iff bitsOf _ d).symm

end Seam

/-! ## The stage -/

variable (admitted : Admitted) {O : OracleBundle} (view : TableView admitted O)
  (mirror : MirrorSet admitted.widths) (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape) (traceOracle : TraceOracle view)
  (staticOracle : StaticFaceOracle staticOf)

/-- **The committed RV64I PIOP**: the front chain `spartan.outer`, `router.slots`,
`router.cycles` (`frontChain`), then the committed tail on the plain RV64I shape at the input
`tailInputOf mirror y` built from the output `y` of `router.cycles`. The input claims are
`Rv64iPre` (`rv64iCommittedStage_pre`), the output claim is `True`, and the verifier's checks are
those of the stages in transcript order (`eval_rv64iCommitted`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) -/
def rv64iCommittedStage : Stage O SpartanOuterInput Unit :=
  ((frontChain admitted bitsOf).seq
    (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
      staticOracle) (tailInputOf mirror)).assuming fun _ =>
    FinalRowHalts admitted.widths admitted.pub admitted.statement.panic

/-- **The messages and challenges of the committed RV64I PIOP**: those of the front chain, then
those of the committed tail and the output line. -/
abbrev rv64iCommittedSpec : OracleProtocolSpec :=
  (frontChain admitted bitsOf).spec.append fun _ =>
    (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
      staticOracle).specThenOutput

/-- **The committed RV64I PIOP as a block**: the front chain on the empty input, then the
committed tail on the input `tailInputOf mirror w` built from the output `w` of `router.cycles`. -/
def rv64iCommitted : Choreo.OracleScript SpartanOuterInput O Unit O
    (rv64iCommittedSpec admitted view mirror bitsOf staticOf traceOracle staticOracle) Unit Unit :=
  protocol
    input x
    run w ← fun _ => (frontChain admitted bitsOf).script x
    run u, oracles o ← fun _ =>
      (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
        staticOracle).script (tailInputOf mirror w)
    output u, oracles o

/-- **The block is the script of `rv64iCommittedStage`**, by definition. -/
theorem rv64iCommitted_eq_script :
    rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle =
      (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).script :=
  rfl

/-- **The transcript of the committed RV64I PIOP**: the transcripts of the front chain
(`frontChainTranscript`) and of the committed tail (`rv64iCommittedTailTranscript`), in order. -/
def rv64iCommittedTranscript
    (trOuter : OracleTranscript (spartanOuterStage admitted bitsOf).spec)
    (trSlots : OracleTranscript (routerSlotsDeferredStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (routerCyclesDeferredStage admitted bitsOf).spec)
    (trBlock : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec)
    (trReduce : OracleTranscript (cycleReductionStage view (plainRv64iShape mirror)).spec)
    (trOpen : OracleTranscript
      (columnOpeningStage view (plainRv64iShape mirror) traceOracle).spec)
    (trStatic : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    OracleTranscript (rv64iCommittedSpec admitted view mirror bitsOf staticOf traceOracle
      staticOracle) :=
  (frontChain admitted bitsOf).seqTranscript
    (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
      staticOracle)
    (input := tailInputOf mirror) (frontChainTranscript admitted bitsOf trOuter trSlots trCycles)
    (rv64iCommittedTailTranscript admitted view (plainRv64iShape mirror) bitsOf staticOf
      traceOracle staticOracle trBlock trBytecode trReduce trOpen trStatic)

/-- **The verifier's checks**, in transcript order: those of the front chain (`eval_frontChain`)
and those of the committed tail (`eval_rv64iCommittedTail`) at `w = tailInputOf mirror router.2.1`,
the input built from the output of `router.cycles`: the memory block `memory.read`,
`memory.image`, `memory.value`, committed `memory.bytecode`, `reduce.cycles` with the folds of the
sent columns, `open.columns`, and the static openings at the face claims of `memory.bytecode` and
`memory.image`. The PIOP outputs nothing and keeps the committed data. -/
theorem eval_rv64iCommitted (x : SpartanOuterInput) (d : O.Data)
    (trOuter : OracleTranscript (spartanOuterStage admitted bitsOf).spec)
    (trSlots : OracleTranscript (routerSlotsDeferredStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (routerCyclesDeferredStage admitted bitsOf).spec)
    (trBlock : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec)
    (trBytecode : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec)
    (trReduce : OracleTranscript (cycleReductionStage view (plainRv64iShape mirror)).spec)
    (trOpen : OracleTranscript
      (columnOpeningStage view (plainRv64iShape mirror) traceOracle).spec)
    (trStatic : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    (rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x).eval d
        (rv64iCommittedTranscript admitted view mirror bitsOf staticOf traceOracle staticOracle
          trOuter trSlots trCycles trBlock trBytecode trReduce trOpen trStatic) =
      let outer := ((spartanOuterStage admitted bitsOf).script x).eval d trOuter
      let slots := ((routerSlotsDeferredStage admitted bitsOf).script outer.2.1).eval d trSlots
      let router := ((routerCyclesDeferredStage admitted bitsOf).script
        slots.2.1.cyclesInput).eval d trCycles
      let w := tailInputOf (view := view) mirror router.2.1
      let block := ((memoryReadImageValueStage admitted bitsOf staticOf).script
        (readInputOf w)).eval d trBlock
      let bytecode := ((memoryBytecodeCommittedStage admitted bitsOf staticOf).script
        (bytecodeInputOf w block.2.1.read block.2.1.value)).eval d trBytecode
      let reduce := ((cycleReductionStage view (plainRv64iShape mirror)).script
        (committedCycleInputOf w block.2.1.read block.2.1.value bytecode.2.1)).eval d trReduce
      let opening := ((columnOpeningStage view (plainRv64iShape mirror) traceOracle).script
        reduce.2.1).eval d trOpen
      let statics := ((staticOpeningsStage staticOracle).script
        (bytecode.2.1.opening, block.2.1.image.opening)).eval d trStatic
      (outer.1 ++ (slots.1 ++ (router.1 ++ (block.1 ++ (bytecode.1 ++ (reduce.1 ++
        (opening.1 ++ statics.1)))))), (), d) := by
  rw [rv64iCommitted_eq_script]
  refine (Stage.eval_seq_keeps (frontChain_cert admitted bitsOf)
    (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
      staticOracle) (tailInputOf mirror) x d _ _).trans ?_
  have tail (w : TailInput view (plainRv64iShape mirror)) :
      ((rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
          staticOracle).script w).eval d
          (rv64iCommittedTailTranscript admitted view (plainRv64iShape mirror) bitsOf staticOf
            traceOracle staticOracle trBlock trBytecode trReduce trOpen trStatic) = _ :=
    eval_rv64iCommittedTail admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
      staticOracle w d trBlock trBytecode trReduce trOpen trStatic
  rw [eval_frontChain, tail]
  dsimp only
  rw [List.append_assoc, List.append_assoc]

/-! ## The claims, the error and the certificate -/

/-- **The input claims of `rv64iCommittedStage` are `Rv64iPre`**, those of the public mode: the
claims of the front chain (`frontChain_pre`) and the claimed halt of the final row. -/
theorem rv64iCommittedStage_pre (x : SpartanOuterInput) (d : O.Data) :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Pre x d ↔
      Rv64iPre admitted bitsOf d :=
  (and_congr_left' (frontChain_pre admitted bitsOf x d)).trans
    ⟨fun ⟨⟨s, e, o, p, c⟩, f⟩ => ⟨s, e, o, p, c, f⟩,
      fun ⟨s, e, o, p, c, f⟩ => ⟨⟨s, e, o, p, c⟩, f⟩⟩

/-- **The output claim of `rv64iCommittedStage` is `True`**: the static openings leave no
claim. -/
theorem rv64iCommittedStage_post (u : Unit) (d : O.Data) :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Post u d ↔
      True :=
  Iff.rfl

/-- **The error of the committed RV64I PIOP** is `(4a + 2b + 2m + (16 + D) t + s + 73) / |F|`,
with `a = log K_ram`, `b = log K_bc`, `m` the log of the number of image words, `t = log T`,
`s = log P_T` and the cycle degree `D`: the sum of `(4t + 25) / |F|` for `spartan.outer`,
`36 / |F|` for `router.slots`, `(5t + 1) / |F|` for `router.cycles`, and the errors of the
committed tail (`rv64iCommittedTailStage_errBound`), where `open.columns` takes the direct path
because the plain shape has no family. It excludes the soundness error of the WHIR opening that
replaces the oracles of the packed trace rows and of the static table. -/
theorem rv64iCommittedStage_errBound :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).errBound =
      (4 * admitted.logKRam + 2 * admitted.logKBytecode + 2 * admitted.program.logImageWords +
        (16 + cycleDegree admitted) * admitted.logT + view.logTraceSheets + 73 : ℝ≥0∞) /
        Fintype.card F128 := by
  rw [show (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle
      staticOracle).errBound =
      (spartanOuterStage admitted bitsOf).errBound +
        (routerSlotsDeferredStage admitted bitsOf).errBound +
        (routerCyclesDeferredStage admitted bitsOf).errBound +
        (rv64iCommittedTailStage admitted view (plainRv64iShape mirror) bitsOf staticOf
          traceOracle staticOracle).errBound from rfl,
    spartanOuterStage_errBound, routerSlotsDeferredStage_errBound,
    routerCyclesDeferredStage_errBound, rv64iCommittedTailStage_errBound,
    show familyDeferred view (plainRv64iShape mirror) = false from rfl]
  simp only [Bool.false_eq_true, ite_false, ENNReal.div_add_div_same]
  congr 1
  ring

/-- **The committed RV64I PIOP is certified**, with the error `rv64iCommittedStage_errBound`,
when the trace view and the bit table read the same committed data (`TableAgrees`) and the static
table is the honest key of the admitted program (`StaticEncodes`). Trusted key generation gives
`StaticEncodes`, not a check of the verifier (module docstring). The front chain is certified
(`frontChain_cert`), the committed tail is certified (`rv64iCommittedTail_cert`), and the output
claims of the front chain with `FinalRowHalts` are exactly the input claims of the committed tail
(`routerCyclesDeferred_post_iff_committedTailPre`). -/
theorem rv64iCommitted_cert (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Cert :=
  (frontChain_cert admitted bitsOf).seq_assuming
    (rv64iCommittedTail_cert view (plainRv64iShape mirror) traceOracle staticOracle agrees
      encodes)
    (fun y d post final =>
      (routerCyclesDeferred_post_iff_committedTailPre bitsOf agrees mirror y d).mp ⟨post, final⟩)
    fun y d => (routerCyclesDeferred_post_iff_committedTailPre bitsOf agrees mirror y d).mpr

/-- **The committed RV64I PIOP is certified at the mirror set Rust tests** (`rustMirrorSet`):
`rv64iCommitted_cert` at that set, so the script of `reduce.cycles` tests exactly the chunks that
Rust's chunk-mirror member tests. -/
theorem rv64iCommitted_cert_rust (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) :
    (rv64iCommittedStage admitted view (rustMirrorSet admitted.widths) bitsOf staticOf traceOracle
      staticOracle).Cert :=
  rv64iCommitted_cert admitted view (rustMirrorSet admitted.widths) bitsOf staticOf traceOracle
    staticOracle agrees encodes

end BinaryJoltQed.Piop.Stages
