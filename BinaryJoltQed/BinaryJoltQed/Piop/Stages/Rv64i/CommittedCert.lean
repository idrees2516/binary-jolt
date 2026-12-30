import BinaryJoltQed.Piop.Stages.Rv64i.Cert
import BinaryJoltQed.Piop.Stages.Tail.CommittedCert

/-!
# The committed RV64I PIOP as one block

This file writes the RV64I PIOP of a committed program as the block `rv64iCommitted`, one `run`
line per stage in transcript order, from the empty input of `spartan.outer` to nothing pending,
and certifies it as the stage `rv64iCommittedStage` (`rv64iCommitted_cert`). The verifier holds
the committed metadata and the commitment to the static table, not the program rows.

```
protocol
  input x₀
  run y ← fun _ => (spartanOuterStage admitted bitsOf).script x₀
  run s ← fun _ => (routerSlotsDeferredStage admitted bitsOf).script y
  run w ← fun _ => (routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput
  run m ← fun _ => (memoryReadImageValueStage admitted bitsOf staticOf).script
    (readInputOf (tailInputOf (view := view) mirror w))
  run b ← fun _ => (memoryBytecodeCommittedStage admitted bitsOf staticOf).script
    (bytecodeInputOf (tailInputOf (view := view) mirror w) m.read m.value)
  run c ← fun _ => (cycleReductionStage view (plainRv64iShape mirror)).script
    (committedCycleInputOf (tailInputOf mirror w) m.read m.value b)
  run _ ← fun _ => (columnOpeningStage view (plainRv64iShape mirror) traceOracle).script c
  run u, oracles o ← fun _ => (staticOpeningsStage staticOracle).script
    (b.opening, m.image.opening)
  output u, oracles o
```

Here `plainRv64iShape mirror` is the cycle batch shape of plain RV64I (no added column claim, no
family), as in the public block `rv64i` (`Rv64i/Cert.lean`). The line `m` is the memory block
`memory.read`, `memory.image`, `memory.value` (`memoryReadImageValue`): the carried claim of
`memory.image` depends on the output of `memory.read`, and the soundness of the three stages is
proved for them together (`memoryReadImageValue_cert`), so the block keeps them on one line; its
output `m` holds the three outputs `m.read`, `m.image`, `m.value`, and `eval_rv64iCommitted`
states the checks of each of the three. The first three lines are the front chain (`frontChain`),
and the last five are the committed tail `rv64iCommittedTail` at `tailInputOf mirror w` by
definition (`rv64iCommitted_eq_tail`). The block ends with an `output` line for the reason given
in `Rv64i/Cert.lean`.

## The data passed between lines

The notation is that of `Rv64i/Cert.lean`: `x` is the slot point, `p = x_{0:6}` the bit point,
"fetched" the fetched claims of `router.cycles` and "router" the claims of `router.cycles` that
only `reduce.cycles` closes. The table lists, for each stage, the values that its input builder
takes from each earlier output.

| stage                       | reads from earlier outputs                                     |
|-----------------------------|----------------------------------------------------------------|
| `spartan.outer`             | nothing                                                        |
| `router.slots`              | `y`: ρ₁, r₁, az, bz, cz                                        |
| `router.cycles`             | `s`: r₁, x, the five folds f_ρ                                 |
| `memory.read`               | `w`: p, r₃, the read values rs1, rs2, rdPre, ramRead           |
| `memory.image`              | `m.read`: a_ram, p                                             |
| `memory.value`              | `m.read`: registersVal, ramVal, ramFinal, a_ram, p, r₄, γ_p;   |
|                             | `m.image`: the image value v, in `ι = RamInitialInput + v`     |
| `memory.bytecode` committed | `w`: x, r₃, fetched; `m.read`: a_ram, r₄, rs1Ra, rs2Ra, rdWa;  |
|                             | `m.value`: r₅, rdWa, store                                     |
| `reduce.cycles`             | `w`: x, r₃, router; `m.read`: a_ram, r₄, ramRa;                |
|                             | `m.value`: r₅, ramRa, inc; `b`: a_bc, z_bc, the folds h_e      |
| `open.columns`              | `c`: r₆, the column values C, the family endpoint (absent)     |
| static openings             | `b`: the bytecode face claim; `m.image`: the image face claim  |

## The verifier's checks

`spartan.outer`, `router.slots`, `router.cycles`, `memory.read`, `memory.value`, `reduce.cycles`
and `open.columns` make the checks of the public mode (`Rv64i/Cert.lean`), with these
differences:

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

## The input claims

The input claims are those of the public mode, `Rv64iPre` (`rv64iCommittedStage_pre`): the claims
of the front chain and `FinalRowHalts`, the claim that the final row of the admitted program is the
halt that the statement's panic bit claims. In the committed mode the verifier tests that claim
through the membership term `κ` of committed `memory.bytecode`, which reads the halt table of the
static rows at the final row; the verifier adds this halt check to the address batch
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:310-316`). On the honest key
the claim of `κ` is `FinalRowHalts` (`bytecodeCommittedInputHolds_iff`). The seam
`routerCyclesDeferred_post_iff_committedTailPre` shows that the output claims of `router.cycles`
with `FinalRowHalts` are exactly the claims before the committed tail.

## The error

The error is the sum of the stage errors (`rv64iCommittedStage_errBound`),

```
((4t + 25) + 36 + (5t + 1) + (4a + 2m + 7t + 5) + (2b + 3) + (2 + t D) + (s + 1)) / |F|
  = (4a + 2b + 2m + (16 + D) t + s + 73) / |F|
```

for `a = log K_ram`, `b = log K_bc`, `m` the log of the number of image words, `t = log T`,
`s = log P_T` and the cycle degree `D`. Against the public mode, `memory.image` adds `2m + 2`,
committed `memory.bytecode` adds one for the draw of `ρ_col` of the bytecode face, and the static
openings draw nothing.

## Caveats

These caveats bound what the certificate `rv64iCommitted_cert` says.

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

* `rv64iCommitted`, `rv64iCommittedSpec`: the block and its messages and challenges.
* `rv64iCommittedStage`: the block as a stage, with the input claims `Rv64iPre`.
* `rv64iCommittedTranscript`: the transcript of the block, from the transcripts of the stages.

## Main statements

* `routerCyclesDeferred_post_iff_committedTailPre`: the seam between the front chain and the
  committed tail.
* `committedTailInputHolds_iff`: the claims before the committed tail are those before the
  public tail.
* `rv64iCommitted_eq_script`, `rv64iCommitted_eq_bind`, `rv64iCommitted_eq_tail`: the block is the
  script of the stage, eight `run` lines and the output line, and its last five lines are the
  committed tail. The verifier's checks as formulas are `eval_rv64iCommitted`
  (`Rv64i/CommittedChecks.lean`).
* `rv64iCommittedStage_pre`, `rv64iCommittedStage_post`, `rv64iCommittedStage_errBound`: the
  claims and the error.
* `completeAt_rv64iCommitted`, `soundAt_rv64iCommitted`: completeness and soundness, line by line.
* `rv64iCommitted_cert`: the stage is certified under `TableAgrees` and `StaticEncodes`.
* `rv64iCommitted_cert_rust`: `rv64iCommitted_cert` at the mirror set of Rust (`rustMirrorSet`).

## Implementation notes

The seam does not take `StaticEncodes`: the claims before the committed tail contain
`FinalRowHalts` itself (`CommittedTailInputHolds.halts`), and the certificate of the tail uses
`StaticEncodes` to turn the claim of `κ` into it (`rv64iCommittedTail_cert`). The stage is the
block itself, not a `Stage.seq` of the front chain and the committed tail, for the reason given
in `Rv64i/Cert.lean`: the messages and challenges of the sequence associate differently, and the
two scripts would have different types. Soundness and completeness run the first three lines with
the steps of `Scope.lean` and reuse the proofs of the committed tail for the last five.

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

/-- **The messages and challenges of the committed RV64I PIOP**: those of the eight `run` lines,
in transcript order, and the empty output line. -/
abbrev rv64iCommittedSpec : OracleProtocolSpec :=
  (spartanOuterStage admitted bitsOf).spec.append fun _ =>
  (routerSlotsDeferredStage admitted bitsOf).spec.append fun _ =>
  (routerCyclesDeferredStage admitted bitsOf).spec.append fun _ =>
  (memoryReadImageValueStage admitted bitsOf staticOf).spec.append fun _ =>
  (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec.append fun _ =>
  (cycleReductionStage view (plainRv64iShape mirror)).spec.append fun _ =>
  (columnOpeningStage view (plainRv64iShape mirror) traceOracle).spec.append fun _ =>
  (staticOpeningsStage staticOracle).specThenOutput

/-- **The committed RV64I PIOP as a block**: the stages in transcript order, each on the input
built from the earlier outputs (module docstring, "The data passed between lines"). -/
def rv64iCommitted : Choreo.OracleScript SpartanOuterInput O Unit O
    (rv64iCommittedSpec admitted view mirror bitsOf staticOf traceOracle staticOracle) Unit Unit :=
  protocol
    input x₀
    run y ← fun _ => (spartanOuterStage admitted bitsOf).script x₀
    run s ← fun _ => (routerSlotsDeferredStage admitted bitsOf).script y
    run w ← fun _ => (routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput
    run m ← fun _ => (memoryReadImageValueStage admitted bitsOf staticOf).script
      (readInputOf (tailInputOf (view := view) mirror w))
    run b ← fun _ => (memoryBytecodeCommittedStage admitted bitsOf staticOf).script
      (bytecodeInputOf (tailInputOf (view := view) mirror w) m.read m.value)
    run c ← fun _ => (cycleReductionStage view (plainRv64iShape mirror)).script
      (committedCycleInputOf (tailInputOf mirror w) m.read m.value b)
    run _ ← fun _ => (columnOpeningStage view (plainRv64iShape mirror) traceOracle).script c
    run u, oracles o ← fun _ => (staticOpeningsStage staticOracle).script
      (b.opening, m.image.opening)
    output u, oracles o

/-- **The committed RV64I PIOP**, the block `rv64iCommitted` as a stage. Its input claims are
`Rv64iPre`, those of the public mode, and its output claim is `True`: the static openings close
every claim. Each challenge is charged by the stage that draws it, one `errThen` per `run` line,
and the error bound is the sum of the stage bounds (`rv64iCommittedStage_errBound`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 88-102) -/
def rv64iCommittedStage : Stage O SpartanOuterInput Unit where
  spec := rv64iCommittedSpec admitted view mirror bitsOf staticOf traceOracle staticOracle
  script := rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle
  Pre _ d := Rv64iPre admitted bitsOf d
  Post _ _ := True
  err := (spartanOuterStage admitted bitsOf).errThen <|
    (routerSlotsDeferredStage admitted bitsOf).errThen <|
    (routerCyclesDeferredStage admitted bitsOf).errThen <|
    (memoryReadImageValueStage admitted bitsOf staticOf).errThen <|
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).errThen <|
    (cycleReductionStage view (plainRv64iShape mirror)).errThen <|
    (columnOpeningStage view (plainRv64iShape mirror) traceOracle).errThen
    (staticOpeningsStage staticOracle).errThenOutput
  errBound := (spartanOuterStage admitted bitsOf).errBound +
    (routerSlotsDeferredStage admitted bitsOf).errBound +
    (routerCyclesDeferredStage admitted bitsOf).errBound +
    (memoryReadImageValueStage admitted bitsOf staticOf).errBound +
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).errBound +
    (cycleReductionStage view (plainRv64iShape mirror)).errBound +
    (columnOpeningStage view (plainRv64iShape mirror) traceOracle).errBound +
    (staticOpeningsStage staticOracle).errBound

/-- **The block is the script of `rv64iCommittedStage`**, by definition. -/
theorem rv64iCommitted_eq_script :
    rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle =
      (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).script :=
  rfl

/-- **The block is eight `run` lines and the output line**, by definition: each stage's script
followed by the rest of the block at its output. -/
theorem rv64iCommitted_eq_bind (x₀ : SpartanOuterInput) :
    rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x₀ =
      ((spartanOuterStage admitted bitsOf).script x₀).bind fun y =>
      ((routerSlotsDeferredStage admitted bitsOf).script y).bind fun s =>
      ((routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput).bind fun w =>
      ((memoryReadImageValueStage admitted bitsOf staticOf).script
        (readInputOf (tailInputOf (view := view) mirror w))).bind fun m =>
      ((memoryBytecodeCommittedStage admitted bitsOf staticOf).script
        (bytecodeInputOf (tailInputOf (view := view) mirror w) m.read m.value)).bind fun b =>
      ((cycleReductionStage view (plainRv64iShape mirror)).script
        (committedCycleInputOf (tailInputOf mirror w) m.read m.value b)).bind fun c =>
      ((columnOpeningStage view (plainRv64iShape mirror) traceOracle).script c).bind fun _ =>
      ((staticOpeningsStage staticOracle).script (b.opening, m.image.opening)).bind fun u =>
      outputLine u :=
  rfl

/-- **The last five lines are the committed tail** at the input `tailInputOf mirror w` built
from the output `w` of `router.cycles`, by definition. The soundness and completeness proofs
reuse those of the tail for these lines. -/
theorem rv64iCommitted_eq_tail (x₀ : SpartanOuterInput) :
    rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x₀ =
      ((spartanOuterStage admitted bitsOf).script x₀).bind fun y =>
      ((routerSlotsDeferredStage admitted bitsOf).script y).bind fun s =>
      ((routerCyclesDeferredStage admitted bitsOf).script s.cyclesInput).bind fun w =>
      rv64iCommittedTail admitted view (plainRv64iShape mirror) bitsOf staticOf traceOracle
        staticOracle (tailInputOf mirror w) :=
  rfl

/-- **The transcript of the committed RV64I PIOP**: the transcripts of `spartan.outer`,
`router.slots`, `router.cycles`, of `memory.read`, `memory.image` and `memory.value` (the memory
block), of committed `memory.bytecode`, `reduce.cycles`, `open.columns` and the static
openings, in order, and the empty transcript of the output line. -/
def rv64iCommittedTranscript
    (trOuter : OracleTranscript (spartanOuterStage admitted bitsOf).spec)
    (trSlots : OracleTranscript (routerSlotsDeferredStage admitted bitsOf).spec)
    (trCycles : OracleTranscript (routerCyclesDeferredStage admitted bitsOf).spec)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trImage : OracleTranscript (memoryImageBase admitted.committedMeta staticOf).spec)
    (trValue : OracleTranscript (memoryValueStageAt admitted bitsOf id).spec)
    (trBytecode : OracleTranscript (memoryBytecodeCommittedStage admitted bitsOf staticOf).spec)
    (trReduce : OracleTranscript (cycleReductionStage view (plainRv64iShape mirror)).spec)
    (trOpen : OracleTranscript
      (columnOpeningStage view (plainRv64iShape mirror) traceOracle).spec)
    (trStatic : OracleTranscript (staticOpeningsStage staticOracle).spec) :
    OracleTranscript (rv64iCommittedSpec admitted view mirror bitsOf staticOf traceOracle
      staticOracle) :=
  Generic.Transcript.append _ (fun _ => _) trOuter <|
  Generic.Transcript.append _ (fun _ => _) trSlots <|
  Generic.Transcript.append _ (fun _ => _) trCycles <|
  Generic.Transcript.append _ (fun _ => _)
    (memoryReadImageValueTranscript admitted bitsOf staticOf trRead trImage trValue) <|
  Generic.Transcript.append _ (fun _ => _) trBytecode <|
  Generic.Transcript.append _ (fun _ => _) trReduce <|
  Generic.Transcript.append _ (fun _ => _) trOpen <|
  Generic.Transcript.append _ (fun _ => _) trStatic ⟨⟩

/-! ## The claims, the error and the certificate -/

/-- **The input claims of `rv64iCommittedStage` are `Rv64iPre`**, those of the public mode, by
definition. -/
theorem rv64iCommittedStage_pre (x₀ : SpartanOuterInput) (d : O.Data) :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Pre x₀ d ↔
      Rv64iPre admitted bitsOf d :=
  Iff.rfl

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
          traceOracle staticOracle).errBound by
      simp only [rv64iCommittedStage, rv64iCommittedTailStage, add_assoc],
    spartanOuterStage_errBound, routerSlotsDeferredStage_errBound,
    routerCyclesDeferredStage_errBound, rv64iCommittedTailStage_errBound,
    show familyDeferred view (plainRv64iShape mirror) = false from rfl]
  simp only [Bool.false_eq_true, ite_false, ENNReal.div_add_div_same]
  congr 1
  ring

/-- **The committed RV64I PIOP is complete**: from its input claims, every honest run accepts and
keeps the committed data. The first three lines run as in the public mode (`completeAt_rv64i`).
The output claims of `router.cycles` with `FinalRowHalts` are the claims before the committed
tail (`routerCyclesDeferred_post_iff_committedTailPre`), and the last five lines are the
committed tail at `tailInputOf mirror w` (`rv64iCommitted_eq_tail`,
`completeAt_rv64iCommittedTail`). -/
theorem completeAt_rv64iCommitted (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) {x₀ : SpartanOuterInput} {d : O.Data}
    (pre : (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle
      staticOracle).Pre x₀ d) :
    CompleteAt (rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x₀) d
      fun u e => e = d ∧
        (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Post
          u d := by
  obtain ⟨⟨⟨outer, slots⟩, address⟩, halts⟩ :=
    (rv64iPre_iff_frontChain_pre admitted bitsOf x₀ d).mp pre
  rw [rv64iCommitted_eq_tail]
  refine (spartanOuterStage_cert admitted bitsOf).bindComplete outer fun y post₁ => ?_
  refine (routerSlotsDeferredStage_cert admitted bitsOf).bindComplete ⟨post₁, slots⟩
    fun s post₂ => ?_
  refine (routerCyclesDeferredStage_cert admitted bitsOf).bindComplete
    ((routerCyclesDeferredStage_pre_iff_slots_post s d).mpr ⟨post₂, address⟩) fun w post₃ => ?_
  exact completeAt_rv64iCommittedTail view (plainRv64iShape mirror) traceOracle staticOracle
    agrees encodes
    ((routerCyclesDeferred_post_iff_committedTailPre bitsOf agrees mirror w d).mp ⟨post₃, halts⟩)

/-- **The committed RV64I PIOP is sound**: from false input claims, a run accepts only through a
bad challenge of one of its stages. The first three lines carry the same frames as in the public
mode (`soundAt_rv64i`): the four claims of `router.slots` at `x`, the one-hot claim of the tested
address chunks and `FinalRowHalts`. After `router.cycles`, its output claims with
`FinalRowHalts` are the claims before the committed tail
(`routerCyclesDeferred_post_iff_committedTailPre`), and the last five lines are the committed
tail (`soundAt_rv64iCommittedTail`). -/
theorem soundAt_rv64iCommitted (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) (x₀ : SpartanOuterInput) (d : O.Data) :
    SoundAt (rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x₀) d
      ((rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Pre
        x₀ d) (fun _ _ => True)
      (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).err := by
  rw [rv64iCommitted_eq_tail]
  refine (spartanOuterStage_cert admitted bitsOf).bindScope
    (frame := DeferredSlotInvariants admitted (bitsOf d) ∧ AddressChunksOneHot admitted (bitsOf d) ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨outer, slots, address, halts⟩ =>
      (rv64iPre_iff_frontChain_pre admitted bitsOf x₀ d).mpr ⟨⟨⟨outer, slots⟩, address⟩, halts⟩)
    fun y => ?_
  refine (routerSlotsDeferredStage_cert admitted bitsOf).bindScope
    (frame := AddressChunksOneHot admitted (bitsOf d) ∧
      FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨⟨post, slots⟩, rest⟩ => ⟨post, slots, rest⟩) fun s => ?_
  refine (routerCyclesDeferredStage_cert admitted bitsOf).bindScope
    (frame := FinalRowHalts admitted.widths admitted.pub admitted.statement.panic)
    (fun ⟨pre, halts⟩ => ⟨(routerCyclesDeferredStage_pre_iff_slots_post s d).mp pre |>.1,
      (routerCyclesDeferredStage_pre_iff_slots_post s d).mp pre |>.2, halts⟩) fun w => ?_
  exact (soundAt_rv64iCommittedTail view (plainRv64iShape mirror) traceOracle staticOracle agrees
    encodes (tailInputOf mirror w) d).weaken
    (routerCyclesDeferred_post_iff_committedTailPre bitsOf agrees mirror w d).mpr fun _ _ h => h

/-- **The committed RV64I PIOP is certified**, with the error `rv64iCommittedStage_errBound`,
when the trace view and the bit table read the same committed data (`TableAgrees`) and the static
table is the honest key of the admitted program (`StaticEncodes`). Trusted key generation gives
`StaticEncodes`, not a check of the verifier (module docstring, "Caveats"). The proof runs the
block one line at a time: soundness by `soundAt_rv64iCommitted`, completeness by
`completeAt_rv64iCommitted`, and the last five lines by the certificate of the committed tail
(`rv64iCommittedTail_cert`). -/
theorem rv64iCommitted_cert (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) :
    (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle staticOracle).Cert := by
  have tail := rv64iCommittedTail_cert view (plainRv64iShape mirror) traceOracle staticOracle
    agrees encodes
  refine Stage.Cert.of_inputs (fun x d tr => ?_)
    (fun _ _ pre => completeAt_rv64iCommitted admitted view mirror bitsOf staticOf traceOracle
      staticOracle agrees encodes pre)
    (soundAt_rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle agrees
      encodes) fun path => ?_
  · exact (spartanOuterStage_cert admitted bitsOf).keeps_bind
      (fun _ => (routerSlotsDeferredStage_cert admitted bitsOf).keeps_bind
        fun _ => (routerCyclesDeferredStage_cert admitted bitsOf).keeps_bind
          fun w => tail.keeps (tailInputOf mirror w) d) tr
  · exact ((spartanOuterStage_cert admitted bitsOf).sum_errThen_le
      ((routerSlotsDeferredStage_cert admitted bitsOf).sum_errThen_le
        ((routerCyclesDeferredStage_cert admitted bitsOf).sum_errThen_le tail.bound)) path).trans_eq
      (by simp only [rv64iCommittedStage, rv64iCommittedTailStage, add_assoc])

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
