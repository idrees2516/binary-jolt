import BinaryJoltQed.Piop.Stages.Rv64i.CommittedCert
import BinaryJoltQed.Piop.Stages.Sail.Cert

/-!
# Soundness of the committed RV64I PIOP for halting Sail runs

This file carries the Sail bridge of the plain RV64I PIOP (`Piop/Stages/Sail/Cert.lean`) to the
PIOP of a committed program (`rv64iCommittedStage`, `Piop/Stages/Rv64i/CommittedCert.lean`). The
input claims of the committed PIOP are those of the public mode, `Rv64iPre`
(`rv64iCommittedStage_pre`), so every consequence of `Rv64iPre` carries over unchanged: the
ideal trace of the decoding lemma and, at an admitted context that matches an epoch-1 instance
`i` of configuration `RV64I`, a halting Sail run of `i`.

With the certificate of the committed PIOP (`rv64iCommitted_cert`), this gives soundness for the
relation of the instance `i`. If `i` has no halting Sail run, the committed stage verifier is
round-by-round sound: each challenge `c` turns the verifier's state from false to true with
probability at most `err c`, and along every run of the verifier these errors sum to at most
`(4a + 2b + 2m + (16 + D) t + s + 73) / |F|` (`rv64iCommittedStage_errBound`). Here
`a = log K_ram`, `b = log K_bc`, `m` is the log of the number of image words, `t = log T`,
`s = log P_T` and `D` is the cycle degree. The public mode has the bound
`(4a + 2b + (16 + D) t + s + 70) / |F|` (`rv64iStage_errBound`). Against it, `memory.image` adds
`2m + 2`, and committed `memory.bytecode` adds one for the draw of `ρ_col` of the bytecode face.

## What the committed mode adds

The premises are those of `rv64iStage_haltingSailRun_sound` and one more, `StaticEncodes`: the ideal
static table that the static oracle reads is the packed sheet of the admitted rows and holds the
admitted image words. The static commitment of the key stands for that table only through the WHIR
opening of the static faces, which is outside the model. No verifier check gives `StaticEncodes`;
trusted key generation does. Rust derives the key from the program in the trusted preprocessing
(`crates/binary-jolt-prover/src/key.rs:330-341`, `derive_program_key`), and the verifier retains a
key derived locally or supplied by that pipeline
(`crates/binary-jolt-verifier/src/preprocessing.rs:62-69`, `VerifierPreprocessing::committed`).
`TableAgrees` is a premise of both modes.

## What is left out

* **Admission of a committed program.** The model has one admission function, `Verifier.admit`
  (`Verifier/Admit.lean`), which builds the admitted context from a `Verifier.Statement` whose
  `TrustedProgram` holds the program rows and image. In committed mode the Rust verifier holds the
  program key and its metadata, not the rows. The transcript binds the key digest
  (`crates/binary-jolt-verifier/src/transcript.rs:129-130`), which `ProgramKey::new_under` hashes
  over the registration descriptor, the program digest, the metadata and the static key
  (`crates/binary-jolt-verifier/src/key.rs:379-390`, through `write_key`, `key.rs:293-305`). The
  program digest of the key (`ProgramKey::program_digest`,
  `crates/binary-jolt-verifier/src/key.rs:401-403`) is the inner digest of the program text and
  image (`program_digest`, `crates/binary-jolt-verifier/src/program.rs:148-177`), which hashes none
  of the metadata words. The digest of an instance's public program is the outer digest, which
  hashes that inner digest with the eight metadata words and the family entries
  (`PublicProgram::new`, `crates/binary-jolt-verifier/src/program.rs:227-241`). The continuation
  tag and the padding index are conditional metadata: Rust appends them only when the metadata
  has a padding index (`crates/binary-jolt-verifier/src/key.rs:216-221`,
  `crates/binary-jolt-verifier/src/program.rs:237-239`). The Lean digest
  (`ConfiguredProgram.DigestMatches`, `Spec/Defs/Program.lean:135-144`) models the unpadded case,
  which hashes neither. The public analogue
  `rv64iStage_haltingSailRun_sound_of_admit` takes `StatementMatchesInstance`, which equates the
  statement's rows and image with the instance's. For a committed program, that premise is a fact
  about the program that trusted key generation read, and the verifier cannot check it. A committed
  analogue, `rv64iCommittedStage_haltingSailRun_sound_of_admit`, would need three things that the
  model lacks: an admission function for a committed program, from `CommittedMeta` and the key; a
  premise that the key's program digest is the inner digest of the instance's text and image
  (`ConfiguredProgram.programPreimage`, `Spec/Defs/Program.lean:124-126`), not the instance's outer
  digest; and a separate premise that the key's metadata words are the instance's, since the inner
  digest does not bind them. These two premises are about the key bytes that the key digest hashes.
  `StaticEncodes`, which `rv64iCommittedStage_haltingSailRun_sound` already takes, is a different
  obligation: it fixes the ideal table that the static oracle reads. It gives no equality of
  serialized keys, and it does not say that the key's static commitment is the one that trusted
  preprocessing derives from the instance's program. This file therefore states no such theorem.
* **The committed relation of the specification is not derived.** For a committed key, the
  specification's relation (`Spec.Full.Epoch1.ProgramRuns` at `.committed key`,
  `Spec/Full/Epoch1/Relation.lean:102-105`) asks that every program the table encodes (by
  `CommittedOracle.Encodes`) runs to a halt, with no premise of honest key generation. The
  theorem here covers one such program. Deriving that relation would also need
  `StaticEncodes` to instantiate `CommittedOracle.Encodes`, and each encoded `CommittedSource`
  to give a matching `Spec.Epoch1.Instance`. The admitted context that
  `Spec.Full.Epoch1.Instance.committedContext` builds from a committed key's metadata
  (`Piop/Composition/Full/Proofs/Schedule/Span/KeyProgram.lean`) does not serve here: its rows
  are FENCE stand-ins, so `AdmittedMatchesInstance` and `StaticEncodes` fail at it for any other
  program.
* **The caveats of `Piop/Stages/Sail/Cert.lean` and `Piop/Stages/Rv64i/CommittedCert.lean` carry
  over.** These include: the bound leaves out the soundness error of the WHIR opening of the
  trace and the static faces; the stage models one segment with no continuation; grinding and
  the wire format sit below the model; `TableAgrees` is a premise about the layout of the
  commitment and forces every committed bit column to be Boolean; and no committed script models
  `check_aperture` (`check_final_pc` enters through `CommittedMeta.finalChecked`). The committed
  data is an input of the stage, so the theorem is soundness for the relation of the instance
  and not knowledge soundness, and this file derives no bound on the probability that the
  verifier accepts.

## Main statements

Here the committed input claims are `(rv64iCommittedStage …).Pre`, which are equivalent to
`Rv64iPre` (`rv64iCommittedStage_pre`); the theorem names start with `rv64iCommittedStage_pre`.

* `rv64iCommittedStage_pre_idealTrace`: the committed input claims give the ideal trace.
* `rv64iCommittedStage_pre_haltingSailRun_of_matches`: the committed input claims give a halting
  Sail run of an instance that the admitted context matches;
  `rv64iCommittedStage_pre_haltingSailRun`: the same at the context `admittedOfInstance` builds.
* `rv64iCommittedStage_haltingSailRun_sound`: if the instance has no halting Sail run, the
  committed RV64I PIOP is round-by-round sound with the error `rv64iCommittedStage_errBound`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Spec.Epoch1 (HaltingSailRun Instance Shape)
open scoped ENNReal

/-- **The committed input claims give the ideal trace.** If committed data `d` satisfies the
input claims of the committed RV64I PIOP, the field table of its bit table satisfies the ideal
trace of the protocol layer (`IdealTrace`). These are conditions (R), (E) and (O) of the
decoding lemma: every chunk is one-hot, the lane relation holds at every cycle, the final RAM
agrees with the public outputs, and the PC of cycle 0 is the entry PC. The committed input claims
are `Rv64iPre` (`rv64iCommittedStage_pre`), which gives the ideal trace (`rv64iPre_idealTrace`).
`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::output_expression` -/
theorem rv64iCommittedStage_pre_idealTrace {admitted : Admitted} {O : OracleBundle}
    {view : TableView admitted O} {mirror : MirrorSet admitted.widths}
    {bitsOf : O.Data → BitTable admitted}
    {staticOf : O.Data → StaticTable admitted.committedMeta.shape}
    {traceOracle : TraceOracle view} {staticOracle : StaticFaceOracle staticOf}
    {x : SpartanOuterInput} {d : O.Data}
    (pre : (rv64iCommittedStage admitted view mirror bitsOf staticOf traceOracle
      staticOracle).Pre x d) :
    IdealTrace admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.lowestAddress.toBitVec :=
  rv64iPre_idealTrace ((rv64iCommittedStage_pre admitted view mirror bitsOf staticOf traceOracle
    staticOracle x d).mp pre)

/-- **The committed input claims give a halting Sail run.** Let an admitted context match an
epoch-1 instance of configuration `RV64I`. If committed data satisfies the input claims of the
committed RV64I PIOP at that context, the instance has a halting Sail run
(`rv64iPre_haltingSailRun_of_matches`, through `rv64iCommittedStage_pre`). The halt at the final
PC comes from the input claim `FinalRowHalts`. The committed verifier tests that claim through
the membership term `κ` of committed `memory.bytecode`, the halt check of
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:310-316`. -/
theorem rv64iCommittedStage_pre_haltingSailRun_of_matches {s : Shape}
    {hcfg : s.configuration = .rv64i} {i : Instance s} {adm : Admitted}
    (m : AdmittedMatchesInstance hcfg i adm)
    {O : OracleBundle} {view : TableView adm O} {mirror : MirrorSet adm.widths}
    {bitsOf : O.Data → BitTable adm} {staticOf : O.Data → StaticTable adm.committedMeta.shape}
    {traceOracle : TraceOracle view} {staticOracle : StaticFaceOracle staticOf}
    {x : SpartanOuterInput} {d : O.Data}
    (pre : (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).Pre x d) :
    ∃ n, HaltingSailRun i n :=
  rv64iPre_haltingSailRun_of_matches m
    ((rv64iCommittedStage_pre adm view mirror bitsOf staticOf traceOracle staticOracle x d).mp pre)

/-- **The committed input claims give a halting Sail run** at the admitted context of the
instance. Let `i` be an epoch-1 instance of configuration `RV64I`. If committed data satisfies
the input claims of the committed RV64I PIOP at `admittedOfInstance hcfg i`, then `i` has a
halting Sail run. The premise `s.configuration = .rv64i` is needed: with M or Zicclsm the input
claims do not constrain the `ADVICE` rows or the accesses that cross a word. -/
theorem rv64iCommittedStage_pre_haltingSailRun {s : Shape} (hcfg : s.configuration = .rv64i)
    (i : Instance s) {O : OracleBundle} {view : TableView (admittedOfInstance hcfg i) O}
    {mirror : MirrorSet (admittedOfInstance hcfg i).widths}
    {bitsOf : O.Data → BitTable (admittedOfInstance hcfg i)}
    {staticOf : O.Data → StaticTable (admittedOfInstance hcfg i).committedMeta.shape}
    {traceOracle : TraceOracle view} {staticOracle : StaticFaceOracle staticOf}
    {x : SpartanOuterInput} {d : O.Data}
    (pre : (rv64iCommittedStage (admittedOfInstance hcfg i) view mirror bitsOf staticOf
      traceOracle staticOracle).Pre x d) : ∃ n, HaltingSailRun i n :=
  rv64iCommittedStage_pre_haltingSailRun_of_matches (admittedOfInstance_matches hcfg i) pre

/-- **The committed RV64I PIOP is sound for halting Sail runs.** Let an admitted context match an
epoch-1 instance `i` of configuration `RV64I` (for example `admittedOfInstance`, by
`admittedOfInstance_matches`). Let the trace view and the bit table read the same committed data
(`TableAgrees`), and let the static table be the honest key of the admitted program
(`StaticEncodes`, given by trusted key generation). The input language holds for every stage
input `(x, d)` when `i` has a halting Sail run and for none otherwise. The output language holds
for every output, since the output claim is `True`. If `i` has no halting Sail run, some state
function is false on the empty transcript, stays false under every prover message, makes the
verifier reject from a false state, and turns from false to true at challenge `c` with
probability at most `err c` over the uniform draw. Along every run of the verifier these errors
sum to at most `(4a + 2b + 2m + (16 + D) t + s + 73) / |F|`, with `a = log K_ram`,
`b = log K_bc`, `m` the log of the number of image words, `t = log T`, `s = log P_T` and the
cycle degree `D` (`rv64iCommittedStage_errBound`).

The bound leaves out the soundness error of the WHIR opening of the trace and static faces
(module docstring).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) -/
theorem rv64iCommittedStage_haltingSailRun_sound {s : Shape} {hcfg : s.configuration = .rv64i}
    {i : Instance s} {adm : Admitted} (m : AdmittedMatchesInstance hcfg i adm)
    {O : OracleBundle} (view : TableView adm O) (mirror : MirrorSet adm.widths)
    (bitsOf : O.Data → BitTable adm) (staticOf : O.Data → StaticTable adm.committedMeta.shape)
    (traceOracle : TraceOracle view) (staticOracle : StaticFaceOracle staticOf)
    (agrees : TableAgrees view bitsOf) (encodes : StaticEncodes adm staticOf) :
    (Choreo.oracleVerifier (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle
        staticOracle).script).rbrSoundness {_z | ∃ n, HaltingSailRun i n} Set.univ
        (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).err ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (rv64iCommittedStage adm view mirror bitsOf
          staticOf traceOracle staticOracle).spec path,
          (rv64iCommittedStage adm view mirror bitsOf staticOf traceOracle staticOracle).err c ≤
        (4 * adm.logKRam + 2 * adm.logKBytecode + 2 * adm.program.logImageWords +
          (16 + cycleDegree adm) * adm.logT + view.logTraceSheets + 73 : ℝ≥0∞) /
          Fintype.card F128 := by
  have cert := rv64iCommitted_cert adm view mirror bitsOf staticOf traceOracle staticOracle
    agrees encodes
  refine ⟨SoundAt.sound fun x d => (cert.soundAt x d).weaken
    (rv64iCommittedStage_pre_haltingSailRun_of_matches m) (fun _ _ _ => trivial), fun path => ?_⟩
  rw [← rv64iCommittedStage_errBound]
  exact cert.bound path

end BinaryJoltQed.Piop.Stages
