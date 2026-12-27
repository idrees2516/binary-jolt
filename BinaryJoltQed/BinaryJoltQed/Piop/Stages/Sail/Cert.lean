import BinaryJoltQed.Piop.Stages.Sail.Admit
import BinaryJoltQed.Piop.Stages.Sail.CoreLift
import BinaryJoltQed.Piop.Stages.Sail.FitsCapacity
import BinaryJoltQed.Piop.Stages.Sail.InstanceLink

/-!
# Soundness of the plain RV64I PIOP for halting Sail runs

This file states what the certificate of the plain RV64I PIOP (`rv64i_cert`) proves about the
public relation. Fix an epoch-1 public instance `i` of configuration `RV64I` and an admitted
context that matches it. If `i` has no halting Sail run (`Spec.Epoch1.HaltingSailRun`), the
stage verifier is round-by-round sound against every committed bit table: each challenge `c`
turns the verifier's state from false to true with probability at most `err c`, and along every
run of the verifier these errors sum to at most `(4a + 2b + (16 + D) t + s + 70) / |F|`
(`rv64iStage_errBound`). Here `a = log K_ram`, `b = log K_bc`, `t = log T`, `s = log P_T` and
`D` is the cycle degree. This file does not derive from this statement a bound on the
probability that the verifier accepts.

A halting Sail run of `i` is at most `2^logT` successful Sail steps of the source program from
the instance's Sail start. Each step fetches a listed, aligned instruction that is neither
`ECALL` nor a halt and whose access stays in the RAM window, and keeps every protected word. The
run fits every record capacity, stops at the declared final PC on the selected halt
instruction, and ends in a state that holds the public outputs.

This file holds the end-to-end theorem of the Sail bridge for the plain RV64I PIOP. It assembles
the files beside it under `Piop/Stages/Sail/` other than `Widths.lean` and `Committed.lean`, which
carries this theorem to the committed PIOP. Their map is in `Piop/Stages/Rv64i/SailCert.lean`.
The instance link (`InstanceLink.lean`) gives the program and start facts, the core lift
(`CoreLift.lean`) gives an admissible Sail run from the input claims, `FitsCapacity.lean` shows
that the run fits every record capacity, and `Admit.lean` shows that the context
`Verifier.admit` builds matches the instance.

The configuration must be `RV64I`. With M or Zicclsm, a valid instance has rows and accesses that
the plain RV64I PIOP does not constrain.

## What the statement leaves out

The certificate models the stage verifier only, so the statement inherits the boundaries that
`Piop/Stages/Rv64i/Cert.lean` records:

* the trace commitment is an ideal oracle of the packed trace rows, so the soundness error of the
  WHIR opening that replaces it is not in the bound;
* grinding and the checks of the wire format are left out; they only reject proofs;
* `memory.bytecode` leaves out Rust's checks `check_aperture` and `check_final_pc`. They read no
  prover message and no challenge, so the bound holds for Rust: `check_final_pc` rejects only runs
  whose final row does not exist, which the input claim `FinalRowHalts` excludes, and
  `check_aperture` tests the geometry of the public program, whose PC range admission checks;
* `rv64iStage_haltingSailRun_sound_of_admit` derives the match of the admitted context from
  `Verifier.admit` accepting a statement and a header. What remains a premise is that this
  statement and header carry the instance's fields (`StatementMatchesInstance`, the shape's trace
  and RAM exponents and the instance's final PC): the theorem does not model how the verifier
  obtains its statement from preprocessing or decodes its header. `Verifier.admit` accepts them
  when the trace exponent is at most 28 (`admit_ofInstance`). The converse is open: the prover
  chooses the header, and `Verifier.admit` checks none of `PublicDomain`, `PlacementAdmitted`
  and `SourceProgram`, so no lemma shows that every statement and header it accepts carry an
  RV64I instance;
* `TableAgrees`, that the trace view and the bit table read the same committed data, is a
  premise about the layout of the commitment and is not proved here. It makes every committed
  bit column the image of a Boolean table, so the theorem covers only such commitments.

The committed data is an input of the stage and not a prover message, so the statement is
soundness for the relation of the instance and not knowledge soundness.

## Main statements

* `rv64iPre_haltingSailRun_of_matches`, `rv64iPre_haltingSailRun`: the input claims of the plain
  RV64I PIOP give a halting Sail run of the instance.
* `rv64iStage_haltingSailRun_sound`: if the fixed instance has no halting Sail run, the plain
  RV64I PIOP is round-by-round sound with the error `rv64iStage_errBound`.
* `rv64iStage_haltingSailRun_sound_of_admit`: the same at the context `Verifier.admit` builds
  from a statement and a header that carry the instance's fields.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Spec.Epoch1 (HaltingSailRun Instance Shape)
open scoped ENNReal

/-- **The input claims give a halting Sail run.** Let an admitted context match an epoch-1
instance of configuration `RV64I`. If a bit table satisfies the input claims of the plain RV64I
PIOP at that context, the instance has a halting Sail run: at most `2^logT` successful Sail steps
from the instance's Sail start, admissible in the RAM window of `RV64I`, that fit every record
capacity, stop at the instance's final PC on the selected halt instruction, and end in a state
that holds the public outputs (`Spec.Epoch1.PublicRun`).

The instance supplies the facts about the source program and the start
(`AdmittedMatchesInstance.sourceFacts`, `AdmittedMatchesInstance.startFacts`), the input claims
give the run (`rv64iPre_admissibleSailRun`), and a plain RV64I run has no record
(`fitsCapacity_of_admissibleRv64i`).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem rv64iPre_haltingSailRun_of_matches {s : Shape} {hcfg : s.configuration = .rv64i}
    {i : Instance s} {adm : Admitted} (m : AdmittedMatchesInstance hcfg i adm)
    {O : OracleBundle} {bitsOf : O.Data → BitTable adm} {d : O.Data}
    (pre : Rv64iPre adm bitsOf d) : ∃ n, HaltingSailRun i n := by
  obtain ⟨aligned, admits, lists⟩ := m.sourceFacts
  obtain ⟨cover, start⟩ := m.startFacts
  obtain ⟨n, hn, st, st0, run, prefixes, pc⟩ :=
    rv64iPre_admissibleSailRun pre aligned admits lists cover start
  have flag : (Spec.ramWindow s.configuration i.base).zicclsm = false := by
    change s.configuration.zicclsm = false
    rw [hcfg]
    rfl
  have run' := m.admissibleSailRun_iff.mp run
  refine ⟨n, m.logT ▸ hn, st, st0, run',
    fitsCapacity_of_admissibleRv64i _ _ admits flag run', prefixes, ?_⟩
  rw [← m.finalPc]
  exact pc

/-- **The input claims give a halting Sail run**, at the admitted context of the instance
(`admittedOfInstance`): `rv64iPre_haltingSailRun_of_matches` with `admittedOfInstance_matches`.
The proof needs the premise `s.configuration = .rv64i`: with M or Zicclsm the input claims do
not constrain the `ADVICE` rows or the accesses that cross a word. -/
theorem rv64iPre_haltingSailRun {s : Shape} (hcfg : s.configuration = .rv64i) (i : Instance s)
    {O : OracleBundle} {bitsOf : O.Data → BitTable (admittedOfInstance hcfg i)} {d : O.Data}
    (pre : Rv64iPre (admittedOfInstance hcfg i) bitsOf d) : ∃ n, HaltingSailRun i n :=
  rv64iPre_haltingSailRun_of_matches (admittedOfInstance_matches hcfg i) pre

/-- **The plain RV64I PIOP is sound for halting Sail runs.** Let an admitted context match an
epoch-1 instance `i` of configuration `RV64I` (for example `admittedOfInstance`, by
`admittedOfInstance_matches`), and let the trace view and the bit table read the same committed
data (`TableAgrees`). The input language holds for every stage input `(x, d)` when `i` has a
halting Sail run and for none otherwise. The output language holds for every output, since the
output claim is `True`. If `i` has no halting Sail run, some state function is false on the
empty transcript, stays false under every prover message, makes the verifier reject from a
false state, and turns from false to true at challenge `c` with probability at most `err c`
over the uniform draw. Along every run of the verifier these errors sum to at most
`(4a + 2b + (16 + D) t + s + 70) / |F|`, with `a = log K_ram`, `b = log K_bc`, `t = log T`,
`s = log P_T` and the cycle degree `D` (`rv64iStage_errBound`).

The bound leaves out the soundness error of the WHIR opening, and the verifier leaves out
grinding, the wire format, `check_aperture` and `check_final_pc` (module docstring).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) -/
theorem rv64iStage_haltingSailRun_sound {s : Shape} {hcfg : s.configuration = .rv64i}
    {i : Instance s} {adm : Admitted} (m : AdmittedMatchesInstance hcfg i adm)
    {O : OracleBundle} (view : TableView adm O) (mirror : MirrorSet adm.widths)
    (bitsOf : O.Data → BitTable adm) (oracle : TraceOracle view)
    (agrees : TableAgrees view bitsOf) :
    (Choreo.oracleVerifier (rv64iStage adm view mirror bitsOf oracle).script).rbrSoundness
        {_z | ∃ n, HaltingSailRun i n} Set.univ (rv64iStage adm view mirror bitsOf oracle).err ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (rv64iStage adm view mirror bitsOf oracle).spec
          path, (rv64iStage adm view mirror bitsOf oracle).err c ≤
        (4 * adm.logKRam + 2 * adm.logKBytecode + (16 + cycleDegree adm) * adm.logT +
          view.logTraceSheets + 70 : ℝ≥0∞) / Fintype.card F128 := by
  have cert := rv64i_cert adm view mirror bitsOf oracle agrees
  refine ⟨SoundAt.sound fun x d => (cert.soundAt x d).weaken
    (fun pre => rv64iPre_haltingSailRun_of_matches m
      ((rv64iStage_pre adm view mirror bitsOf oracle x d).mp pre))
    (fun _ _ _ => trivial), fun path => ?_⟩
  rw [← rv64iStage_errBound]
  exact cert.bound path

/-- **The plain RV64I PIOP is sound for halting Sail runs at the verifier's admission.** Let
`Verifier.admit` accept a statement and a header that carry the fields of an epoch-1 instance
`i` of configuration `RV64I` (`StatementMatchesInstance`, the shape's trace and RAM exponents
and the instance's final PC), and let the trace view and the bit table read the same committed
data (`TableAgrees`). If `i` has no halting Sail run, the stage verifier over the admitted
context is round-by-round sound with the error bound of `rv64iStage_haltingSailRun_sound`:
admission makes the context match the instance (`admit_matchesInstance`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (lines 87-100) -/
theorem rv64iStage_haltingSailRun_sound_of_admit {s : Shape} (hcfg : s.configuration = .rv64i)
    {i : Instance s} {st : Verifier.Statement} {hdr : Verifier.Decode.Header} {adm : Admitted}
    (hs : StatementMatchesInstance i st) (ht : hdr.logT.toNat = s.logT)
    (hr : hdr.logKRam = s.logKRam) (hf : hdr.finalPc = i.finalPc)
    (accepted : Verifier.admit st hdr = .ok adm)
    {O : OracleBundle} (view : TableView adm O) (mirror : MirrorSet adm.widths)
    (bitsOf : O.Data → BitTable adm) (oracle : TraceOracle view)
    (agrees : TableAgrees view bitsOf) :
    (Choreo.oracleVerifier (rv64iStage adm view mirror bitsOf oracle).script).rbrSoundness
        {_z | ∃ n, HaltingSailRun i n} Set.univ (rv64iStage adm view mirror bitsOf oracle).err ∧
      ∀ path, ∑ c ∈ challengeNodesOn oracleRoles (rv64iStage adm view mirror bitsOf oracle).spec
          path, (rv64iStage adm view mirror bitsOf oracle).err c ≤
        (4 * adm.logKRam + 2 * adm.logKBytecode + (16 + cycleDegree adm) * adm.logT +
          view.logTraceSheets + 70 : ℝ≥0∞) / Fintype.card F128 :=
  rv64iStage_haltingSailRun_sound (admit_matchesInstance hcfg hs ht hr hf accepted) view mirror
    bitsOf oracle agrees

end BinaryJoltQed.Piop.Stages
