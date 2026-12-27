import BinaryJoltQed.Piop.Stages.Memory.ReadCert
import BinaryJoltQed.Piop.Stages.Memory.ValueCert
import BinaryJoltQed.Piop.Stages.Scope

/-!
# The block `memory.read` then `memory.value`

The block runs `memory.read` and then `memory.value` on its value claims, for RV64I with a
public program and no continuation. Its input claims are those of `memory.read`
(`ReadValueInputHolds`): the read claims and the protected-write residual at the bit point
`p` and the cycle point `r₃`, the output residual at `p`, and the mirror claim at `r₃`. Its output
claims (`MemoryReadValueOutput.Holds`) are the openings of `memory.value` at `(a_ram, p, r₅)` and
the claims of `memory.read` that pass through `memory.value` untouched (`UntouchedReadClaims`):
the access claims `rs1Ra`, `rs2Ra`, `rdWa` at `(a_reg, r₄)` and `ramRa` at `(a_ram, r₄)`, and
the pending mirror claim at `r₃` and `a_ram`. `memory.value` consumes the value claims
`registersVal`, `ramVal`, `ramFinal`, the points `a_ram`, `p`, `r₄` and the draw `γ_p`
(`valueInputOfRead`). In transcript order, with the formulas in the docstrings of
`memoryReadStage` and `memoryValueStage`:

```
memory.read
  The verifier draws τ ∈ Fᵃ, γ = (γ₀, γ₁, γ₂) and γ_p.
  The verifier draws the batching coefficients (β_R, β_M, β_O).
  The prover and the verifier run a + t rounds of degree three; the challenges are (a_ram, r₄).
  The prover sends rs1Ra, rs2Ra, rdWa, registersVal, ramRa, ramVal and ramFinal.
  The verifier checks the terminal equation of step 5 of memoryReadStage.
memory.value, on registersVal, ramVal, ramFinal, a_ram, p, r₄ and γ_p
  The verifier draws the RAM coefficients (γ_v, γ_f).
  The verifier draws the batching coefficients (β_reg, β_ram).
  The prover and the verifier run t rounds of degree four; the challenges are r₅.
  The prover sends rdWa, store, inc and ramRa at r₅ (RV64I has no port write values).
  The verifier checks the terminal equation of step 5 of memoryValueStage.
```

The block `memoryReadValue` is this script:

```
protocol
  input x
  run y ← fun _ => (memoryReadStage admitted bitsOf).script x
  run z, oracles o ← fun _ =>
    (memoryValueStage admitted bitsOf).script (valueInputOfRead y.openings)
  output ⟨y, z⟩, oracles o
```

* The first `run` is `memory.read` on the input claims `x`; `y` is its output.
* The second `run` is `memory.value` on the value claims, the points and `γ_p` of `y`
  (`valueInputOfRead y.openings`); `z` is its output, and `oracles o` is the committed data,
  which the block passes on unchanged.
* The output line keeps both outputs (`MemoryReadValueOutput`), so that the claims of
  `memory.read` that `memory.value` does not read stay available to later stages.

Its error is the sum `(4a + 3t + 1) / |F| + (4t + 2) / |F| = (4a + 7t + 3) / |F|` of the errors
of the two stages. On the wire other stages can sit between the two: `memory.image` for a
committed program, the advice reduction with a genesis and the continuation snapshots. This block
covers the configuration without them.

## Main definitions

* `valueInputOfRead`: the input of `memory.value` from the output of `memory.read`.
* `ReadValueInputHolds`, `UntouchedReadClaims`, `MemoryReadValueOutput`: the claims before the
  block, the claims that pass `memory.value`, and the output with its claims.
* `memoryReadValue`, `memoryReadValueTranscript`, `memoryReadValueStage`: the block, its
  transcript and the block as a stage.

## Main statements

* `memoryReadValue_eq_bind`: the block is the two `run` lines and the output line, by `rfl`.
* `memoryReadStage_post_iff`: the output claims of `memory.read` are the input claims of
  `memory.value` at `valueInputOfRead` and the untouched claims.
* `eval_memoryReadValue`, `soundAt_memoryReadValue`, `completeAt_memoryReadValue`,
  `memoryReadValue_cert`, `memoryReadValueStage_errBound`: the checks, soundness, completeness,
  certificate and error of the block.

## Implementation notes

The block is its own `Stage` and not `Stage.seq`, because `Stage.seq` outputs only the second
stage's output, while this block must keep the claims of `memory.read` that `memory.value` does
not read. Both stages read the committed data `d` through one map `bitsOf` to the bit table, and
the claims before and after the block are about `bitsOf d`.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-268) runs
  `memory.read` (lines 42-54), then `memory.image` (55-60), the advice reduction (63-69) and the
  continuation requests (70-80) when they apply, then `memory.value` (81-104).
* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`
  (lines 119-237) builds the input of `memory.value` from the output of `memory.read`. It rejects
  a bit point other than that of `router.slots` (lines 141-148), which holds by construction:
  `memory.value` uses the `p` of `memory.read`, which the composition takes from `router.slots`
  (see `Memory/Read.lean`). It reads the points and `registers_val`, `ram_val` (lines 149-158,
  222-236), `ram_final` (212-221) and the weight `γ_p C̃(a_ram)` (174), which `memory.value`
  computes from `γ_p`.
* `stream.rs::verify` (lines 97-101) also passes `memory.value` the cached evaluation of the input
  words, and `value/verify.rs::from_upstream_with_evaluators` (lines 178-211) computes
  `ram_initial_image` from the public program. Both are public functions of the program, which
  `memory.value` computes as `ι = M̃₀(a_ram, p)`, so they are not in the input record
  `valueInputOfRead`.
-/
noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable {admitted : Admitted}

/-! ## The records and the claims -/

/-- **The input of `memory.value`** from the output `y` of `memory.read`: the value claims
`registersVal`, `ramVal`, `ramFinal`, the points `a_ram`, `p`, `r₄` and the draw `γ_p`.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators` -/
def valueInputOfRead (y : ReadOutput admitted) : ValueInput admitted :=
  ⟨y.values.registersVal, y.values.ramVal, y.values.ramFinal, y.aRam, y.p, y.r₄, y.γp⟩

/-- **The claims before the block**, those of `memory.read`: the input claims `InputHolds` (the
read claims and the protected-write residual at `(p, r₃)`, the output residual at `p`) and
the mirror claim at `r₃` for the RAM chunks that Rust tests. -/
def ReadValueInputHolds (x : ReadInput admitted) (bits : BitTable admitted) : Prop :=
  InputHolds x bits ∧ RamMirrorRestricted admitted x.r₃ bits

/-- **The claims of `memory.read` that `memory.value` does not read**: `rs1Ra`, `rs2Ra`, `rdWa`
are the openings at `(a_reg, r₄)` and `ramRa` at `(a_ram, r₄)` (`trueValues`), and the mirror
residuals vanish at `r₃` and the slices of `a_ram` (`RamMirrorPending`). -/
def UntouchedReadClaims (y : ReadStageOutput admitted)
    (bits : BitTable admitted) : Prop :=
  let v := trueValues bits y.openings.p y.openings.γp y.openings.aRam y.openings.r₄
  (y.openings.values.rs1Ra = v.rs1Ra ∧ y.openings.values.rs2Ra = v.rs2Ra ∧
    y.openings.values.rdWa = v.rdWa ∧ y.openings.values.ramRa = v.ramRa) ∧
    RamMirrorPending admitted y.r₃ y.openings.aRam bits

variable (admitted) in
/-- **The output of the block**: the output of `memory.read`, whose value claims
`memory.value` has reduced, and the output of `memory.value`. -/
structure MemoryReadValueOutput where
  /-- The point `(a_ram, r₄)`, `p`, `γ_p`, the sent values and `r₃` of `memory.read`. -/
  read : ReadStageOutput admitted
  /-- The points `(a_ram, p, r₅)` and the openings of `memory.value`. -/
  value : ValueOutput admitted

/-- **The claims after the block**: the openings of `memory.value` at `(a_ram, p, r₅)`, and the
claims of `memory.read` that `memory.value` does not read. -/
def MemoryReadValueOutput.Holds (z : MemoryReadValueOutput admitted)
    (bits : BitTable admitted) : Prop :=
  (z.value, bits) ∈ valueOutputLanguage admitted ∧ UntouchedReadClaims z.read bits

/-! ## The bridge between the two stages -/

/-- **The input claims of `memory.value` are the value claims of `memory.read`**: at the
input built from `y`, the identities of `valueInputLanguage` hold exactly when
`registersVal`, `ramVal` and `ramFinal` are the openings at their points
(`valueInputLanguage_iff`). -/
theorem mem_inputLanguage_valueInputOfRead (y : ReadOutput admitted)
    (bits : BitTable admitted) :
    (valueInputOfRead y, bits) ∈ valueInputLanguage admitted ↔
      let v := trueValues bits y.p y.γp y.aRam y.r₄
      y.values.registersVal = v.registersVal ∧ y.values.ramVal = v.ramVal ∧
        y.values.ramFinal = v.ramFinal := by
  refine (valueInputLanguage_iff _ bits).trans ?_
  simp only [valueInputOfRead, trueValues, threePartValue, twoPartValue, mleAt, Finset.mul_sum,
    mul_assoc]

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The output claims of `memory.read` are the input claims of `memory.value` and the claims
it does not read.** Forward, for completeness: true openings give the identities at
`valueInputOfRead`. Backward, for soundness: the identities and the untouched claims give
all the openings and the mirror claim. -/
theorem memoryReadStage_post_iff (y : ReadStageOutput admitted) (d : O.Data) :
    (memoryReadStage admitted bitsOf).Post y d ↔
      (memoryValueStage admitted bitsOf).Pre (valueInputOfRead y.openings) d ∧
        UntouchedReadClaims y (bitsOf d) := by
  change (_ = _ ∧ _) ↔ (valueInputOfRead y.openings, bitsOf d) ∈ valueInputLanguage admitted ∧ _
  rw [ReadValues.ext_iff, mem_inputLanguage_valueInputOfRead]
  exact ⟨fun ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, m⟩ => ⟨⟨h₄, h₆, h₇⟩, ⟨h₁, h₂, h₃, h₅⟩, m⟩,
    fun ⟨⟨h₄, h₆, h₇⟩, ⟨h₁, h₂, h₃, h₅⟩, m⟩ => ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, m⟩⟩

/-! ## The block -/

variable (admitted)

/-- **The messages and challenges of the block**: those of `memory.read`, then those of
`memory.value`. -/
abbrev memoryReadValueSpec : OracleProtocolSpec :=
  (memoryReadStage admitted bitsOf).spec.append fun _ =>
    (memoryValueStage admitted bitsOf).specThenOutput

/-- **The block**: `memory.read`, then `memory.value` on the input built from its output; the
output is both outputs. -/
def memoryReadValue : Choreo.OracleScript (ReadInput admitted) O (MemoryReadValueOutput admitted)
    O (memoryReadValueSpec admitted bitsOf) Unit Unit :=
  protocol
    input x
    run y ← fun _ => (memoryReadStage admitted bitsOf).script x
    run z, oracles o ← fun _ =>
      (memoryValueStage admitted bitsOf).script (valueInputOfRead y.openings)
    output ⟨y, z⟩, oracles o

/-- **The block is `memory.read`, then `memory.value`, then the output line**, by definition:
`memory.value` runs on the input built from the output `y` of `memory.read`, and the output keeps
both outputs. -/
theorem memoryReadValue_eq_bind (x : ReadInput admitted) :
    memoryReadValue admitted bitsOf x =
      ((memoryReadStage admitted bitsOf).script x).bind fun y =>
        ((memoryValueStage admitted bitsOf).script
          (valueInputOfRead y.openings)).bind fun z => outputLine ⟨y, z⟩ :=
  rfl

/-- **The transcript of the block**: the transcript `trRead` of `memory.read` (`readTranscript`),
then the transcript `trValue` of `memory.value` (`memoryValueTranscript`). -/
def memoryReadValueTranscript
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec) :
    OracleTranscript (memoryReadValueSpec admitted bitsOf) :=
  Generic.Transcript.append _ (fun _ => _) trRead
    (Generic.Transcript.append _ (fun _ => _) trValue ⟨⟩)

/-- **The verifier's checks**, in transcript order: those of `memory.read` on `trRead`
(`eval_memoryRead`), then those of `memory.value` on `trValue` (`eval_memoryValue`), at the input
built from the output of `memory.read`. The output is the two outputs, and the data is kept. -/
theorem eval_memoryReadValue (x : ReadInput admitted) (d : O.Data)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trValue : OracleTranscript (memoryValueStage admitted bitsOf).spec) :
    (memoryReadValue admitted bitsOf x).eval d
        (memoryReadValueTranscript admitted bitsOf trRead trValue) =
      let read := (memoryRead admitted bitsOf x).eval d trRead
      let value := (memoryValue admitted bitsOf (valueInputOfRead read.2.1.openings)).eval d trValue
      (read.1 ++ value.1, ⟨read.2.1, value.2.1⟩, d) := by
  rw [memoryReadValue_eq_bind, memoryRead_eq_script, memoryValue_eq_script]
  exact eval_runThenRun (memoryReadStage_cert admitted bitsOf)
    (memoryValueStage_cert admitted bitsOf) (fun y => valueInputOfRead y.openings)
    MemoryReadValueOutput.mk x d trRead trValue

/-- **The block as a stage**, from the claims before the block to the claims after it, both
about the bit table `bitsOf d` of the committed data `d`. Each challenge is charged by the stage
that draws it. -/
def memoryReadValueStage : Stage O (ReadInput admitted) (MemoryReadValueOutput admitted) where
  spec := memoryReadValueSpec admitted bitsOf
  script := memoryReadValue admitted bitsOf
  Pre x d := ReadValueInputHolds x (bitsOf d)
  Post z d := z.Holds (bitsOf d)
  err := (memoryReadStage admitted bitsOf).errThen (memoryValueStage admitted bitsOf).errThenOutput
  errBound := (memoryReadStage admitted bitsOf).errBound +
    (memoryValueStage admitted bitsOf).errBound

/-! ## Soundness and completeness -/

/-- **The block is sound**: from false claims before the block, an accepting run ends with true
claims after it only through a bad challenge of `memory.read` or of `memory.value`. If a value claim
of `memory.read` is false, the input claims of `memory.value` are false and `memory.value` catches
it; the untouched claims ride past `memory.value`, which keeps the data. -/
theorem soundAt_memoryReadValue (x : ReadInput admitted) (d : O.Data) :
    SoundAt (memoryReadValue admitted bitsOf x) d (ReadValueInputHolds x (bitsOf d))
      (fun z d => z.Holds (bitsOf d)) (memoryReadValueStage admitted bitsOf).err := by
  refine (memoryReadStage_cert admitted bitsOf).bindScope (frame := True) (fun h => h.1)
    fun y => ?_
  refine (memoryValueStage_cert admitted bitsOf).bindScope
    (fun h => ⟨(memoryReadStage_post_iff bitsOf y d).mpr h, trivial⟩) fun z => ?_
  exact soundAt_output id

/-- **The block is complete**: from true claims before the block, every honest run accepts, keeps
the data and ends with true claims after it. -/
theorem completeAt_memoryReadValue {x : ReadInput admitted} {d : O.Data}
    (pre : ReadValueInputHolds x (bitsOf d)) :
    CompleteAt (memoryReadValue admitted bitsOf x) d fun z e => e = d ∧ z.Holds (bitsOf d) := by
  refine (memoryReadStage_cert admitted bitsOf).bindComplete pre fun y post => ?_
  have bridge := (memoryReadStage_post_iff bitsOf y d).mp post
  refine (memoryValueStage_cert admitted bitsOf).bindComplete bridge.1 fun z post => ?_
  exact completeAt_output ⟨rfl, post, bridge.2⟩

/-- **The block keeps the committed data**: each stage keeps it, and so does the output line. -/
private theorem memoryReadValue_keeps (x : ReadInput admitted) (d : O.Data)
    (tr : OracleTranscript (memoryReadValueSpec admitted bitsOf)) :
    ((memoryReadValue admitted bitsOf x).eval d tr).2.2 = d := by
  rw [memoryReadValue_eq_bind]
  exact eval_bind_keeps ((memoryReadStage_cert admitted bitsOf).keeps x d)
    (fun _ => eval_bind_keeps ((memoryValueStage_cert admitted bitsOf).keeps _ d) fun _ _ => rfl) tr

/-- **The block is certified**, with the sum of the errors of the two stages. -/
theorem memoryReadValue_cert : (memoryReadValueStage admitted bitsOf).Cert :=
  Stage.Cert.of_inputs (memoryReadValue_keeps admitted bitsOf)
    (fun _ _ pre => completeAt_memoryReadValue admitted bitsOf pre)
    (soundAt_memoryReadValue admitted bitsOf)
    ((memoryReadStage_cert admitted bitsOf).sum_errThen_le
      (memoryValueStage_cert admitted bitsOf).sum_errThenOutput_le)

/-- **The error of the block** is `(4a + 7t + 3) / |F|`: `(4a + 3t + 1) / |F|` for `memory.read`
(`memoryReadStage_errBound`) and `(4t + 2) / |F|` for `memory.value`
(`memoryValueStage_errBound`). -/
theorem memoryReadValueStage_errBound : (memoryReadValueStage admitted bitsOf).errBound =
    (4 * admitted.logKRam + 7 * admitted.logT + 3 : ℝ≥0∞) /
      Fintype.card F128 := by
  rw [show (memoryReadValueStage admitted bitsOf).errBound = _ + _ from rfl,
    memoryReadStage_errBound, memoryValueStage_errBound, ENNReal.div_add_div_same]
  congr 1
  ring

end BinaryJoltQed.Piop.Stages
