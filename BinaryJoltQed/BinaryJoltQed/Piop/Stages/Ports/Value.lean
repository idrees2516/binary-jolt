import BinaryJoltQed.Piop.Stages.Memory.Value
import BinaryJoltQed.Piop.Stages.Ports.Memory

/-!
# `memory.value` with port writes

When a port family writes RAM (a straddle store family, for example), `memory.value` proves the
RAM value claims of `memory.read` about the RAM history with the port writes, in which a port write
is visible from the next cycle on (`portRamVal`, `portRamFinal`). The input claims and the
register member do not change. The RAM member of the batch gains one term per writer `P`, the
write table `WA_P(a_ram, p, j)` weighted as the native writes are, by `γ_v lt(j, r₄) + γ_f`. With
`WA = Σ_P WA_P` and `ℓ(j) = lt(j, r₄)`, the RAM identities become (`valuePortsInputLanguageAt`)

* `RamVal + ι = ∑_j (ℓ(j) RamRa(a_ram, j) Store(j) Inc(p, j) + w eq(r₄, j) Store(j) Inc(p, j))
  + ∑_j ℓ(j) WA(a_ram, p, j)`;
* `RamFinal + ι = ∑_j RamRa(a_ram, j) Store(j) Inc(p, j) + ∑_j WA(a_ram, p, j)`.

After the four native values the prover sends `WA_P(a_ram, p, r₅)` for each writer, and the RAM
terminal gains `(γ_v lt(r₅, r₄) + γ_f) Σ_P WA_P(a_ram, p, r₅)`. The rounds keep their number `t`
and their degree four, since the port term has degree two, so the error stays `(4t + 2) / |F|`
(`memoryValuePortsStageAt_errBound`). With no writer the stage has the claims, the terms and the
error of `memoryValueStageAt` (`Ports/ValueCert.lean`).

The stage is parameterized like `memoryValueStageAt`: it reads the claims of `memory.read` and the
initial memory `ι` through `view`, so it supports both conventions for `ι`: the public one
(`ι = M̃₀(a_ram, p)`, `initialView`, as in `memoryValuePortsStage`) and the committed one (`ι`
from the sent image value). No chain in this development composes it. The writers and their
tables come from `PortMemoryHooks`; a straddle configuration has one writer exactly when a
straddle store family is declared.

## Main definitions

* `ReadOutput.valueInput`: the input of `memory.value` from the output of `memory.read`.
* `portWriteTable`, `portWriteOpenings`: the summed port write table at `(a_ram, p)` and each
  writer's opening at `(a_ram, p, r₅)`.
* `RamValuePortsIdentityAt`, `RamFinalPortsIdentityAt`, `valuePortsInputLanguageAt`: the claims
  before the stage.
* `ValuePortsOutput`, `valuePortsOutputLanguage`: the claims after it.
* `portValuePolynomial`, `portValueTerm`: the port part of each member's polynomial and term.
* `valuePortsBatchAt`, `valuePortsDrawAt`, `memoryValuePortsStageAt`: the batch, the draw of
  `(γ_v, γ_f)` and the stage; `memoryValuePortsStage`: the stage of a public program;
  `memoryValuePortsTranscriptAt`: its transcript.

## Main statements

* `memoryValuePortsStageAt_errBound`: the error of the stage is `(4t + 2) / |F|`.
* `eval_memoryValuePortsAt`: the verifier's checks on a full transcript, in transcript order.

## References

* `crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`:
  `with_port_writes` (lines 212-216) and the port term `(γ_V lt + γ_F) Σ_P WA_P` of
  `output_expression` (lines 300-310); `input_expression` (lines 251-284) has no port term.
* `crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationOutputClaims`
  (lines 64-74): `port_wa`, the opening `WA_P(a_ram, r_bit, r₅)` of each writer in plan order.
* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs:176`: the port plan of the RAM
  member (`from_upstream_with_evaluators`), the sent values with `port_wa` last
  (`ValueClaims::cells`, lines 328-338, and `Prepared::claims`, lines 397-403) and the event
  `(Send, writers)` after the skipped RAM `Store` and `Inc` (`Prepared::parts`, lines 426-436).
* `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::fields`
  (lines 204-212): `value_writers` is the number of writing families.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open Verifier.Transcript (F128)
open scoped ENNReal

variable {mem : MemoryView} {O : OracleBundle}

/-- **The input of `memory.value` from the output `y` of `memory.read`** on a memory view: the
value claims `registersVal`, `ramVal`, `ramFinal`, the points `a_ram`, `p`, `r₄` and the draw
`γ_p`, as `valueInputOfRead` on an admitted RV64I proof. Rust takes the points of `memory.value`
from `memory.read`'s output
(`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs:134-148`). -/
def ReadOutput.valueInput (y : ReadOutput mem) : ValueInput mem :=
  ⟨y.values.registersVal, y.values.ramVal, y.values.ramFinal, y.aRam, y.p, y.r₄, y.γp⟩

/-! ## The port tables -/

/-- **The port write table** `WA(a_ram, p, j) = Σ_P WA_P(a_ram, p, j)` at each cycle `j`: the
summed write table of the writers read at the address point `a_ram` and the bit point `p`. -/
def portWriteTable (H : PortMemoryHooks O mem.logKRam mem.logT) (d : O.Data)
    (aRam : Fin mem.logKRam → F128) (p : Fin 6 → F128) (j : Fin (2 ^ mem.logT)) :
    F128 :=
  mleAt aRam fun k => mleAt p fun bit => H.portWrites d k bit j

/-- **The true port write values at `r₅`**: `WA_P(a_ram, p, r₅)` for each writer `P`, in plan
order. These are the honest prover's port messages.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationOutputClaims`
(lines 71-73) -/
def portWriteOpenings {a t : ℕ} (H : PortMemoryHooks O a t) (d : O.Data)
    (aRam : Fin a → F128) (p : Fin 6 → F128) (r₅ : Fin t → F128)
    (w : Fin H.writers) : F128 :=
  mleAt r₅ fun j => mleAt aRam fun k => mleAt p fun bit => H.portWa w d k bit j

/-! ## The claims -/

/-- **The RAM value identity with port writes**: the native RAM value identity
(`RamValueIdentityAt`) with the port writes before `r₄`, `∑_j lt(j, r₄) WA(j)`, added to its sum.
`wa` is the port write table at the input point (`portWriteTable`).
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`output_expression`, lines 290-324) -/
def RamValuePortsIdentityAt (x : ValueInput mem) (ι : F128) (bits : mem.BitTable)
    (wa : Fin (2 ^ mem.logT) → F128) : Prop :=
  x.ramVal + ι =
    (∑ j, (lt (Protocol.bits j) x.r₄ * mem.ramAddressTable bits x.aRam j * mem.storeTable bits j *
        mem.incrementTable bits x.p j +
      mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) * mem.storeTable bits j *
        mem.incrementTable bits x.p j)) +
    ∑ j, lt (Protocol.bits j) x.r₄ * wa j

/-- **The final RAM identity with port writes**: the native final RAM identity
(`RamFinalIdentityAt`) with every port write, `∑_j WA(j)`, added to its sum. -/
def RamFinalPortsIdentityAt (x : ValueInput mem) (ι : F128) (bits : mem.BitTable)
    (wa : Fin (2 ^ mem.logT) → F128) : Prop :=
  x.ramFinal + ι =
    (∑ j, mem.ramAddressTable bits x.aRam j * mem.storeTable bits j *
      mem.incrementTable bits x.p j) +
    ∑ j, wa j

variable (bitsOf : O.Data → mem.BitTable)
  (H : PortMemoryHooks O mem.logKRam mem.logT)

/-- **The claims before `memory.value` with port writes, at an initial memory `ι`**: the register
identity and the two RAM identities with the port write table of the data. -/
def valuePortsInputLanguageAt : Set ((ValueInput mem × F128) × O.Data) :=
  {z | RegisterIdentity z.1.1 (bitsOf z.2) ∧
    RamValuePortsIdentityAt z.1.1 z.1.2 (bitsOf z.2) (portWriteTable H z.2 z.1.1.aRam z.1.1.p) ∧
    RamFinalPortsIdentityAt z.1.1 z.1.2 (bitsOf z.2) (portWriteTable H z.2 z.1.1.aRam z.1.1.p)}

variable (mem) in
/-- **The output claims of `memory.value` with port writes**: the native output claims and the
sent value `WA_P(a_ram, p, r₅)` of each of the `writers` writers.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationOutputClaims`
(lines 64-74) -/
structure ValuePortsOutput (writers : ℕ) where
  /-- The native output claims: the points `a_ram`, `p`, `r₅` and the four native values. -/
  native : ValueOutput mem
  /-- The sent port write values, in plan order. -/
  portWa : Fin writers → F128

/-- **The claims after `memory.value` with port writes**: the native values and the port write
values are the true openings at `(a_ram, p, r₅)`. -/
def valuePortsOutputLanguage : Set (ValuePortsOutput mem H.writers × O.Data) :=
  {z | (z.1.native, bitsOf z.2) ∈ valueOutputLanguage mem ∧
    z.1.portWa = portWriteOpenings H z.2 z.1.native.aRam z.1.native.p z.1.native.r₅}

/-! ## The batch -/

/-- **The port part of each member's polynomial**: none for the registers, and
`(γ_v lt(j, r₄) + γ_f) WA(j)` for the RAM, of degree two in each cycle variable. -/
def portValuePolynomial (x : ValueInput mem) (γ : Fin 2 → F128)
    (wa : Fin (2 ^ mem.logT) → F128) : ValueMember → MvPolynomial (Fin mem.logT) F128
  | .registers => 0
  | .ram => onePartProd [fun j => γ 0 * lt (Protocol.bits j) x.r₄ + γ 1, wa]

/-- **The port part of each member's term** at the sent port values `wa`: none for the registers,
and `(γ_v lt(r₅, r₄) + γ_f) Σ_P wa_P` for the RAM.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`
(`output_expression`, lines 300-310) -/
def portValueTerm {writers : ℕ} (x : ValueInput mem) (γ : Fin 2 → F128)
    (r₅ : Fin mem.logT → F128) (wa : Fin writers → F128) : ValueMember → F128
  | .registers => 0
  | .ram => (γ 0 * lt r₅ x.r₄ + γ 1) * ∑ w, wa w

variable (mem)

/-- **The batch of `memory.value` with port writes**: the batch `valueBatchAt` with the port
writes added to the RAM member. The members, rounds, degrees and input claims are those of
`valueBatchAt`; each member's polynomial and term gain their port part (`portValuePolynomial`,
`portValueTerm`), and the prover sends the port write values after the native ones.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Prepared` and its
`impl Batch for Prepared` (lines 416-581) -/
def valuePortsBatchAt {I : Type} (view : I → ValueInput mem × F128) :
    Batch O (WithValue I (Fin 2 → F128)) (ValuePortsOutput mem H.writers) where
  Member := ValueMember
  rounds := mem.logT
  window _ := MemberWindow.full
  degree _ := 4
  degree_pos _ := by decide
  deferred := none
  Points := Fin mem.logT → F128
  SentOut := ValueValues × (Fin H.writers → F128)
  points _ r₅ := r₅
  claim := valueClaimAt view
  term x r₅ v m := (valueBatchAt mem bitsOf view).term x r₅ v.1 m +
    portValueTerm (view x.claims).1 x.value r₅ v.2 m
  makeOutput x r₅ _ v _ := ⟨⟨(view x.claims).1.aRam, (view x.claims).1.p, r₅, v.1⟩, v.2⟩
  summand x d m := valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d) m +
    portValuePolynomial (view x.claims).1 x.value
      (portWriteTable H d (view x.claims).1.aRam (view x.claims).1.p) m
  honestSent x r₅ d := (mem.valueOpenings (bitsOf d) (view x.claims).1.aRam (view x.claims).1.p r₅,
    portWriteOpenings H d (view x.claims).1.aRam (view x.claims).1.p r₅)
  Pre x d := ∀ m, valueClaimAt view x m =
    Hosted.cubeSum (valuePolynomial ⟨(view x.claims).1, x.value⟩ (bitsOf d) m +
      portValuePolynomial (view x.claims).1 x.value
        (portWriteTable H d (view x.claims).1.aRam (view x.claims).1.p) m)
  Post y d := (y, d) ∈ valuePortsOutputLanguage bitsOf H

/-- **The draw of the RAM coefficients** `(γ_v, γ_f)` with port writes, from the identities
`valuePortsInputLanguageAt` to the member claims of `valuePortsBatchAt`, at `1 / |F|`.
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::draw_ordered_challenges`
(lines 167-177) -/
def valuePortsDrawAt {I : Type} (view : I → ValueInput mem × F128) :
    Stage O I (WithValue I (Fin 2 → F128)) :=
  drawStage (Fin 2 → F128) (fun x d => (view x, d) ∈ valuePortsInputLanguageAt bitsOf H)
    (fun drawn d => (valuePortsBatchAt mem bitsOf H view).Pre drawn d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **`memory.value` with port writes**, from the identities with port writes at an initial
memory `ι` (`valuePortsInputLanguageAt`) to the claims that the native and the port write values
are the openings at `r₅` (`valuePortsOutputLanguage`). The verifier's steps are those of
`memoryValueStageAt`, with two changes: after `rdWa, store, inc, ramRa` the prover sends
`WA_P(a_ram, p, r₅)` for each writer `P`, and the RAM part of the terminal check gains
`(γ_v ℓ + γ_f) Σ_P WA_P(a_ram, p, r₅)`, with `ℓ = lt(r₅, r₄)`. -/
def memoryValuePortsStageAt {I : Type} (view : I → ValueInput mem × F128) :
    Stage O I (ValuePortsOutput mem H.writers) :=
  (valuePortsDrawAt mem bitsOf H view).seq (valuePortsBatchAt mem bitsOf H view).stage id

/-- **`memory.value` of a public program with port writes**, at the initial memory
`ι = M̃₀(a_ram, p)`. -/
def memoryValuePortsStage : Stage O (ValueInput mem) (ValuePortsOutput mem H.writers) :=
  memoryValuePortsStageAt mem bitsOf H initialView

/-- **The error of `memory.value` with port writes** is `(4t + 2) / |F|`, as without them:
`1 / |F|` at `(γ_v, γ_f)`, `1 / |F|` at `β` and `4 / |F|` at each of the `t` rounds of degree
four. -/
theorem memoryValuePortsStageAt_errBound {I : Type} (view : I → ValueInput mem × F128) :
    (memoryValuePortsStageAt mem bitsOf H view).errBound =
      (4 * mem.logT + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (valuePortsBatchAt mem bitsOf H view).degree j = 4 := rfl
  have rounds : (valuePortsBatchAt mem bitsOf H view).rounds = mem.logT := rfl
  simp only [memoryValuePortsStageAt, Stage.seq, valuePortsDrawAt, drawStage, Batch.stage,
    BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **The transcript of `memory.value` with port writes**, in transcript order: the RAM
coefficients `γ`, the batching coefficients `β`, the rounds and the sent values, the native ones
then the port write values. -/
def memoryValuePortsTranscriptAt {I : Type} (view : I → ValueInput mem × F128)
    (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valuePortsBatchAt mem bitsOf H view).roundsSpec)
    (values : ValueValues) (wa : Fin H.writers → F128) :
    OracleTranscript (memoryValuePortsStageAt mem bitsOf H view).spec :=
  (valuePortsDrawAt mem bitsOf H view).seqTranscript
    (valuePortsBatchAt mem bitsOf H view).stage ⟨γ, ⟨⟩⟩
    ((valuePortsBatchAt mem bitsOf H view).transcript β rounds (values, wa))

/-- **The verifier's checks of `memory.value` with port writes**, in transcript order: those of
`eval_memoryValueAt`, with the port term `(γ_v ℓ + γ_f) Σ_P wa_P` added to the RAM part of the
terminal check, and the port write values `wa` in the output claims. The register part carries
its port term, which is zero. -/
theorem eval_memoryValuePortsAt {I : Type} (view : I → ValueInput mem × F128) (z : I)
    (d : O.Data) (γ : Fin 2 → F128) (β : ValueMember → F128)
    (rounds : OracleTranscript (valuePortsBatchAt mem bitsOf H view).roundsSpec)
    (rdWa store inc ramRa : F128) (wa : Fin H.writers → F128) :
    ((memoryValuePortsStageAt mem bitsOf H view).script z).eval d
        (memoryValuePortsTranscriptAt mem bitsOf H view γ β rounds
          ⟨rdWa, store, inc, ramRa⟩ wa) =
      let x := (view z).1
      let ι := (view z).2
      let γ_v := γ 0
      let γ_f := γ 1
      let claim := β .registers * x.registersVal +
        β .ram * (γ_v * (x.ramVal + ι) + γ_f * (x.ramFinal + ι))
      let tr := (valuePortsBatchAt mem bitsOf H view).decode claim rounds
      let r₅ := (valuePortsBatchAt mem bitsOf H view).point tr
      let v' := (valuePortsBatchAt mem bitsOf H view).finalValue claim tr
      let ℓ := lt r₅ x.r₄
      let w := mem.protectionWeightAt x.γp x.aRam
      ((valuePortsBatchAt mem bitsOf H view).roundChecks claim tr ++
          [⟨"terminal", decide (v' =
            β .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc + 0) +
            β .ram * (γ_v * ℓ * ramRa * store * inc + γ_f * ramRa * store * inc +
              γ_v * w * eq x.r₄ r₅ * store * inc + (γ_v * ℓ + γ_f) * ∑ i, wa i))⟩],
        ⟨⟨x.aRam, x.p, r₅, ⟨rdWa, store, inc, ramRa⟩⟩, wa⟩, d) := by
  have split (f : (valuePortsBatchAt mem bitsOf H view).Member → F128) :
      ∑ m, f m = f .registers + f .ram :=
    ValueMember.sum_univ f
  dsimp -zeta only [memoryValuePortsStageAt, valuePortsDrawAt, memoryValuePortsTranscriptAt]
  refine (eval_drawStage_seq (valuePortsBatchAt mem bitsOf H view) _ z d γ β rounds _).trans ?_
  simp only [BatchSpec.Terminal, BatchSpec.residual, BatchSpec.combinedClaim, split,
    (valuePortsBatchAt mem bitsOf H view).expected_of_full (fun _ => rfl) rfl _ _ β
      (⟨rdWa, store, inc, ramRa⟩, wa),
    show (valuePortsBatchAt mem bitsOf H view).deferred = none from rfl, ne_eq,
    not_true_eq_false, false_or, Option.map_none]
  rfl

end BinaryJoltQed.Piop.Stages
