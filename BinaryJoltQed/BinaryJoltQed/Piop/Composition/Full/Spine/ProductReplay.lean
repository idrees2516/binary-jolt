import BinaryJoltQed.Constraints.Run.Proofs.Records.Carryless
import BinaryJoltQed.Piop.Binary.Proofs.Typed
import BinaryJoltQed.Piop.Composition.Full.Spine.ZbcSound

/-!
# The carry-less product reads the decoded run

The carry-less slots take `replay` as a premise: where Zbc is on, the core identities and the
binary component's relation make the Zbc steps valid on the run that the host decodes. The parts
`CarrylessParts` alone cannot prove it. Their view reads trace columns that no field ties to that
run, and their kind is not fixed to the carry-less roles.

This file splits `replay` at the carry-less output word.

* The product's half is proved. If every Zbc step that writes a register is covered by a live
  record whose columns are the step's words in the decoded run (`CarrylessParts.DecodesRun`),
  the relation fixes each output to the carry-less result (`ZbcOutputsHold`).
* The core's half is the named premise `CoreRetiresZbc`. Given those outputs, the core makes the
  Zbc steps retire and fit their records. It is not proved: the host leaves `CoreIdentities`
  abstract.

Neither `pointer`, `productReads` nor the advice link to `coverageTerm` constrains the view's
trace columns, so none of them gives `DecodesRun`. The advice link fixes only the live-record
count at the cycle point, and `coverageTerm` is an abstract host field.

## Main definitions

* `ZbcStepAt`, `zbcRunRow`: a Zbc step of the decoded run, and the words it reads and writes.
* `ZbcOutputsHold`: every Zbc step that writes a register writes the carry-less result.
* `CarrylessParts.DecodesRun`: the carry-less view reads the decoded run at each such step.
* `CoreRetiresZbc`: the core's half of `replay` (unproved).

## Main results

* `CarrylessParts.zbcOutputsHold_of_decodesRun`: the relation fixes the decoded outputs.
* `CarrylessParts.replay_of_decodesRun`: the `replay` premise of the carry-less slots.
* `CarrylessParts.sound_of_decodesRun`, `CarrylessParts.proofOfDecodesRun`: the soundness route
  of `Spine/ZbcSound.lean` with `DecodesRun` and `CoreRetiresZbc` in place of `replay`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open BinaryJoltQed.Full (fullSet)
open Constraints.Run (CarrylessRecord CarrylessRow carrylessMode)
open Spec (sailRegister)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

/-- The Zbc instruction of an instruction of `fullSet`, or `none` for another member. -/
def zbcInstr? {cfg : Bytecode.Configuration} : (fullSet cfg).Instr → Option Full.Zbc.Instr
  | ⟨⟨.zbc, _⟩, i⟩ => some i
  | _ => none

/-- **The step `m` of the run is the Zbc instruction `zi`**: the run lists an instruction at the
PC of the state before step `m`, and it is `zi` of the Zbc member. -/
def ZbcStepAt {s : Shape} (run : RunView s) (m : Fin run.length) (zi : Full.Zbc.Instr) : Prop :=
  ∃ instr, stepInstr run.code (run.states m.castSucc) = some instr ∧ zbcInstr? instr = some zi

/-- **The words of a Zbc step of the run**: `x[rs1]` and `x[rs2]` before the step and `x[rd]`
after it, with the mode of the operation. These are the words that the carry-less gather reads
at the step's cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::ZBC_SOURCES` -/
def zbcRunRow {s : Shape} (run : RunView s) (m : Fin run.length) (zi : Full.Zbc.Instr) :
    CarrylessRow where
  mode := some (carrylessMode zi.op)
  rs1 := sailRegister (run.states m.castSucc) zi.rs1
  rs2 := sailRegister (run.states m.castSucc) zi.rs2
  rdOut := sailRegister (run.states m.succ) zi.rd

/-- **Every Zbc step of the run that writes a register writes the carry-less result**: the
projection of its operation of the carry-less product of `x[rs1]` and `x[rs2]` before the step.
A step with `rd = x0` writes nothing and pushes no record.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def ZbcOutputsHold {s : Shape} (run : RunView s) : Prop :=
  ∀ m zi, ZbcStepAt run m zi → zi.rd ≠ 0 →
    sailRegister (run.states m.succ) zi.rd =
      zi.op.project (Full.Zbc.product (sailRegister (run.states m.castSucc) zi.rs1)
        (sailRegister (run.states m.castSucc) zi.rs2))

/-- **The core makes the Zbc steps valid once their outputs hold.** Where Zbc is on, the core
identities on a statement and committed data, and the carry-less outputs of the decoded run
(`ZbcOutputsHold`), make every Zbc step valid on that run (`AddonStepValid`).

This is a fact about the core of the verifier and is not proved: the host leaves
`CoreIdentities` abstract. What the core contributes is everything but the output word: the
step reads its sources from the registers and keeps the other registers, the PC moves on, a step
with `rd = x0` changes nothing, and the census of the carry-less records fits the header. That
census counts only the Zbc steps with a nonzero destination (`zbcTyping`), the steps that
`DecodesRun` covers: Rust lowers a Zbc instruction with `rd = x0` to a `NOOP` row
(`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row`), and its trace
pushes no record for it (`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs:539`).
Rust checks the registers in the register value evaluation
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::ValEvaluationValues::expand`
and the bytecode in `stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`. -/
def CoreRetiresZbc (H : HostObjects) : Prop :=
  ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    ZbcOutputsHold (H.decodeRun s i d) →
      AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d)

namespace CarrylessParts

variable {H : HostObjects} (C : CarrylessParts H)

/-- **The carry-less view reads the decoded run.**

* `kind`: the view has the carry-less roles.
* `covers`: where Zbc is on, under the core identities and the binary component's relation, each
  Zbc step of the decoded run that writes a register has a live record whose columns are the
  step's words (`zbcRunRow`). The record's class is the step's operation, and its committed
  column is a Boolean word.

This is the weakest form that gives `replay`. It does not say that the record names the step's
cycle. In Rust the covering record is the one whose pointer is that cycle.

Why it holds in Rust, and why it is not proved here. The verifier reads each registered
product's cycles from the trace lanes it decodes, in the loop over `product_reads`
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751`). The
advice coverage equation adds the counts of all add-ons and must equal the `ADVICE` selector at the
cycle point (`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`), and the
membership claim ties each record's class to the immediate of its row
(`bitz/bridge/classes.rs::binary_membership`). No field of `CarrylessParts` or of the host relates
the view's columns to `H.decodeRun`, so this needs the core's model of the trace. -/
structure DecodesRun : Prop where
  /-- The view has the carry-less roles. -/
  kind : ∀ s, (C.view s).kind = .carryless
  /-- Each Zbc step that writes a register has a live record with the step's words. -/
  covers : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d → ∀ m zi, ZbcStepAt (H.decodeRun s i d) m zi →
      zi.rd ≠ 0 → ∃ record < (C.view s).live, ∃ complement,
        (C.view s).CarrylessColumns d record ⟨m, zi.op, complement⟩
          (zbcRunRow (H.decodeRun s i d) m zi)

variable {C}

/-- **The relation fixes the decoded outputs.** Under `DecodesRun`, where Zbc is on, the core
identities and the binary component's relation make every Zbc step of the decoded run that
writes a register write the carry-less result.

How to read the proof: the covering record satisfies its product equation on the step's words
(`residual_eq_zero_iff_productHolds`), and the equation fixes the output word
(`CarrylessRecord.rdOut_eq_of_productHolds`).
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem zbcOutputsHold_of_decodesRun (law : C.DecodesRun) {s : Shape}
    (on : Addon.zbc.enabled s.configuration = true) {i : H.Instance s} {d : (H.Bundle s).Data}
    (core : H.CoreIdentities s i d) (relation : (C.view s).Relation (C.digits s) d) :
    ZbcOutputsHold (H.decodeRun s i d) := by
  intro m zi step written
  obtain ⟨record, live, complement, columns⟩ :=
    law.covers s on i d core relation m zi step written
  have holds : CarrylessRecord.ProductHolds ⟨m, zi.op, complement⟩
      (zbcRunRow (H.decodeRun s i d) m zi) :=
    ((C.view s).residual_eq_zero_iff_productHolds d record _ _ (law.kind s) columns).mp
      (relation.1 record (lt_of_lt_of_le live (C.view s).live_le))
  exact CarrylessRecord.rdOut_eq_of_productHolds holds

/-- **The `replay` premise of the carry-less slots**, from the view's reading of the decoded run
and the core's half. -/
theorem replay_of_decodesRun (law : C.DecodesRun) (core : CoreRetiresZbc H) :
    ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
      (C.view s).Relation (C.digits s) d →
        AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d) :=
  fun s on i d hCore relation =>
    core s on i d hCore (zbcOutputsHold_of_decodesRun law on hCore relation)

end CarrylessParts

namespace CarrylessParts

variable {H : Host} (C : CarrylessParts H.toHostObjects) (law : C.DecodesRun)
  (core : CoreRetiresZbc H.toHostObjects)

/-- **The verifier certifies the carry-less identities at one shape**, with `replay` from
`DecodesRun` and `CoreRetiresZbc`. This is `sound_of_route`. -/
theorem sound_of_decodesRun {s : Shape} (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.zbc.enabled s.configuration = true → C.SegmentRoute s) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d →
        (C.slots (replay_of_decodesRun law core)).semantics.Identities s i d :=
  C.sound_of_route (replay_of_decodesRun law core) premise route

/-- **The proofs of the carry-less product**, with soundness from the segment and `replay` from
`DecodesRun` and `CoreRetiresZbc`. This is `proofOfSegment`; its docstring and that of
`CarrylessParts.proof` say what the other fields need. -/
def proofOfDecodesRun (support : SupportFlags)
    (route : ∀ s, SupportedShape support s → Addon.zbc.enabled s.configuration = true →
      C.SegmentRoute s)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots (replay_of_decodesRun law core)) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots (replay_of_decodesRun law core)).semantics.addon
        (C.slots (replay_of_decodesRun law core)).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .zbc)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128)
      (native : List F128), H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots (replay_of_decodesRun law core)).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots (replay_of_decodesRun law core)).contents.adviceCount s i d r =
        H.coverageTerm s i d .zbc r) :
    ExtensionProof H (C.slots (replay_of_decodesRun law core)) support :=
  C.proofOfSegment (replay_of_decodesRun law core) support route honest prices encodes
    sources_agree advice

end CarrylessParts

end BinaryJoltQed.Piop.Composition.Full.Spine
