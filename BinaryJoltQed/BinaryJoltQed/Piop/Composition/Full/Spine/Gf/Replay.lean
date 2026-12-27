import BinaryJoltQed.Constraints.Run.Proofs.Records.Gf128
import BinaryJoltQed.Piop.Binary.Proofs.Typed
import BinaryJoltQed.Piop.Composition.Full.Spine.Gf.Sound

/-!
# The Xgf128 product reads the decoded run

The Xgf128 slots take `GfParts.Replay` as a premise: where Xgf128 is on, the core identities and
the binary component's relation make the Xgf128 steps valid on the run that the host decodes. As
for the carry-less product (`Spine/ProductReplay.lean`), no field of `GfParts` ties the view's
columns to that run. This file splits `Replay` at the destination pair.

* The product's half is proved. If every Xgf128 step is covered by a live record whose columns are
  the step's words in the decoded run, and whose committed column is the change of the high
  register of `rd` (`GfParts.DecodesRun`), the relation fixes both words of the destination pair
  to the field result (`GfOutputsHold`).
* The core's half is the named premise `CoreRetiresGf`. Given those words, the core makes the
  Xgf128 steps retire and fit their records. It is not proved: the host leaves `CoreIdentities`
  abstract.

Neither `pointer`, `productReads` nor the advice link to `coverageTerm` constrains the view's
trace columns, so none of them gives `DecodesRun`.

## Main definitions

* `GfStepAt`, `gfRunSources`: an Xgf128 step of the decoded run, and the words it reads and
  writes.
* `GfOutputsHold`: every Xgf128 step writes the field result to its destination pair.
* `GfParts.DecodesRun`: the Xgf128 view reads the decoded run at each step.
* `CoreRetiresGf`: the core's half of `Replay` (unproved).

## Main results

* `GfParts.gfOutputsHold_of_decodesRun`: the relation fixes the decoded destination pairs.
* `GfParts.replay_of_decodesRun`: the `Replay` premise of the Xgf128 slots.
* `GfParts.sound_of_decodesRun`, `GfParts.proofOfDecodesRun`: the soundness route of
  `Spine/Gf/Sound.lean` with `DecodesRun` and `CoreRetiresGf` in place of `Replay`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open BinaryJoltQed.Full (fullSet)
open Constraints.Run (GfRecord GfRecordHolds GfSources)
open Spec (sailRegister)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)

/-- The Xgf128 instruction of an instruction of `fullSet`, or `none` for another member. -/
def gfInstr? {cfg : Bytecode.Configuration} : (fullSet cfg).Instr → Option Ext.Gf128.Instr
  | ⟨⟨.gf128, _⟩, i⟩ => some i
  | _ => none

/-- **The step `m` of the run is the Xgf128 instruction `gi`**: the run lists an instruction at
the PC of the state before step `m`, and it is `gi` of the Xgf128 member. -/
def GfStepAt {s : Shape} (run : RunView s) (m : Fin run.length) (gi : Ext.Gf128.Instr) : Prop :=
  ∃ instr, stepInstr run.code (run.states m.castSucc) = some instr ∧ gfInstr? instr = some gi

/-- **The words of an Xgf128 step of the run**: the low and high registers of the three pairs
before the step, the low register of `rd` after it, and an `ADVICE` row with the class code of
the operation. These are the sources that the Xgf128 gather reads at the step's cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES` -/
def gfRunSources {s : Shape} (run : RunView s) (m : Fin run.length) (gi : Ext.Gf128.Instr) :
    GfSources where
  rs1 := sailRegister (run.states m.castSucc) gi.rs1.low
  rs2 := sailRegister (run.states m.castSucc) gi.rs2.low
  rdPre := sailRegister (run.states m.castSucc) gi.rd.low
  rdOut := sailRegister (run.states m.succ) gi.rd.low
  advice := true
  imm := Full.Gf128Set.adviceCode gi.op
  rs1Hi := sailRegister (run.states m.castSucc) gi.rs1.high
  rs2Hi := sailRegister (run.states m.castSucc) gi.rs2.high
  rdPreHi := sailRegister (run.states m.castSucc) gi.rd.high

/-- **The high increment of an Xgf128 step of the run**: the XOR of the high register of `rd`
before and after the step.
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord` -/
def gfRunIncrement {s : Shape} (run : RunView s) (m : Fin run.length) (gi : Ext.Gf128.Instr) :
    Rv64i.Word :=
  sailRegister (run.states m.castSucc) gi.rd.high ^^^ sailRegister (run.states m.succ) gi.rd.high

/-- **Every Xgf128 step of the run writes the field result to its destination pair**: both
registers of `rd` after the step are those of `Ext.Gf128.step` on the registers before it. -/
def GfOutputsHold {s : Shape} (run : RunView s) : Prop :=
  ∀ m gi, GfStepAt run m gi →
    sailRegister (run.states m.succ) gi.rd.low =
        Ext.Gf128.step gi (sailRegister (run.states m.castSucc)) gi.rd.low ∧
      sailRegister (run.states m.succ) gi.rd.high =
        Ext.Gf128.step gi (sailRegister (run.states m.castSucc)) gi.rd.high

/-- **The core makes the Xgf128 steps valid once their destination pairs hold.** Where Xgf128 is
on, the core identities on a statement and committed data, and the destination pairs of the
decoded run (`GfOutputsHold`), make every Xgf128 step valid on that run (`AddonStepValid`).

This is a fact about the core of the verifier and is not proved: the host leaves
`CoreIdentities` abstract. What the core contributes is everything but the destination pair:
the step reads its sources from the registers and keeps the other registers, the PC moves on,
and the census of the Xgf128 records fits the header. Rust checks the registers in the register
value evaluation `stages/memory/value/mod.rs::ValEvaluationValues::expand` and the bytecode in
`stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`. -/
def CoreRetiresGf (H : HostObjects) : Prop :=
  ∀ s, Addon.xgf128.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    GfOutputsHold (H.decodeRun s i d) →
      AddonStepValid H.sup .xgf128 (H.semantic s i d) (H.decodeRun s i d)

namespace GfParts

variable {H : HostObjects} (C : GfParts H)

/-- **The Xgf128 view reads the decoded run.** Where Xgf128 is on, under the core identities and
the binary component's relation, each Xgf128 step of the decoded run has a live record whose
columns are the step's sources (`gfRunSources`). The record's class is the step's operation, and
its committed column is the step's high increment (`gfRunIncrement`).

This is the weakest form that gives `Replay`. It does not say that the record names the step's
cycle. In Rust the covering record is the one whose pointer is that cycle, and every Xgf128 step
pushes one (`source_trace/segment/replay/exec.rs::execute_binary_mini`).

Why it holds in Rust, and why it is not proved here. The verifier reads each registered
product's cycles from the trace lanes it decodes, in the loop over `product_reads`
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751`). The
advice coverage equation adds the counts of all add-ons
(`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`), the membership claim ties
each record's class to the immediate of its row
(`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`), and the register
value evaluation adds the committed high increment to the high register of the pair
(`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::ValEvaluationValues::expand`,
`:195`, `inc_hi`). No field of `GfParts` or of the host relates the view's columns to
`H.decodeRun`, so this needs the core's model of the trace. -/
def DecodesRun : Prop :=
  ∀ s, Addon.xgf128.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d → ∀ m gi, GfStepAt (H.decodeRun s i d) m gi →
      ∃ record < (C.view s).live,
        (C.view s).GfColumns d record ⟨m, gi.op, gfRunIncrement (H.decodeRun s i d) m gi⟩
          (gfRunSources (H.decodeRun s i d) m gi)

variable {C}

/-- **The relation fixes the decoded destination pairs.** Under `DecodesRun`, where Xgf128 is on,
the core identities and the binary component's relation make every Xgf128 step of the decoded
run write the field result to both registers of its destination pair.

How to read the proof: the covering record satisfies its product equation on the step's sources
(`residual_eq_zero_iff_gfProductHolds`). Its `ADVICE` and code sources are those of the step, so
it satisfies the record relation, which fixes the low output word and the high word after the
increment (`GfRecordHolds.step_low`, `GfRecordHolds.step_high`).
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem gfOutputsHold_of_decodesRun (law : C.DecodesRun) {s : Shape}
    (on : Addon.xgf128.enabled s.configuration = true) {i : H.Instance s}
    {d : (H.Bundle s).Data} (core : H.CoreIdentities s i d)
    (relation : (C.view s).Relation (C.digits s) d) : GfOutputsHold (H.decodeRun s i d) := by
  intro m gi step
  obtain ⟨record, live, columns⟩ := law s on i d core relation m gi step
  have holds : GfRecordHolds (gfRunSources (H.decodeRun s i d) m gi)
      ⟨m, gi.op, gfRunIncrement (H.decodeRun s i d) m gi⟩ :=
    ⟨rfl, rfl, ((C.view s).residual_eq_zero_iff_gfProductHolds d record _ _ (C.view_kind s)
      columns).mp (relation.1 record (lt_of_lt_of_le live (C.view s).live_le))⟩
  have reads : (gfRunSources (H.decodeRun s i d) m gi).ReadsRegisters gi
      (sailRegister ((H.decodeRun s i d).states m.castSucc)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨holds.step_low reads rfl, ?_⟩
  rw [← holds.step_high reads rfl]
  simp only [gfRunSources, gfRunIncrement, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- **The `Replay` premise of the Xgf128 slots**, from the view's reading of the decoded run and
the core's half. -/
theorem replay_of_decodesRun (law : C.DecodesRun) (core : CoreRetiresGf H) : C.Replay :=
  fun s on i d hCore relation =>
    core s on i d hCore (gfOutputsHold_of_decodesRun law on hCore relation)

end GfParts

namespace GfParts

variable {H : Host} (C : GfParts H.toHostObjects) (law : C.DecodesRun)
  (core : CoreRetiresGf H.toHostObjects)

/-- **The verifier certifies the Xgf128 identities at one shape**, with `Replay` from
`DecodesRun` and `CoreRetiresGf`. This is `sound_of_route`. -/
theorem sound_of_decodesRun {s : Shape} (premise : H.Instance s → (H.Bundle s).Data → Prop)
    (route : Addon.xgf128.enabled s.configuration = true → C.SegmentRoute s) :
    ClaimCertificate (fun i => H.remaining s (H.defaultRoute s) i) (H.error s)
      fun i d => premise i d →
        (C.slots (replay_of_decodesRun law core)).semantics.Identities s i d :=
  C.sound_of_route (replay_of_decodesRun law core) premise route

/-- **The proofs of the Xgf128 product**, with soundness from the segment and `Replay` from
`DecodesRun` and `CoreRetiresGf`. This is `proofOfSegment`; the docstring of
`CarrylessParts.proof` says what the other fields need. -/
def proofOfDecodesRun (support : SupportFlags)
    (route : ∀ s, SupportedShape support s → Addon.xgf128.enabled s.configuration = true →
      C.SegmentRoute s)
    (honest : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      HonestAddonPasses H (C.slots (replay_of_decodesRun law core)) s x w)
    (prices : ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots (replay_of_decodesRun law core)).semantics.addon
        (C.slots (replay_of_decodesRun law core)).contents s)
    (encodes : ∀ s, SupportedShape support s → ∀ x w, H.HonestInput s x w →
      H.EncodesRecords s x w .xgf128)
    (sources_agree : ∀ s, SupportedShape support s → ∀ i e r (d : (H.Bundle s).Data)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin s.core.logT → F128)
      (native : List F128), H.NativeTrue s d bitPoint cyclePoint native →
      ∀ p ∈ (C.slots (replay_of_decodesRun law core)).contents.cycleProviders s i e r,
        p.SourcesAgree d bitPoint cyclePoint native)
    (advice : ∀ s, SupportedShape support s → ∀ i d r,
      (C.slots (replay_of_decodesRun law core)).contents.adviceCount s i d r =
        H.coverageTerm s i d .xgf128 r) :
    ExtensionProof H (C.slots (replay_of_decodesRun law core)) support :=
  C.proofOfSegment (replay_of_decodesRun law core) support route honest prices encodes
    sources_agree advice

end GfParts

end BinaryJoltQed.Piop.Composition.Full.Spine
