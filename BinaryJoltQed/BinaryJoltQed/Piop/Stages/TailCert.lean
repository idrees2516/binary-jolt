import BinaryJoltQed.Piop.Stages.Keeps
import BinaryJoltQed.Piop.Stages.TailClaims

/-!
# The certificate of the RV64I tail

In Rust the caller passes the router outputs to the later stages of the tail (`memory.value`
receives only that of `router.slots`), so each stage reads `x_s` and `r₃` from the router
directly. The Lean outputs
of the memory stages instead keep the input points, and for `memory.bytecode` the whole input
record, so that the claims a later stage reads can be stated at the output (`BytecodePost b`,
`BytecodeMirrorPending … b.aBc`). This is a modelling choice. `Stage.Keeps` says that the two
readings agree: on every transcript each memory stage outputs the points it was given.

* `memory.read` outputs the bit point `p` and the cycle point `r₃` of its input;
* `memory.value` outputs the address point `a_ram` and the bit point `p` of its input;
* `memory.bytecode` outputs its whole input record.

## Main definitions

* `TailLaterClaims`: the claims before the tail that `memory.read` does not read, carried past
  each `run` line in `soundAt_rv64iTail`.

## Main statements

* `memoryReadStage_keeps`, `memoryValueStage_keeps`, `memoryBytecodeStage_keeps`: each memory
  stage outputs the points of its input.
* `columnOpeningStage_post_true`: `open.columns` leaves no claim.
* `completeAt_rv64iTail`, `soundAt_rv64iTail`: the tail is complete and sound at each input.
* `rv64iTail_cert`: the tail is certified, with the error `rv64iTailStage_errBound`. Its one
  hypothesis is `TableAgrees`: the trace view and the bit table read the same committed data.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` takes `x_s` and `r₃` from
  the router (lines 36-41) and passes `router.slots` and `cycles.output` to `memory.read`
  (lines 42-54) and to the `upstream_cells` of `memory.bytecode` (lines 110-114).
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279) takes `router_slots` and `router_cycles` the same way.
* `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::Output` (lines 48-60) holds
  `log_K_ram`, the claims, their points at `a_ram` and `r₄`, the ports and the protection weight,
  with no `r₃`.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) holds
  the address claim, the address point `a_bc`, the folds `bytecode_folds` (line 56) and the
  column point, with no input record. The Lean output recomputes the folds from the kept input
  (`bytecodeFold`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable (admitted : Admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **`memory.read` passes on `p` and `r₃`**: on every transcript its output holds the bit point
`p` and the cycle point `r₃` of its input; the draw passes on its input, and the batch builds its
output with the input's `p` and `r₃`. -/
theorem memoryReadStage_keeps :
    (memoryReadStage admitted bitsOf).Keeps (fun x => (x.p, x.r₃))
      fun y => (y.openings.p, y.r₃) :=
  Stage.Keeps.seq (drawStage_keeps _) ((readBatch admitted bitsOf).stageWithSide_keeps
    (readMirror admitted bitsOf) (f := fun w => (w.claims.p, w.claims.r₃))
    (g := fun y => (y.openings.p, y.r₃)) fun _ _ _ _ _ => rfl) fun _ => rfl

/-- **`memory.value` passes on `a_ram` and `p`**: on every transcript its output holds the address
point `a_ram` and the bit point `p` of its input. -/
theorem memoryValueStage_keeps :
    (memoryValueStage admitted bitsOf).Keeps (fun x => (x.aRam, x.p)) fun z => (z.aRam, z.p) :=
  Stage.Keeps.seq (drawStage_keeps _) (Batch.stage_keeps (valueBatch admitted bitsOf)
    (f := fun w => (w.claims.aRam, w.claims.p)) (g := fun z => (z.aRam, z.p))
    fun _ _ _ _ _ => rfl) fun _ => rfl

/-- **`memory.bytecode` passes on its input**: on every transcript its output record `b.input` is
the input it was given. The halt check passes its input on, and so does the draw. -/
theorem memoryBytecodeStage_keeps :
    (memoryBytecodeStage admitted bitsOf).Keeps id fun b => b.input :=
  Stage.Keeps.seq (g₁ := id) (fun _ _ _ => rfl) (Stage.Keeps.seq (drawStage_keeps _)
    ((bytecodeBatch admitted bitsOf).stageWithSide_keeps (bytecodeMirror admitted bitsOf)
      (f := fun w => w.claims) (g := fun b => b.input) fun _ _ _ _ _ => rfl) fun _ => rfl)
    fun _ => rfl

/-! ## The certificate -/

variable {admitted} (view : TableView admitted O) (shape : CycleBatchShape admitted)
  (oracle : TraceOracle view)

variable {view shape} in
/-- **The claims before the tail that `memory.read` does not read**: the terms of
`memory.bytecode` that no stage of the tail leaves, the bytecode mirror claim at `r₃`, the claimed
halt that the halt check of `memory.bytecode` tests, and the claims of `reduce.cycles` that no
stage of the tail leaves, as in `TailInputHolds`. -/
def TailLaterClaims (x : TailInput view shape) (d : O.Data) : Prop :=
  (∀ y z t, t.group ≠ some .read → t.group ≠ some .value →
      claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) (bitsOf d) t) ∧
    BytecodeMirrorRestricted admitted x.r₃ (bitsOf d) ∧
    FinalRowHalts admitted.widths admitted.pub admitted.statement.panic ∧
    ∀ y z b, RouterCycleClaims view shape (cycleInputOf x y z b) d

/-- **`open.columns` leaves no claim**: its output claims hold in both cases. -/
theorem columnOpeningStage_post_true (u : Unit) (d : O.Data) :
    (columnOpeningStage view shape oracle).Post u d := by
  unfold columnOpeningStage
  split <;> trivial

/-- **The tail is complete**: from the claims before the tail, every honest run accepts and
keeps the committed data. Each stage runs on true input claims. Those of `memory.bytecode` are
the terms of the tail input, the openings of the memory stages (`termTrueValue_rs1Ra` and after)
and the claimed halt, so its halt check passes. Those of `reduce.cycles` are the claims that the
memory stages leave (`cycleInputClaims_iff`). The `True` in the postcondition is the `Post`
of `open.columns`. -/
theorem completeAt_rv64iTail (agrees : TableAgrees view bitsOf) {x : TailInput view shape}
    {d : O.Data} (pre : TailInputHolds view shape bitsOf x d) :
    CompleteAt (rv64iTail admitted view shape bitsOf oracle x) d fun _ e => e = d ∧ True := by
  rw [rv64iTail_eq_bind]
  refine (memoryReadStage_cert admitted bitsOf).bindCompleteKeeps
    (memoryReadStage_keeps admitted bitsOf) pre.read fun y post₁ keep₁ => ?_
  obtain ⟨value, ⟨rs1, rs2, rd, ramRa⟩, ramPending⟩ :=
    (memoryReadStage_post_iff bitsOf y d).mp post₁
  refine (memoryValueStage_cert admitted bitsOf).bindCompleteKeeps
    (memoryValueStage_keeps admitted bitsOf) value fun z post₂ keep₂ => ?_
  have hz : z.values = valueOpenings (bitsOf d) z.aRam z.p z.r₅ := post₂
  rw [show z.aRam = y.openings.aRam from congrArg Prod.fst keep₂,
    show z.p = y.openings.p from congrArg Prod.snd keep₂,
    show y.openings.p = slice x.x 0 6 from congrArg Prod.fst keep₁] at hz
  have holds : BytecodeInputHolds (bytecodeInputOf x y z) (bitsOf d) := by
    intro t
    cases t
    case rs1Ra => exact rs1.trans (termTrueValue_rs1Ra (bytecodeInputOf x y z) (bitsOf d)
      y.openings.p y.openings.γp).symm
    case rs2Ra => exact rs2.trans (termTrueValue_rs2Ra (bytecodeInputOf x y z) (bitsOf d)
      y.openings.p y.openings.γp).symm
    case rdWaRead => exact rd.trans (termTrueValue_rdWaRead (bytecodeInputOf x y z) (bitsOf d)
      y.openings.p y.openings.γp).symm
    case rdWaWrite =>
      exact (congrArg ValueValues.rdWa hz).trans
        (termTrueValue_rdWaWrite (bytecodeInputOf x y z) (bitsOf d) (slice x.x 0 6)).symm
    case store =>
      exact (congrArg ValueValues.store hz).trans
        (termTrueValue_store (bytecodeInputOf x y z) (bitsOf d) (slice x.x 0 6)).symm
    all_goals exact pre.bytecode y z _ nofun nofun
  refine (memoryBytecodeStage_cert admitted bitsOf).bindCompleteKeeps
    (memoryBytecodeStage_keeps admitted bitsOf) ⟨holds, pre.bytecodeMirror, pre.halts⟩
    fun b post₃ keep₃ => ?_
  have pending : BytecodeMirrorPending admitted x.r₃ b.aBc (bitsOf d) := by
    have h : BytecodeMirrorPending admitted b.input.r₃ b.aBc (bitsOf d) := post₃.2
    rw [show b.input = bytecodeInputOf x y z from keep₃] at h
    exact h
  have hr₃ : y.r₃ = x.r₃ := congrArg Prod.snd keep₁
  rw [hr₃] at ramPending
  have cycles := (cycleInputClaims_iff (agrees d) keep₃).mpr
    ⟨pre.cycles y z b, post₃.1, pending, ramRa, ramPending, congrArg ValueValues.ramRa hz,
      congrArg ValueValues.inc hz⟩
  refine (cycleReductionStage_cert view shape).bindComplete cycles fun c post₄ => ?_
  refine (columnOpeningStage_cert view shape oracle).bindComplete
    ((columnOpeningStage_pre view shape oracle c d).mpr post₄) fun _ _ => ?_
  exact completeAt_output ⟨rfl, trivial⟩

/-- **The tail is sound**: from false claims before the tail, a run accepts only through a bad
challenge of one of the five stages. A claim before the tail is read by the first stage that
tests it, and a claim that a stage leaves is read by the later stages that test it; each step
reads the claims back from the later input claims (`memoryReadStage_post_iff`,
`termTrueValue_rs1Ra` and after, `cycleInputClaims_iff`), and the claims before the tail that
range over the outputs of the memory stages are rebuilt from their instance at the actual
outputs (`bytecodeTerm_transport`, `routerCycleClaims_transport`). -/
theorem soundAt_rv64iTail (agrees : TableAgrees view bitsOf) (x : TailInput view shape)
    (d : O.Data) :
    SoundAt (rv64iTail admitted view shape bitsOf oracle x) d
      (TailInputHolds view shape bitsOf x d) (fun _ _ => True)
      (rv64iTailStage admitted view shape bitsOf oracle).err := by
  rw [rv64iTail_eq_bind]
  refine (memoryReadStage_cert admitted bitsOf).bindScopeKeeps
    (memoryReadStage_keeps admitted bitsOf) (frame := TailLaterClaims bitsOf x d)
    (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩) fun y keep₁ => ?_
  refine (memoryValueStage_cert admitted bitsOf).bindScopeKeeps
    (memoryValueStage_keeps admitted bitsOf)
    (frame := UntouchedReadClaims y (bitsOf d) ∧ TailLaterClaims bitsOf x d)
    (fun h => ⟨(memoryReadStage_post_iff bitsOf y d).mpr ⟨h.1, h.2.1⟩, h.2.2⟩)
    fun z keep₂ => ?_
  have hA : z.aRam = y.openings.aRam := congrArg Prod.fst keep₂
  have hp : z.p = slice x.x 0 6 :=
    (congrArg Prod.snd keep₂).trans (congrArg Prod.fst keep₁)
  refine (memoryBytecodeStage_cert admitted bitsOf).bindScopeKeeps
    (memoryBytecodeStage_keeps admitted bitsOf)
    (frame := (y.openings.values.ramRa = twoPartValue y.openings.aRam y.openings.r₄
        (Tables.ramRa admitted.widths (fieldTable (bitsOf d))) ∧
        RamMirrorPending admitted y.r₃ y.openings.aRam (bitsOf d)) ∧
      (z.values.ramRa = (valueOpenings (bitsOf d) y.openings.aRam (slice x.x 0 6) z.r₅).ramRa ∧
        z.values.inc = (valueOpenings (bitsOf d) y.openings.aRam (slice x.x 0 6) z.r₅).inc) ∧
      ∀ y z b, RouterCycleClaims view shape (cycleInputOf x y z b) d)
    (fun ⟨⟨holds, restricted, halts⟩, ⟨ramRa, ramPending⟩, ⟨ramVal, inc⟩, router⟩ => ?_)
    fun b keep₃ => ?_
  · have rd := (holds .rdWaWrite).trans (termTrueValue_rdWaWrite _ _ (slice x.x 0 6))
    have st := (holds .store).trans (termTrueValue_store _ _ (slice x.x 0 6))
    refine ⟨?_, ⟨⟨(holds .rs1Ra).trans (termTrueValue_rs1Ra _ _ _ _),
      (holds .rs2Ra).trans (termTrueValue_rs2Ra _ _ _ _),
      (holds .rdWaRead).trans (termTrueValue_rdWaRead _ _ _ _), ramRa⟩, ramPending⟩,
      fun _ _ t h₁ h₂ => bytecodeTerm_transport t h₁ h₂ (holds t), restricted, halts, router⟩
    show z.values = valueOpenings (bitsOf d) z.aRam z.p z.r₅
    rw [hA, hp]
    exact congrArg₂ (fun a c => ValueValues.mk a c z.values.inc z.values.ramRa) rd st |>.trans
      (congrArg₂ (fun a c => ValueValues.mk _ _ a c) inc ramVal)
  refine (cycleReductionStage_cert view shape).bindScope (frame := True) (fun h => ?_)
    fun c => ?_
  · have parts := (cycleInputClaims_iff (agrees d) keep₃).mp h.1
    have pending := parts.bytecodeMirror
    rw [← show (bytecodeInputOf x y z).r₃ = x.r₃ from rfl, ← show b.input = bytecodeInputOf x y z
      from keep₃] at pending
    have ramMirror : RamMirrorPending admitted y.r₃ y.openings.aRam (bitsOf d) := by
      rw [show y.r₃ = x.r₃ from congrArg Prod.snd keep₁]
      exact parts.ramMirror
    exact ⟨⟨parts.address, pending⟩, ⟨parts.ramRaRead, ramMirror⟩, ⟨parts.ramRaVal, parts.inc⟩,
      fun _ _ _ => routerCycleClaims_transport parts.router⟩
  refine (columnOpeningStage_cert view shape oracle).bindScope (frame := True)
    (fun h => ⟨(columnOpeningStage_pre view shape oracle c d).mp h.1, trivial⟩) fun u => ?_
  exact soundAt_output fun _ => ⟨columnOpeningStage_post_true view shape oracle u d, trivial⟩

/-- **The certificate of the RV64I tail**, with the error bound `rv64iTailStage_errBound`, the
sum of the five stage errors. It holds when the trace view and the bit table read the same
committed data (`TableAgrees`), and under no other hypothesis. -/
theorem rv64iTail_cert (agrees : TableAgrees view bitsOf) :
    (rv64iTailStage admitted view shape bitsOf oracle).Cert :=
  Stage.Cert.of_inputs
    (fun x d tr => by
      rw [show (rv64iTailStage admitted view shape bitsOf oracle).script x =
        rv64iTail admitted view shape bitsOf oracle x from rfl, rv64iTail_eq_bind]
      exact eval_bind_keeps ((memoryReadStage_cert admitted bitsOf).keeps _ d)
        (fun _ => eval_bind_keeps ((memoryValueStage_cert admitted bitsOf).keeps _ d)
          fun _ => eval_bind_keeps ((memoryBytecodeStage_cert admitted bitsOf).keeps _ d)
            fun _ => eval_bind_keeps ((cycleReductionStage_cert view shape).keeps _ d)
              fun _ => eval_bind_keeps ((columnOpeningStage_cert view shape oracle).keeps _ d)
                fun _ _ => rfl) tr)
    (fun _ _ pre => completeAt_rv64iTail bitsOf view shape oracle agrees pre)
    (soundAt_rv64iTail bitsOf view shape oracle agrees)
    fun path => ((memoryReadStage_cert admitted bitsOf).sum_errThen_le
      ((memoryValueStage_cert admitted bitsOf).sum_errThen_le
        ((memoryBytecodeStage_cert admitted bitsOf).sum_errThen_le
          ((cycleReductionStage_cert view shape).sum_errThen_le
            (columnOpeningStage_cert view shape oracle).sum_errThenOutput_le))) path).trans_eq
      (by simp only [rv64iTailStage, add_assoc])

end BinaryJoltQed.Piop.Stages
