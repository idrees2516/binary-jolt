import BinaryJoltQed.Piop.Stages.TailCert
import BinaryJoltQed.Piop.Stages.M.Tail.TailClaims

/-!
# The certificate of the RV64IM tail

The proof follows that of the RV64I tail (`Stages/TailCert.lean`), with `memory.bytecode`
replaced by the configured stage with the record reduction and the auxiliary opening after
`open.columns`. Two facts are new.

* The tensor claims of `reduce.cycles` include the pointer claims, which the record reduction
  leaves at the reads that `memory.bytecode` outputs. They are not claims before the tail.
  Completeness derives them from the true reads (`MRecordPointerClaims`, an output claim of
  `memory.bytecode`) with the premise `PointerTensorsHold`; soundness derives the true reads from
  them with the premise `PointerTensorsDetermine`. `M/Tail/PointerFamily.lean` proves both for
  the tensor claims that Rust builds.
* The read and value stages run on the configured rows, which `memory.bytecode` also reads, so
  its read and value terms are the openings of those stages (`configuredTrueValue_rs1Ra` and the
  lemmas after it).

## Main definitions

* `MTailClaimsAfterRead`: the claims before the tail that `memory.read` does not read, which the
  proof carries past the first stage.

## Main statements

* `configuredTrueValue_congr`: a configured term outside the read and value groups reads only
  the slot point and `r₃`.
* `configuredBytecodeWithM_keeps`: `memory.bytecode` outputs the configured input it was given.
* `completeAt_rv64imTail`, `soundAt_rv64imTail`: the tail is complete and sound at each input.
* `rv64imTailOStage_cert`: the tail is certified, with the soundness error `rv64imTailErrBound`
  and completeness error zero.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs:189-234` runs `memory.bytecode`
  with its hosted senders, the record reduction among them.
* `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375` turns the record reduction's
  reads into the pointer claims of `reduce.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Piop.Integer (ExponentSchedule)
open BinaryJoltQed.Piop.Integer.Bridge
open BinaryJoltQed.Verifier.Transcript (F128)

section Congr

variable {admitted : Verifier.Admitted} {native : Memory.Bytecode.NativeConfiguration admitted}
  {A : Type}
  (addedRow : A → Fin (2 ^ admitted.logKBytecode) → F128)
  (x₁ x₂ : ConfiguredBytecodeInput admitted A) {s : BytecodeTerm ⊕ A}
  (h₁ : configuredGroup s ≠ some .read) (h₂ : configuredGroup s ≠ some .value)
include h₁ h₂

/-- The row of a configured term outside the read and value groups reads only the slot point. -/
theorem configuredRow_congr (hx : x₁.base.x = x₂.base.x) :
    native.view.row addedRow x₁.base.points s = native.view.row addedRow x₂.base.points s := by
  rcases s with t | a
  · cases t <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
      simp only [BytecodeView.row, Sum.elim_inl, BytecodeView.nativeRow, BytecodeInput.points,
        hx]
  · simp only [BytecodeView.row, Sum.elim_inr]

/-- The table of a configured term outside the read and value groups reads only `r₃`. -/
theorem configuredTable_congr (hr : x₁.base.r₃ = x₂.base.r₃) (bits : BitTable admitted) :
    native.view.table x₁.base.points bits s = native.view.table x₂.base.points bits s := by
  rcases s with t | a
  · cases t <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
      simp only [BytecodeView.table, BytecodeView.group, Sum.elim_inl, BytecodeTerm.group,
        BytecodeView.readTable, BytecodeInput.points, bytecodeCycleWeight_router,
        bytecodeCycleWeight_entry, bytecodeCycleWeight_next, hr]
  · simp only [BytecodeView.table, BytecodeView.group, Sum.elim_inr, BytecodeView.readTable,
      BytecodeInput.points, bytecodeCycleWeight_router, hr]

/-- The true value of a configured term outside the read and value groups reads only the slot
point and `r₃`. -/
theorem configuredTrueValue_congr (hx : x₁.base.x = x₂.base.x) (hr : x₁.base.r₃ = x₂.base.r₃)
    (bits : BitTable admitted) :
    configuredTrueValue native addedRow x₁ bits s =
      configuredTrueValue native addedRow x₂ bits s := by
  unfold configuredTrueValue BytecodeView.trueValue
  rw [configuredRow_congr addedRow x₁ x₂ h₁ h₂ hx, configuredTable_congr x₁ x₂ h₁ h₂ hr]

end Congr

variable {O : OracleBundle} (bview : BridgeView O) (certificate : PointerCertificateView bview)
  (bitsOf : O.Data → BitTable bview.admitted)

/-- **`memory.bytecode` with the record reduction passes on its configured input**: on every
transcript the output record `b.1.input` is the configured input it was given. The halt check
and the draw pass their input on, and the extended batch builds the native output from it. -/
theorem configuredBytecodeWithM_keeps :
    (configuredBytecodeWithM bview certificate bitsOf).Keeps Prod.fst
      fun b => b.1.input :=
  Stage.Keeps.seq (g₁ := Prod.fst) (fun _ _ _ => rfl) (Stage.Keeps.seq (drawStage_keeps Prod.fst)
    (Batch.stageWithSide_keeps _ _
      (f := fun w : WithValue (ConfiguredBytecodeInput bview.admitted Unit)
        (BytecodeTerm ⊕ Unit → F128) × (MRecordWeights bview × MRecordInput bview certificate) =>
          w.1.claims)
      (g := fun b : ConfiguredBytecodeOutput bview.admitted Unit ×
        MRecordOutput bview certificate => b.1.input)
      fun _ _ _ _ _ => rfl) fun _ => rfl) fun _ => rfl

variable {logBits : ℕ} (levels : ExponentSchedule logBits)

/-- **The input claim of the auxiliary opening is `AuxOpeningHolds`**, with one level or more. -/
theorem auxOpeningStage_pre (aux : AuxClaimOracle levels O) :
    (auxOpeningStage levels aux).Pre = AuxOpeningHolds levels aux := by
  unfold auxOpeningStage
  split <;> rfl

/-- **The auxiliary opening leaves no claim**, with one level or more. -/
theorem auxOpeningStage_post_true (aux : AuxClaimOracle levels O) (u : Unit) (d : O.Data) :
    (auxOpeningStage levels aux).Post u d := by
  unfold auxOpeningStage
  split <;> trivial

variable {bview certificate} {view : TableView bview.admitted O}
  {shape : CycleBatchShape bview.admitted} {levels} {otherCount : ℕ}
  (family : (Fin otherCount → TensorClaim view) → MRecordOutput bview certificate →
    Fin (familySize shape) → TensorClaim view)

/-- **The terms of the configured `memory.bytecode` outside the read and value groups do not
depend on the memory stages**: their claimed and true values read only the slot point, `r₃`, the
fetched claims and the `Advice` claim of the tail input, so a term that holds at the input built
from one pair of outputs `(y, z)` holds at the input built from any other. -/
theorem configuredTerm_transport
    {x : MTailInput bview certificate view shape levels otherCount}
    {bits : BitTable bview.admitted} {y y' : ReadStageOutput bview.admitted}
    {z z' : ValueOutput bview.admitted} (s : BytecodeTerm ⊕ Unit)
    (h₁ : configuredGroup s ≠ some .read) (h₂ : configuredGroup s ≠ some .value)
    (h : configuredClaimedValue bview.bytecode (mBytecodeInputOf x y z).1 s =
      configuredTrueValue bview.bytecode (rv64imAdvice bview.bytecode)
        (mBytecodeInputOf x y z).1 bits s) :
    configuredClaimedValue bview.bytecode (mBytecodeInputOf x y' z').1 s =
      configuredTrueValue bview.bytecode (rv64imAdvice bview.bytecode)
        (mBytecodeInputOf x y' z').1 bits s := by
  have hc : configuredClaimedValue bview.bytecode (mBytecodeInputOf x y' z').1 s =
      configuredClaimedValue bview.bytecode (mBytecodeInputOf x y z).1 s := by
    rcases s with t | ⟨⟩
    · cases t <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | rfl
    · rfl
  rw [hc, h]
  exact configuredTrueValue_congr (rv64imAdvice bview.bytecode) (mBytecodeInputOf x y z).1
    (mBytecodeInputOf x y' z').1 h₁ h₂ rfl rfl bits

variable (aux : AuxClaimOracle levels O)

/-- **The claims before the RV64IM tail that `memory.read` does not read**: the terms of
`memory.bytecode` that no stage of the tail leaves, the bytecode mirror claim at `r₃`, the
claimed halt, the input claim of the record reduction, the tensor claims fixed at the tail input,
the router claims of `reduce.cycles` and the auxiliary partials, as in `MTailInputHolds`. -/
def MTailClaimsAfterRead (x : MTailInput bview certificate view shape levels otherCount)
    (d : O.Data) : Prop :=
  (∀ y z s, configuredGroup s ≠ some .read → configuredGroup s ≠ some .value →
      configuredClaimedValue bview.bytecode (mBytecodeInputOf x y z).1 s =
        configuredTrueValue bview.bytecode (rv64imAdvice bview.bytecode)
          (mBytecodeInputOf x y z).1 (bitsOf d) s) ∧
    BytecodeMirrorRestricted bview.admitted x.r₃ (bitsOf d) ∧
    ConfiguredFinalRowHalts bview.bytecode ∧
    MRecordClaimHolds bview certificate x.weights x.record d ∧
    (∀ j, TensorClaimHolds view (x.others j) d) ∧
    (∀ y z b, MRouterCycleClaims view shape (mCycleInputOf family x y z b) d) ∧
    AuxOpeningHolds levels aux x.aux d

variable (oracle : TraceOracle view)

/-- **The RV64IM tail is complete**: from the claims before the tail, every honest run accepts
and keeps the committed data. As for RV64I (`completeAt_rv64iTail`), each stage runs on true
input claims. The read and value terms of `memory.bytecode` are the openings of the memory stages
on the configured rows (`configuredTrueValue_rs1Ra` and the lemmas after it); the pointer claims
of `reduce.cycles` follow from the true reads that `memory.bytecode` outputs
(`PointerTensorsHold`); and the auxiliary opening reads the claims before the tail. -/
theorem completeAt_rv64imTail (agrees : TableAgrees view bitsOf)
    (pointers : PointerTensorsHold family (TensorClaimHolds view))
    {x : MTailInput bview certificate view shape levels otherCount} {d : O.Data}
    (pre : MTailInputHolds bview certificate view shape levels otherCount family bitsOf
      aux x d) :
    CompleteAt (rv64imTail bview certificate view shape levels otherCount family bitsOf
      oracle aux x) d fun _ e => e = d ∧ True := by
  rw [rv64imTail_eq_bind]
  refine (memoryReadStage_cert bview.admitted bitsOf bview.bytecode.pub).bindCompleteKeeps
    (memoryReadStage_keeps_rows bview.bytecode.pub bitsOf) pre.read fun y post₁ keep₁ => ?_
  obtain ⟨value, ⟨rs1, rs2, rd, ramRa⟩, ramPending⟩ :=
    (memoryReadStage_post_iff_rows bview.bytecode.pub bitsOf y d).mp post₁
  refine (memoryValueStage_cert bview.admitted bitsOf bview.bytecode.pub).bindCompleteKeeps
    (memoryValueStage_keeps_rows bview.bytecode.pub bitsOf) value fun z post₂ keep₂ => ?_
  have hz : z.values = valueOpenings (bitsOf d) z.aRam z.p z.r₅ bview.bytecode.pub := post₂
  rw [show z.aRam = y.openings.aRam from congrArg Prod.fst keep₂,
    show z.p = y.openings.p from congrArg Prod.snd keep₂,
    show y.openings.p = slice x.x 0 6 from congrArg Prod.fst keep₁] at hz
  have holds : ConfiguredInputHolds bview.bytecode (rv64imAdvice bview.bytecode)
      (mBytecodeInputOf x y z).1 (bitsOf d) := by
    rintro (t | ⟨⟩)
    · cases t
      case rs1Ra =>
        exact rs1.trans (configuredTrueValue_rs1Ra (native := bview.bytecode)
          (mBytecodeInputOf x y z).1 (bitsOf d) y.openings.p y.openings.γp).symm
      case rs2Ra =>
        exact rs2.trans (configuredTrueValue_rs2Ra (native := bview.bytecode)
          (mBytecodeInputOf x y z).1 (bitsOf d) y.openings.p y.openings.γp).symm
      case rdWaRead =>
        exact rd.trans (configuredTrueValue_rdWaRead (native := bview.bytecode)
          (mBytecodeInputOf x y z).1 (bitsOf d) y.openings.p y.openings.γp).symm
      case rdWaWrite =>
        exact (congrArg ValueValues.rdWa hz).trans (configuredTrueValue_rdWaWrite
          (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) (slice x.x 0 6)).symm
      case store =>
        exact (congrArg ValueValues.store hz).trans (configuredTrueValue_store
          (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) (slice x.x 0 6)).symm
      all_goals exact pre.bytecode y z _ nofun nofun
    · exact pre.bytecode y z _ nofun nofun
  refine (configuredBytecodeWithM_cert bview certificate bitsOf).bindCompleteKeeps
    (configuredBytecodeWithM_keeps bview certificate bitsOf)
    ⟨⟨holds, pre.bytecodeMirror, pre.record⟩, pre.halts⟩ fun b post₃ keep₃ => ?_
  have pending : BytecodeMirrorPending bview.admitted x.r₃ b.1.aBc (bitsOf d) := by
    have h : BytecodeMirrorPending bview.admitted b.1.input.base.r₃ b.1.aBc (bitsOf d) := post₃.2
    rw [show b.1.input = (mBytecodeInputOf x y z).1 from keep₃] at h
    exact h
  rw [show y.r₃ = x.r₃ from congrArg Prod.snd keep₁] at ramPending
  have cycles := (mCycleInputClaims_iff family (agrees d) keep₃).mpr
    ⟨pre.cycles y z b, pointers x.others b.2 d pre.others post₃.1.2, post₃.1.1, pending, ramRa,
      ramPending, congrArg ValueValues.ramRa hz, congrArg ValueValues.inc hz⟩
  refine (cycleReductionStage_cert view shape).bindComplete cycles fun c post₄ => ?_
  refine (columnOpeningStage_cert view shape oracle).bindComplete
    ((columnOpeningStage_pre view shape oracle c d).mpr post₄) fun _ _ => ?_
  refine (auxOpeningStage_cert levels aux).bindComplete
    ((auxOpeningStage_pre levels aux).symm ▸ pre.aux) fun _ _ => ?_
  exact completeAt_output ⟨rfl, trivial⟩

/-- **The RV64IM tail is sound**: from false claims before the tail, a run accepts only through a
bad challenge of one of its stages. As for RV64I (`soundAt_rv64iTail`), each claim before the
tail is carried past the `run` lines until the stage that tests it. The pointer claims are not
carried: if every tensor claim of `reduce.cycles` holds, so do the other tensor claims and the
reads at the record point (`PointerTensorsDetermine`), so a false read of `memory.bytecode`
makes a tensor claim false, which `reduce.cycles` tests. -/
theorem soundAt_rv64imTail (agrees : TableAgrees view bitsOf)
    (determine : PointerTensorsDetermine family (TensorClaimHolds view))
    (x : MTailInput bview certificate view shape levels otherCount) (d : O.Data) :
    SoundAt (rv64imTail bview certificate view shape levels otherCount family bitsOf
        oracle aux x) d
      (MTailInputHolds bview certificate view shape levels otherCount family bitsOf aux
        x d) (fun _ _ => True)
      (rv64imTailStage bview certificate view shape levels otherCount family bitsOf
        oracle aux).err := by
  rw [rv64imTail_eq_bind]
  refine (memoryReadStage_cert bview.admitted bitsOf bview.bytecode.pub).bindScopeKeeps
    (memoryReadStage_keeps_rows bview.bytecode.pub bitsOf)
    (frame := MTailClaimsAfterRead bitsOf family aux x d)
    (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩) fun y keep₁ => ?_
  refine (memoryValueStage_cert bview.admitted bitsOf bview.bytecode.pub).bindScopeKeeps
    (memoryValueStage_keeps_rows bview.bytecode.pub bitsOf)
    (frame := UntouchedReadClaimsAt bview.bytecode.pub y (bitsOf d) ∧
      MTailClaimsAfterRead bitsOf family aux x d)
    (fun h => ⟨(memoryReadStage_post_iff_rows bview.bytecode.pub bitsOf y d).mpr ⟨h.1, h.2.1⟩,
      h.2.2⟩)
    fun z keep₂ => ?_
  have hA : z.aRam = y.openings.aRam := congrArg Prod.fst keep₂
  have hp : z.p = slice x.x 0 6 :=
    (congrArg Prod.snd keep₂).trans (congrArg Prod.fst keep₁)
  refine (configuredBytecodeWithM_cert bview certificate bitsOf).bindScopeKeeps
    (configuredBytecodeWithM_keeps bview certificate bitsOf)
    (frame := (y.openings.values.ramRa = twoPartValue y.openings.aRam y.openings.r₄
        (Tables.ramRa bview.admitted.widths (fieldTable (bitsOf d))) ∧
        RamMirrorPending bview.admitted y.r₃ y.openings.aRam (bitsOf d)) ∧
      (z.values.ramRa = (valueOpenings (bitsOf d) y.openings.aRam (slice x.x 0 6) z.r₅
          bview.bytecode.pub).ramRa ∧
        z.values.inc = (valueOpenings (bitsOf d) y.openings.aRam (slice x.x 0 6) z.r₅
          bview.bytecode.pub).inc) ∧
      (∀ j, TensorClaimHolds view (x.others j) d) ∧
      (∀ y z b, MRouterCycleClaims view shape (mCycleInputOf family x y z b) d) ∧
      AuxOpeningHolds levels aux x.aux d)
    (fun ⟨⟨⟨holds, restricted, record⟩, halts⟩, ⟨ramRa, ramPending⟩, ⟨ramVal, inc⟩, others,
      router, auxHolds⟩ => ?_)
    fun b keep₃ => ?_
  · have rd := (holds (.inl .rdWaWrite)).trans (configuredTrueValue_rdWaWrite
      (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) (slice x.x 0 6))
    have st := (holds (.inl .store)).trans (configuredTrueValue_store
      (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) (slice x.x 0 6))
    refine ⟨?_, ⟨⟨(holds (.inl .rs1Ra)).trans (configuredTrueValue_rs1Ra
        (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) _ _),
      (holds (.inl .rs2Ra)).trans (configuredTrueValue_rs2Ra
        (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) _ _),
      (holds (.inl .rdWaRead)).trans (configuredTrueValue_rdWaRead
        (native := bview.bytecode) (mBytecodeInputOf x y z).1 (bitsOf d) _ _), ramRa⟩,
        ramPending⟩,
      fun _ _ s h₁ h₂ => configuredTerm_transport s h₁ h₂ (holds s), restricted, halts, record,
      others, router, auxHolds⟩
    show z.values = valueOpenings (bitsOf d) z.aRam z.p z.r₅ bview.bytecode.pub
    rw [hA, hp]
    exact congrArg₂ (fun a c => ValueValues.mk a c z.values.inc z.values.ramRa) rd st |>.trans
      (congrArg₂ (fun a c => ValueValues.mk _ _ a c) inc ramVal)
  refine (cycleReductionStage_cert view shape).bindScope
    (frame := AuxOpeningHolds levels aux x.aux d) (fun h => ?_) fun c => ?_
  · have parts := (mCycleInputClaims_iff family (agrees d) keep₃).mp h.1
    have pending := parts.bytecodeMirror
    rw [← show (mBytecodeInputOf x y z).1.base.r₃ = x.r₃ from rfl,
      ← show b.1.input = (mBytecodeInputOf x y z).1 from keep₃] at pending
    have ramMirror : RamMirrorPending bview.admitted y.r₃ y.openings.aRam (bitsOf d) := by
      rw [show y.r₃ = x.r₃ from congrArg Prod.snd keep₁]
      exact parts.ramMirror
    obtain ⟨others, reads⟩ := determine x.others b.2 d parts.family
    exact ⟨⟨⟨parts.address, reads⟩, pending⟩, ⟨parts.ramRaRead, ramMirror⟩,
      ⟨parts.ramRaVal, parts.inc⟩, others,
      fun _ _ _ => mRouterCycleClaims_transport family parts.router, h.2⟩
  refine (columnOpeningStage_cert view shape oracle).bindScope
    (frame := AuxOpeningHolds levels aux x.aux d)
    (fun h => ⟨(columnOpeningStage_pre view shape oracle c d).mp h.1, h.2⟩) fun u => ?_
  refine (auxOpeningStage_cert levels aux).bindScope (frame := True)
    (fun h => ⟨columnOpeningStage_post_true view shape oracle u d, by
      rw [← auxOpeningStage_pre levels aux]; exact h.1⟩) fun w => ?_
  exact soundAt_output fun _ => ⟨auxOpeningStage_post_true levels aux w d, trivial⟩

/-- **The certificate of the RV64IM tail**, as an oracle stage that commits nothing: from the
claims before the tail (`MTailInputHolds`) to nothing pending, with the soundness error
`rv64imTailErrBound` (in closed form `rv64imTailErrBound_eq`) and completeness error zero. Its
hypotheses: the trace view and the bit table read the same committed data (`TableAgrees`); and
the pointer claims of `reduce.cycles` hold exactly when the record reduction's reads do
(`PointerTensorsHold`, `PointerTensorsDetermine`). The two premises about the pointer claims
hold for the family that Rust builds when the table view reads the pointer layout's cells and the
batch size matches (`M.pointerFamily_holds`, `M.pointerFamily_determine`,
`M.rv64imTailOStage_cert_pointerFamily`). -/
theorem rv64imTailOStage_cert (agrees : TableAgrees view bitsOf)
    (pointers : PointerTensorsHold family (TensorClaimHolds view))
    (determine : PointerTensorsDetermine family (TensorClaimHolds view)) :
    (rv64imTailOStage bview certificate view shape levels otherCount family bitsOf oracle
      aux).Cert :=
  Stage.Cert.toOStage <| Stage.Cert.of_inputs
    (fun x d tr => by
      rw [show (rv64imTailStage bview certificate view shape levels otherCount family
          bitsOf oracle aux).script x = rv64imTail bview certificate view shape levels otherCount
          family bitsOf oracle aux x from rfl, rv64imTail_eq_bind]
      exact eval_bind_keeps
        ((memoryReadStage_cert bview.admitted bitsOf bview.bytecode.pub).keeps _ d)
        (fun _ => eval_bind_keeps
          ((memoryValueStage_cert bview.admitted bitsOf bview.bytecode.pub).keeps _ d)
          fun _ => eval_bind_keeps
            ((configuredBytecodeWithM_cert bview certificate bitsOf).keeps _ d)
            fun _ => eval_bind_keeps ((cycleReductionStage_cert view shape).keeps _ d)
              fun _ => eval_bind_keeps ((columnOpeningStage_cert view shape oracle).keeps _ d)
                fun _ => eval_bind_keeps ((auxOpeningStage_cert levels aux).keeps _ d)
                  fun _ _ => rfl) tr)
    (fun _ _ pre => completeAt_rv64imTail bitsOf family aux oracle agrees pointers pre)
    (soundAt_rv64imTail bitsOf family aux oracle agrees determine)
    fun path => ((memoryReadStage_cert bview.admitted bitsOf bview.bytecode.pub).sum_errThen_le
      ((memoryValueStage_cert bview.admitted bitsOf bview.bytecode.pub).sum_errThen_le
        ((configuredBytecodeWithM_cert bview certificate bitsOf).sum_errThen_le
          ((cycleReductionStage_cert view shape).sum_errThen_le
            ((columnOpeningStage_cert view shape oracle).sum_errThen_le
              (auxOpeningStage_cert levels aux).sum_errThenOutput_le)))) path).trans_eq
      (by simp only [rv64imTailStage, rv64imTailErrBound, add_assoc])

end BinaryJoltQed.Piop.Stages
