import BinaryJoltQed.Piop.Stages.TailCert
import BinaryJoltQed.Piop.Stages.Tail.CommittedClaims

/-!
# The certificate of the committed RV64I tail

This file certifies the committed tail `rv64iCommittedTailStage` (`Piop/Stages/Tail/Committed.lean`)
with the error `rv64iCommittedTailStage_errBound`, under two hypotheses: the trace view and the
bit table read the same committed data (`TableAgrees`), and the static table is the honest key of
the admitted program (`StaticEncodes`). The second is what the certificates of the memory block
and of committed `memory.bytecode` need: on another table the image value and the membership
term of an honest prover need not be the claims that the statement makes.

As in the public tail (`Piop/Stages/TailCert.lean`), the Lean outputs of the memory stages keep
the points of their inputs, so that later claims can be stated at the outputs:

* the memory block outputs the bit point `p` and the cycle point `r₃` of its input, and its
  `memory.value` output holds the address point `a_ram` and the bit point `p` of its
  `memory.read` output (`memoryReadImageValueStage_kept`);
* committed `memory.bytecode` outputs its whole input record (`memoryBytecodeCommittedStage_keeps`).

The two face claims leave the memory block and committed `memory.bytecode` and stay in scope,
unread, through `reduce.cycles` and `open.columns`, until the static openings check them.
`rv64iCommittedTail_cert` is consumed by the end-to-end certificate of a committed RV64I program.

## Main definitions

* `ReadImageValueKept`: the points that the memory block passes on.
* `CommittedTailLaterClaims`: the claims before the tail that `memory.read` does not read.

## Main statements

* `memoryValueStageAt_keeps`, `memoryReadImageValueStage_kept`,
  `memoryBytecodeCommittedStage_keeps`: the memory stages pass on the points of their inputs.
* `staticOpeningsStage_cert`: the static openings are certified with error zero.
* `completeAt_rv64iCommittedTail`, `soundAt_rv64iCommittedTail`: the committed tail is complete
  and sound at each input.
* `rv64iCommittedTail_cert`: the committed tail is certified.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-268) passes the
  router outputs to each memory stage and keeps the output of `memory.image` (lines 55-60,
  returned in `Memory` at line 256) until `openings::request` reads its face claim
  (`crates/binary-jolt-verifier/src/verifier/openings.rs:282-295`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {O : OracleBundle} {In Out B : Type} {q : OracleProtocolSpec}

/-! ## Outputs that every run satisfies -/

/-- **Soundness of a `run` line whose every output satisfies `Q`**, followed by the rest of the
block: as `Stage.Cert.bindScopeKeeps`, with a fact `Q` about the output that every transcript of
`s` gives in place of a part of the input that `s` passes on. -/
private theorem bindScope_of_outputs [Choreo.HasUniformChallenges q] {s : Stage O In Out}
    (cs : s.Cert) {x : In} {d : O.Data} {Q : Out → Prop}
    (hQ : ∀ tr, Q ((s.script x).eval d tr).2.1) {pre frame : Prop}
    {k : Out → Choreo .oracle (.base O) O Unit Unit B q} {post : B → O.Data → Prop}
    {cost : ChallengeNode oracleRoles q → ℝ≥0∞} (hPre : s.Pre x d ∧ frame → pre)
    (hk : ∀ y, Q y → SoundAt (k y) d (s.Post y d ∧ frame) post cost) :
    SoundAt ((s.script x).bind k) d pre post (s.errThen cost) := by
  refine (SoundAt.bind_of_accepts (cs.soundAt_beside (fun _ => frame) x d) fun tr _ => ?_).weaken
    hPre fun _ _ h => h
  rw [cs.keeps x d tr]
  exact hk _ (hQ tr)

/-- **Completeness of a `run` line whose every output satisfies `Q`**, followed by the rest of
the block: as `Stage.Cert.bindCompleteKeeps`. -/
private theorem bindComplete_of_outputs {s : Stage O In Out} (cs : s.Cert) {x : In} {d : O.Data}
    {Q : Out → Prop} (hQ : ∀ tr, Q ((s.script x).eval d tr).2.1)
    {k : Out → Choreo .oracle (.base O) O Unit Unit B q} {post : B → O.Data → Prop}
    (pre : s.Pre x d) (hk : ∀ y, s.Post y d → Q y → CompleteAt (k y) d post) :
    CompleteAt ((s.script x).bind k) d post := by
  have honest : CompleteAt (s.script x) d fun y e => (e = d ∧ s.Post y d) ∧ Q y := by
    intro obs hobs
    obtain ⟨accept, holds⟩ := cs.completeAt pre obs hobs
    refine ⟨accept, holds, ?_⟩
    rw [honestOutput_eq_eval hobs]
    exact hQ obs.1
  exact CompleteAt.bind honest fun y _ h => by
    obtain ⟨⟨rfl, h⟩, same⟩ := h
    exact hk y h same

/-! ## The points that the memory stages pass on -/

variable {admitted : Admitted}

/-- **The points that the memory block passes on**: its `memory.read` output holds the bit point
`p` and the cycle point `r₃` of the input `x`, and its `memory.value` output holds the address
point `a_ram` and the bit point `p` of its `memory.read` output. -/
def ReadImageValueKept (x : ReadInput admitted) (w : MemoryReadImageValueOutput admitted) :
    Prop :=
  w.read.openings.p = x.p ∧ w.read.r₃ = x.r₃ ∧ w.value.aRam = w.read.openings.aRam ∧
    w.value.p = w.read.openings.p

variable (admitted) (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape)

/-- **`memory.value` passes on `a_ram` and `p`** at every initial memory: on every transcript its
output holds the address point and the bit point of the claims that `view` reads. -/
theorem memoryValueStageAt_keeps {I : Type} (view : I → ValueInput admitted × F128) :
    (memoryValueStageAt admitted bitsOf view).Keeps (fun i => ((view i).1.aRam, (view i).1.p))
      fun z => (z.aRam, z.p) :=
  Stage.Keeps.seq (drawStage_keeps _) (Batch.stage_keeps (valueBatchAt admitted bitsOf view)
    (f := fun w => ((view w.claims).1.aRam, (view w.claims).1.p)) (g := fun z => (z.aRam, z.p))
    fun _ _ _ _ _ => rfl) fun _ => rfl

/-- **A block output passes on the points** when `memory.read` passes on `p` and `r₃` and
`memory.value` passes on the `a_ram` and `p` of `memory.read`. -/
private theorem readImageValueKept_mk (x : ReadInput admitted) (y : ReadStageOutput admitted)
    (v : ImageOutput admitted.committedMeta) (z : ValueOutput admitted)
    (read : (y.openings.p, y.r₃) = (x.p, x.r₃))
    (value : (z.aRam, z.p) = (y.openings.aRam, y.openings.p)) :
    ReadImageValueKept x ⟨y, v, z⟩ :=
  ⟨congrArg Prod.fst read, congrArg Prod.snd read, congrArg Prod.fst value,
    congrArg Prod.snd value⟩

/-- **The memory block passes on its points** (`ReadImageValueKept`) on every transcript:
`memory.read` passes on `p` and `r₃` (`memoryReadStage_keeps`), and `memory.value` runs on the
value claims of `memory.read` and passes on their `a_ram` and `p` (`memoryValueStageAt_keeps`). -/
theorem memoryReadImageValueStage_kept (x : ReadInput admitted) (d : O.Data)
    (tr : OracleTranscript (memoryReadImageValueStage admitted bitsOf staticOf).spec) :
    ReadImageValueKept x (((memoryReadImageValueStage admitted bitsOf staticOf).script x).eval d
      tr).2.1 := by
  change OracleTranscript (memoryReadImageValueSpec admitted bitsOf staticOf) at tr
  change ReadImageValueKept x ((memoryReadImageValue admitted bitsOf staticOf x).eval d tr).2.1
  obtain ⟨tr₁, tr₂, tr₃, rfl⟩ : ∃ a b c,
      tr = memoryReadImageValueTranscript admitted bitsOf staticOf a b c := by
    obtain ⟨tr₁, rest, rfl⟩ : ∃ a b, tr = Generic.Transcript.append _ (fun _ => _) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
    obtain ⟨tr₂, rest, rfl⟩ : ∃ a b, rest = Generic.Transcript.append _ (fun _ => _) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ rest).symm⟩
    obtain ⟨tr₃, ⟨⟩, rfl⟩ : ∃ a b, rest = Generic.Transcript.append _ (fun _ => _) a b :=
      ⟨_, _, (Generic.Transcript.append_split _ _ rest).symm⟩
    exact ⟨tr₁, tr₂, tr₃, rfl⟩
  rw [eval_memoryReadImageValue, memoryRead_eq_script]
  exact readImageValueKept_mk admitted x _ _ _ (memoryReadStage_keeps admitted bitsOf x d tr₁)
    (memoryValueStageAt_keeps admitted bitsOf id _ _ tr₃)

/-- **Committed `memory.bytecode` passes on its input**: on every transcript its output record
`b.input` is the input it was given. The draw of `γ`, the batch and the draw of `ρ_col` pass it
on. -/
theorem memoryBytecodeCommittedStage_keeps :
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).Keeps id fun b => b.input :=
  Stage.Keeps.seq (g₁ := fun y => y.input) (f₂ := fun y => y.input)
    (Stage.Keeps.seq (drawStage_keeps _)
      ((bytecodeCommittedBatch admitted bitsOf staticOf).stageWithSide_keeps
        (bytecodeCommittedMirror admitted bitsOf staticOf) (f := fun w => w.claims)
        (g := fun y => y.input) fun _ _ _ _ _ => rfl) fun _ => rfl)
    (by rintro _ _ ⟨_, ⟨⟩⟩; rfl) fun _ => rfl

/-! ## The static openings -/

section StaticOpenings

variable {shape : StaticShape} {staticOf : O.Data → StaticTable shape}
  (staticOracle : StaticFaceOracle staticOf)

/-- **The static openings are certified** with error zero: true face claims pass both checks,
and a passed check makes its face claim true (`staticFaceCheckStage_cert`). -/
theorem staticOpeningsStage_cert : (staticOpeningsStage staticOracle).Cert := by
  have bc := staticFaceCheckStage_cert staticOracle .bytecode
  have img := staticFaceCheckStage_cert staticOracle .image
  refine Stage.Cert.of_inputs (fun c d => eval_bind_keeps (bc.keeps c.1 d)
    fun _ => eval_bind_keeps (img.keeps c.2 d) fun _ _ => rfl) (fun c d pre => ?_) (fun c d => ?_)
    (bc.sum_errThen_le img.sum_errThenOutput_le)
  · rw [staticOpenings_eq_bind]
    exact bc.bindComplete pre.1 fun _ _ => img.bindComplete pre.2 fun _ _ =>
      completeAt_output ⟨rfl, trivial⟩
  · rw [staticOpenings_eq_bind]
    exact bc.bindScope (frame := c.2.Holds staticOf d) (fun h => h) fun _ =>
      img.bindScope (frame := True) (fun h => ⟨trivial, h.1⟩) fun _ =>
        soundAt_output fun _ => ⟨trivial, trivial⟩

end StaticOpenings

/-! ## The certificate -/

variable {admitted} {bitsOf} (view : TableView admitted O) (shape : CycleBatchShape admitted)
  {staticOf} (traceOracle : TraceOracle view) (staticOracle : StaticFaceOracle staticOf)

variable {view shape} in
variable (bitsOf) in
/-- **The claims before the committed tail that `memory.read` does not read**: the terms of
`memory.bytecode` that no stage of the tail leaves, the bytecode mirror claim at `r₃`, the claimed
halt, and the claims of `reduce.cycles` that no stage of the tail leaves, as in
`CommittedTailInputHolds`. -/
def CommittedTailLaterClaims (x : TailInput view shape) (d : O.Data) : Prop :=
  (∀ y z t, t.group ≠ some .read → t.group ≠ some .value → t ≠ .kappa →
      claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) (bitsOf d) t) ∧
    BytecodeMirrorRestricted admitted x.r₃ (bitsOf d) ∧
    FinalRowHalts admitted.widths admitted.pub admitted.statement.panic ∧
    ∀ y z b, RouterCycleClaims view shape (committedCycleInputOf x y z b) d

/-- **The committed tail is complete** on the honest key: from the claims before the tail, every
honest run accepts and keeps the committed data. The input claims of committed `memory.bytecode`
are the terms of the tail input, the openings of the memory stages and the claimed halt
(`bytecodeCommittedInputHolds_iff`); those of `reduce.cycles` are the claims that the memory
stages leave (`committedCycleInputClaims_iff`); the face claims that committed `memory.bytecode`
and `memory.image` leave are those that the static openings check. -/
theorem completeAt_rv64iCommittedTail (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) {x : TailInput view shape} {d : O.Data}
    (pre : CommittedTailInputHolds view shape bitsOf x d) :
    CompleteAt (rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle x)
      d fun _ e => e = d ∧ True := by
  rw [rv64iCommittedTail_eq_bind]
  refine bindComplete_of_outputs (memoryReadImageValue_cert admitted bitsOf encodes)
    (memoryReadImageValueStage_kept admitted bitsOf staticOf (readInputOf x) d) pre.read
    fun w post₁ ⟨hp, hr₃, hA, hpv⟩ => ?_
  obtain ⟨⟨⟨rs1, rs2, rd, ramRa⟩, ramPending⟩, value, image⟩ := post₁
  have hz : w.value.values =
      valueOpenings (bitsOf d) w.read.openings.aRam (slice x.x 0 6) w.value.r₅ := by
    have h : w.value.values = valueOpenings (bitsOf d) w.value.aRam w.value.p w.value.r₅ := value
    rw [hA, hpv, hp] at h
    exact h
  have holds (t : BytecodeTerm) (hk : t ≠ .kappa) : claimedValue (bytecodeInputOf x w.read w.value)
      t = termTrueValue (bytecodeInputOf x w.read w.value) (bitsOf d) t := by
    cases t
    case rs1Ra => exact rs1.trans (termTrueValue_rs1Ra (bytecodeInputOf x w.read w.value)
      (bitsOf d) w.read.openings.p w.read.openings.γp).symm
    case rs2Ra => exact rs2.trans (termTrueValue_rs2Ra (bytecodeInputOf x w.read w.value)
      (bitsOf d) w.read.openings.p w.read.openings.γp).symm
    case rdWaRead => exact rd.trans (termTrueValue_rdWaRead (bytecodeInputOf x w.read w.value)
      (bitsOf d) w.read.openings.p w.read.openings.γp).symm
    case rdWaWrite =>
      exact (congrArg ValueValues.rdWa hz).trans
        (termTrueValue_rdWaWrite (bytecodeInputOf x w.read w.value) (bitsOf d) (slice x.x 0 6)).symm
    case store =>
      exact (congrArg ValueValues.store hz).trans
        (termTrueValue_store (bytecodeInputOf x w.read w.value) (bitsOf d) (slice x.x 0 6)).symm
    all_goals exact pre.bytecode _ _ _ nofun nofun hk
  refine (memoryBytecodeCommittedStage_cert admitted bitsOf encodes).bindCompleteKeeps
    (memoryBytecodeCommittedStage_keeps admitted bitsOf staticOf)
    ⟨(bytecodeCommittedInputHolds_iff admitted bitsOf encodes _ d).mpr ⟨holds, pre.halts⟩,
      pre.bytecodeMirror⟩ fun b post₃ keep₃ => ?_
  have pending : BytecodeMirrorPending admitted x.r₃ b.aBc (bitsOf d) := by
    have h : BytecodeMirrorPending admitted b.input.r₃ b.aBc (bitsOf d) := post₃.2.2
    rw [show b.input = bytecodeInputOf x w.read w.value from keep₃] at h
    exact h
  rw [hr₃] at ramPending
  have cycles := (committedCycleInputClaims_iff (agrees d) keep₃).mpr
    ⟨pre.cycles _ _ _, post₃.1, pending, ramRa, ramPending, congrArg ValueValues.ramRa hz,
      congrArg ValueValues.inc hz⟩
  refine (cycleReductionStage_cert view shape).bindComplete cycles fun c post₄ => ?_
  refine (columnOpeningStage_cert view shape traceOracle).bindComplete
    ((columnOpeningStage_pre view shape traceOracle c d).mpr post₄) fun _ _ => ?_
  refine (staticOpeningsStage_cert staticOracle).bindComplete ⟨post₃.2.1, image⟩ fun _ _ => ?_
  exact completeAt_output ⟨rfl, trivial⟩

/-- **The committed tail is sound** on the honest key: from false claims before the tail, a run
accepts only through a bad challenge of one of its stages. Each claim is read by the first stage
that tests it: the claims of `memory.read` by the memory block, the bytecode terms and the
claimed halt by committed `memory.bytecode`, the claims that the memory stages leave by
`reduce.cycles` (`committedCycleInputClaims_iff`), and the two face claims by the static openings.
The claims that range over the outputs of the memory stages are rebuilt from their instance at
the actual outputs (`bytecodeTerm_transport`, `committedRouterCycleClaims_transport`). -/
theorem soundAt_rv64iCommittedTail (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) (x : TailInput view shape) (d : O.Data) :
    SoundAt (rv64iCommittedTail admitted view shape bitsOf staticOf traceOracle staticOracle x) d
      (CommittedTailInputHolds view shape bitsOf x d) (fun _ _ => True)
      (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle
        staticOracle).err := by
  rw [rv64iCommittedTail_eq_bind]
  refine bindScope_of_outputs (memoryReadImageValue_cert admitted bitsOf encodes)
    (memoryReadImageValueStage_kept admitted bitsOf staticOf (readInputOf x) d)
    (frame := CommittedTailLaterClaims bitsOf x d)
    (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩) fun w ⟨hp, hr₃, hA, hpv⟩ => ?_
  refine (memoryBytecodeCommittedStage_cert admitted bitsOf encodes).bindScopeKeeps
    (memoryBytecodeCommittedStage_keeps admitted bitsOf staticOf)
    (frame := (w.read.openings.values.ramRa = twoPartValue w.read.openings.aRam w.read.openings.r₄
        (Tables.ramRa admitted.widths (fieldTable (bitsOf d))) ∧
        RamMirrorPending admitted w.read.r₃ w.read.openings.aRam (bitsOf d)) ∧
      (w.value.values.ramRa =
          (valueOpenings (bitsOf d) w.read.openings.aRam (slice x.x 0 6) w.value.r₅).ramRa ∧
        w.value.values.inc =
          (valueOpenings (bitsOf d) w.read.openings.aRam (slice x.x 0 6) w.value.r₅).inc) ∧
      w.image.opening.Holds staticOf d ∧
      ∀ y z b, RouterCycleClaims view shape (committedCycleInputOf x y z b) d)
    (fun ⟨⟨inputs, restricted⟩, ⟨ramRa, ramPending⟩, ⟨ramVal, inc⟩, image, router⟩ => ?_)
    fun b keep₃ => ?_
  · obtain ⟨holds, halts⟩ :=
      (bytecodeCommittedInputHolds_iff admitted bitsOf encodes _ d).mp inputs
    have rd := (holds .rdWaWrite nofun).trans (termTrueValue_rdWaWrite _ _ (slice x.x 0 6))
    have st := (holds .store nofun).trans (termTrueValue_store _ _ (slice x.x 0 6))
    refine ⟨⟨⟨⟨(holds .rs1Ra nofun).trans (termTrueValue_rs1Ra _ _ _ _),
      (holds .rs2Ra nofun).trans (termTrueValue_rs2Ra _ _ _ _),
      (holds .rdWaRead nofun).trans (termTrueValue_rdWaRead _ _ _ _), ramRa⟩, ramPending⟩, ?_,
      image⟩, fun _ _ t h₁ h₂ hk => bytecodeTerm_transport t h₁ h₂ (holds t hk), restricted,
      halts, router⟩
    show w.value.values = valueOpenings (bitsOf d) w.value.aRam w.value.p w.value.r₅
    rw [hA, hpv, hp]
    exact congrArg₂ (fun a c => ValueValues.mk a c w.value.values.inc w.value.values.ramRa) rd st
      |>.trans (congrArg₂ (fun a c => ValueValues.mk _ _ a c) inc ramVal)
  refine (cycleReductionStage_cert view shape).bindScope
    (frame := w.image.opening.Holds staticOf d ∧ b.opening.Holds staticOf d) (fun h => ?_)
    fun c => ?_
  · have parts := (committedCycleInputClaims_iff (agrees d) keep₃).mp h.1
    have pending := parts.bytecodeMirror
    rw [← show (bytecodeInputOf x w.read w.value).r₃ = x.r₃ from rfl,
      ← show b.input = bytecodeInputOf x w.read w.value from keep₃] at pending
    have ramMirror : RamMirrorPending admitted w.read.r₃ w.read.openings.aRam (bitsOf d) := by
      rw [hr₃]
      exact parts.ramMirror
    exact ⟨⟨parts.address, h.2.2, pending⟩, ⟨parts.ramRaRead, ramMirror⟩,
      ⟨parts.ramRaVal, parts.inc⟩, h.2.1, fun _ _ _ => committedRouterCycleClaims_transport
        parts.router⟩
  refine (columnOpeningStage_cert view shape traceOracle).bindScope
    (frame := w.image.opening.Holds staticOf d ∧ b.opening.Holds staticOf d)
    (fun h => ⟨(columnOpeningStage_pre view shape traceOracle c d).mp h.1, h.2⟩) fun u => ?_
  refine (staticOpeningsStage_cert staticOracle).bindScope (frame := True)
    (fun h => ⟨columnOpeningStage_post_true view shape traceOracle u d, h.1.2, h.1.1⟩) fun _ => ?_
  exact soundAt_output fun _ => ⟨trivial, trivial⟩

/-- **The certificate of the committed RV64I tail**, with the error bound
`rv64iCommittedTailStage_errBound`, the sum of the stage errors. It holds when the trace view and
the bit table read the same committed data (`TableAgrees`) and the static table is the honest key
of the admitted program (`StaticEncodes`), and under no other hypothesis. -/
theorem rv64iCommittedTail_cert (agrees : TableAgrees view bitsOf)
    (encodes : StaticEncodes admitted staticOf) :
    (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle staticOracle).Cert :=
  have block := memoryReadImageValue_cert admitted bitsOf encodes
  have bytecode := memoryBytecodeCommittedStage_cert admitted bitsOf encodes
  have cycles := cycleReductionStage_cert view shape
  have opening := columnOpeningStage_cert view shape traceOracle
  have statics := staticOpeningsStage_cert staticOracle
  Stage.Cert.of_inputs
    (fun x d tr => by
      rw [show (rv64iCommittedTailStage admitted view shape bitsOf staticOf traceOracle
        staticOracle).script x = rv64iCommittedTail admitted view shape bitsOf staticOf
          traceOracle staticOracle x from rfl, rv64iCommittedTail_eq_bind]
      exact eval_bind_keeps (block.keeps _ d) (fun _ => eval_bind_keeps (bytecode.keeps _ d)
        fun _ => eval_bind_keeps (cycles.keeps _ d) fun _ => eval_bind_keeps (opening.keeps _ d)
          fun _ => eval_bind_keeps (statics.keeps _ d) fun _ _ => rfl) tr)
    (fun _ _ pre => completeAt_rv64iCommittedTail view shape traceOracle staticOracle agrees
      encodes pre)
    (soundAt_rv64iCommittedTail view shape traceOracle staticOracle agrees encodes)
    fun path => (block.sum_errThen_le (bytecode.sum_errThen_le (cycles.sum_errThen_le
      (opening.sum_errThen_le statics.sum_errThenOutput_le))) path).trans_eq
        (by simp only [rv64iCommittedTailStage, add_assoc])

end BinaryJoltQed.Piop.Stages
