import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.BytecodePorts
import BinaryJoltQed.Piop.Binary.Proofs.RecordMember

/-!
# The scheduled bytecode batch as the port reduction has the scheduled output

`portBatchScript` runs `memory.bytecode` as the port reduction over the add-ons' claims. This
file makes it the bytecode step of a binary host, as a `BinaryHost.BytecodeBatch`. It then
builds the `ScheduledBytecodeOutput` of that batch. The record member's draws are the batch's
own: the gather draw and the record draw of the statement that the output reports.

Three facts about the script are premises, gathered in `PortBatchLaws`: it keeps the oracle
data, it reports its statement, and it is round-by-round sound. The port reduction's own
theorems prove the third from a certificate for the port draw (`portProtocol_checked`,
`Checked.sound`). The first two follow from the script's evaluation.

## Main definitions

* `hostWithBytecode`: a host with another bytecode step.
* `PortBatchLaws`: the facts the script must satisfy.
* `portBytecodeBatch`: the script as a `BinaryHost.BytecodeBatch`.
* `portBatchScheduled`: its `ScheduledBytecodeOutput`.

## Main results

* `recordClaim_of_input`: a true input makes the record member's claim true.
* `addonsBefore_split`: the record member's add-on sits at its place in Rust's order.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost RecordReduction)
open BinaryJoltQed.Piop.Hosted (NativeShape MemberShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim claimShapes)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract portShapes portClaims drawOf)
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}

/-- **A host with another bytecode step.** Every step before `memory.bytecode` stays. The
bytecode step is `bytecode`, with output type `Output` and protocol spec `bytecodeSpec`.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare` call) -/
def hostWithBytecode {drawCount : ℕ}
    (host : BinaryHost view drawCount outerSpec joinSpec spec) (Output : Type)
    (bytecodeSpec : OracleProtocolSpec)
    (bytecode : host.Outer → (Fin view.logRecords → F128) → (Fin 5 → F128) → host.Joined →
      (Fin drawCount → F128) → Choreo .oracle (.base O) O Unit Unit Output bytecodeSpec) :
    BinaryHost view drawCount outerSpec joinSpec bytecodeSpec where
  Input := host.Input
  Outer := host.Outer
  Joined := host.Joined
  Output := Output
  outer := host.outer
  endpoint := host.endpoint
  values := host.values
  prior := host.prior
  join := host.join
  bitPoint := host.bitPoint
  cyclePoint := host.cyclePoint
  writePoint := host.writePoint
  recordInput := host.recordInput
  bytecode := bytecode
  outer_keeps := host.outer_keeps
  join_keeps := host.join_keeps

/-- **Two lists that meet at a middle entry.** Entry `n` of `L` is `x` when `L` is
`l ++ x :: m` and `n` is the length of `l`. -/
theorem getElem_middle {α : Type _} {L l m : List α} {x : α} (hL : L = l ++ x :: m) {n : ℕ}
    (hn : n = l.length) (lt : n < L.length) : L[n]'lt = x := by
  subst hL hn
  simp

/-- **The add-ons before an add-on in Rust's order.** -/
def addonsBefore (a : Addon) : List Addon :=
  bytecodeAddons.takeWhile (· != a)

/-- **The add-ons after an add-on in Rust's order.** -/
def addonsAfter (a : Addon) : List Addon :=
  (bytecodeAddons.dropWhile (· != a)).tail

/-- **A binary product add-on sits between the add-ons before and after it.** -/
theorem addonsBefore_split {a : Addon} (binary : a = .zbc ∨ a = .xgf128) :
    bytecodeAddons = addonsBefore a ++ a :: addonsAfter a := by
  rcases binary with h | h <;> subst h <;> decide

section Batch

variable {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  {r : RecordSlot (O := O) cfg (BytecodeStatement host)}
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **The host whose bytecode step is the scheduled port batch.** The step runs
`portBatchScript` at the statement of the values it is given. -/
abbrev portHost :
    BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec
      (portBatchSpec A contracts ids (shape := shape)) :=
  hostWithBytecode host (PortBatchOutput A contracts ids (shape := shape)) _
    fun y sigma lambdas z draws =>
      portBatchScript A contracts ids native nativeTargets ⟨y, sigma, lambdas, z, draws⟩

/-- **What the scheduled port batch must satisfy to be a bytecode batch.**

Why each field is there.
* `keeps`: the batch returns the oracle data it starts from. Each part of the port reduction
  keeps it: the draw outputs `oracles data`, and so does the host.
* `reports`: the batch outputs the statement it was given. The script's last line outputs it.
* `sound`: the batch is round-by-round sound from its true inputs to its true outputs. The port
  reduction proves this from a certificate for the port draw (`portProtocol_checked`), and
  `Checked.sound` turns the certificates into round-by-round soundness. The cast to fixed shapes
  changes no move. The certificate needs the families' degree bounds (`LawfulDraws`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
structure PortBatchLaws
    (err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))) : Prop where
  /-- The batch keeps the oracle data. -/
  keeps : ∀ st (data : O.Data) tr,
    ((portBatchScript A contracts ids native nativeTargets st).eval data tr).2.2 = data
  /-- The batch outputs its statement. -/
  reports : ∀ st (data : O.Data) tr,
    ((portBatchScript A contracts ids native nativeTargets st).eval data tr).2.1.1 = st
  /-- The batch is round-by-round sound. -/
  sound :
    (Choreo.oracleVerifier (portBatchScript A contracts ids native nativeTargets)).rbrSoundness
      (portBatchInput A contracts ids native nativeTargets) (portBatchOutput A contracts ids native)
      err

/-- The claims of the record slot's add-on: the record member between `before` and `after`. -/
theorem memberOf_product (hr : A.record = some r) (st : BytecodeStatement host) :
    A.memberOf st r.product = r.before st ++ st.recordClaim :: r.after st := by
  rw [AddonClaims.memberOf, hr]
  exact ite_eq_left rfl

/-- **The record member is among the earlier claims.** -/
theorem recordClaim_mem_preceding (hr : A.record = some r) (st : BytecodeStatement host) :
    st.recordClaim ∈ A.preceding st := by
  refine List.mem_flatMap.mpr ⟨r.product, ?_, ?_⟩
  · rcases r.binary with h | h <;> rw [h] <;> decide
  · rw [memberOf_product A hr]
    exact List.mem_append_right _ List.mem_cons_self

/-- **A true input makes the record member's claim true.** The record member is one of the
hosted claims, and a true input makes every hosted claim's target its sum over the cube. -/
theorem recordClaim_of_input (hr : A.record = some r) (st : BytecodeStatement host)
    (data : O.Data)
    (h : (st, data) ∈ portBatchInput A contracts ids native nativeTargets) :
    st.records.inputClaim st.draws (host.recordInput st.joined) =
      Hosted.cubeSum (st.records.summand (host.bitPoint st.joined) (host.cyclePoint st.joined)
        (host.writePoint st.joined) st.draws data) := by
  have holds := h.2 (fun _ => 0) st.recordClaim
    (List.mem_append_left _ (recordClaim_mem_preceding A hr st))
  exact holds.trans
    (congrArg Hosted.cubeSum (BinaryJoltQed.Piop.Binary.RecordReduction.member_summand ..))

/-- **The scheduled port batch as a bytecode batch.** Its statement is the values the segment
hands it. Its output reports the outer output and the join's output of that statement.

Why the premise `hr` is there: a bytecode batch of the binary host checks the record
reduction's input claim, so the batch must host the record member. -/
def portBytecodeBatch (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) :
    (portHost A contracts ids native nativeTargets).BytecodeBatch digits writes where
  Stmt := BytecodeStatement host
  script := portBatchScript A contracts ids native nativeTargets
  statement y sigma lambdas z draws := ⟨y, sigma, lambdas, z, draws⟩
  bytecode_eq _ _ _ _ _ := rfl
  keeps := laws.keeps
  report w := (w.1.outer, w.1.joined)
  report_eq y sigma lambdas z draws data tr :=
    congrArg (fun st : BytecodeStatement host => (st.outer, st.joined))
      (laws.reports ⟨y, sigma, lambdas, z, draws⟩ data tr)
  inputLanguage := portBatchInput A contracts ids native nativeTargets
  outputLanguage := portBatchOutput A contracts ids native
  err := err
  sound := laws.sound
  claim_of_input y sigma lambdas z draws data h :=
    recordClaim_of_input A contracts ids native nativeTargets hr ⟨y, sigma, lambdas, z, draws⟩
      data h

/-- The record shape at its position among the shapes of the record slot's add-on. -/
theorem addonShapes_product (hr : A.record = some r) :
    A.addonShapes r.product =
      r.beforeShapes ++ recordShape view digits writes :: r.afterShapes := by
  rw [AddonClaims.addonShapes, hr]
  exact ite_eq_left rfl

/-- The claims before the record member are as many as their shapes. -/
theorem before_length (st : BytecodeStatement host) :
    r.beforeShapes.length = (r.before st).length := by
  rw [← r.before_shapes st, claimShapes, List.length_map]

/-- **The scheduled output of the port batch.** The batch hosts the native claims, every
add-on's claims in Rust's order, then the port claims. The record member is claim
`beforeShapes.length` of `product`. Its gather draw and record draw are those of the statement
that the output reports.

`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the members in field order) -/
def portBatchScheduled (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) :
    ScheduledBytecodeOutput cfg (portBytecodeBatch A contracts ids native nativeTargets hr laws)
      (fun w => w.1.sigma) (fun w => w.1.lambdas) (fun w => w.1.draws) where
  shape := shape
  native w := native w.1
  addonShapes := A.addonShapes
  portShapes := portShapes contracts ids
  memberOf w := A.memberOf w.1
  ports w := portFamilyClaims A contracts ids w.1 w.2.1.draws
  off w a h := by
    show A.memberOf w.1 a = []
    rw [AddonClaims.memberOf, hr]
    by_cases ha : a = r.product
    · subst ha
      rw [r.product_on] at h
      exact absurd h (by decide)
    · exact (ite_eq_right ha).trans (A.off w.1 a h)
  memberOf_shapes w := A.memberOf_shapes w.1
  ports_shapes w := portFamilyClaims_shapes A contracts ids w.1 w.2.1.draws
  hosted w := w.2.2
  language_eq _ _ := Iff.rfl
  product := r.product
  binary := r.binary
  before := addonsBefore r.product
  after := addonsAfter r.product
  split := addonsBefore_split r.binary
  slot := r.beforeShapes.length
  slot_lt := by
    rw [addonShapes_product A hr, List.length_append, List.length_cons]
    omega
  window_eq := by
    rw [getElem_middle (addonShapes_product A hr) rfl]
    rfl
  record_claim w := by
    have lt : r.beforeShapes.length < (A.memberOf w.1 r.product).length := by
      rw [memberOf_product A hr, List.length_append, List.length_cons, ← before_length w.1]
      omega
    exact ⟨lt, w.1.recordClaim.target,
      getElem_middle (memberOf_product A hr w.1) (before_length w.1) lt⟩

end Batch

end BinaryJoltQed.Piop.Composition.Full.Schedule
