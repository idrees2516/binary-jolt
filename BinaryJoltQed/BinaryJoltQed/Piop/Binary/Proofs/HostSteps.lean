import BinaryJoltQed.Piop.Binary.Proofs.CycleResidual
import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsData

/-!
# The host's steps around the binary segment

The binary segment runs inside the verifier's other stages: the outer batch, the router steps
with the cycle join, and the `memory.bytecode` batch. This file states what the segment needs
from each of them, and proves what follows from the stages' own soundness.

* **The view's pointers.** The component's relation names the cycle of each record through
  `view.pointer`. Rust has no such column: it has only the committed digits. So the relation is
  about the cycles that the digits decode to (`BinaryView.PointerDecoded`). Every view has a
  version whose pointers are the decoded cycles (`BinaryView.decodedBy`,
  `pointerDecoded_decodedBy`). No verifier stage checks this. It fixes what the relation means.
* **The step before the join.** If the digits encode the view's pointers, a nonzero sum of the
  prior term and the gather residual leaves a false input claim of the cycle join or a false
  port exit claim
  (`BinaryHost.CycleJoin.PreSound`). The cycle join's own soundness then makes its output
  claims or the reported port exit false (`BinaryHost.CycleJoin.checked_outputs`).
* **The port exit.** The memory and increment claims that the step before the join sends
  (`BinaryHost.CycleJoin.PortExit`). The router steps report them unchanged, so their truth
  passes through the join (`BinaryHost.CycleJoin.PortExit.checked_carried`). Without ports
  there are none (`BinaryHost.CycleJoin.noPorts`).
* **The claims after the join.** The segment hands the cycle join's output claims and the
  packed claim to the openings. It checks the port exit's claims itself, inside the step after
  the join and the bytecode batch (`checked_segment_checkingPorts` in `Proofs/PortChecks.lean`).
* **The outer batch** (`BinaryHost.OuterSound`): a false zero-check claim gives a false endpoint
  claim outside a bad draw.
* **The bytecode batch** (`BinaryHost.BytecodeBatch`): the record member's batch, with its own
  soundness as a field. It meets the segment's bytecode premise
  (`BinaryHost.BytecodeBatch.checked_of_input`).

## The claims that leave the binary stage unchecked

The slot batch ends with a pending residual $c_{\mathrm{gather}}$. With ports, the bridge also
sends a memory claim $c_{\mathrm{mem}}$ and one increment claim $c_{\Delta,P}$ per provider
$P$ that writes back. The cycle join does not take $c_{\mathrm{gather}}$ itself. It takes the
trace part $c_{\mathrm{trace}} = c_{\mathrm{gather}} + c_{\mathrm{mem}} + \sum_P c_{\Delta,P}$.
So a true join input says nothing about $c_{\mathrm{gather}}$ alone. The gather residual
follows only if the memory and increment claims are true too.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`.

The binary stage checks none of these claims. Each is checked by a later stage.
* The join's output claims: the openings of the final stage.
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`.
* The packed claim at the product endpoint: the packed opening.
  `crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim`.
* The memory claim $c_{\mathrm{mem}}$: `memory.read` takes it as one more read target of the
  RAM read check.
  `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::output`,
  `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`.
* The increment claims $c_{\Delta,P}$: `reduce.ports`, in the `memory.bytecode` stream, takes
  each as the residual of its provider's family.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
  `port_prefix` call), `batch/pipeline.rs::PortBatchInputs::new`.

The reduced claims of the record reduction are not host obligations. The pushed weights, the
advice count and the high increment are the record member's input claim. The record draw and
the bytecode batch check that claim against the committed digits and words, wherever the
claims come from.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)

variable {O : OracleBundle}

/-! ## The view's pointers -/

namespace BinaryView

variable (view : BinaryView O)

/-- **The view's pointers are the decoded cycles.** If the committed digits decode to some
cycles, they encode the view's pointers, and every dead record names cycle zero.

How to read it: `Decodes` says the digits name some cycles. This property says those cycles
are `view.pointer`. Rust has only the digits, so the relation it proves is about the decoded
cycles. The segment needs this property to read the relation through `view.pointer`. -/
def PointerDecoded (digits : DigitPointer O view.logT) : Prop :=
  ∀ data, digits.Decodes data view.logRecords view.live →
    digits.Encodes data view.logRecords (view.pointer data) ∧
      ∀ record, view.live ≤ record → view.pointer data record = 0

/-- **The view whose pointers are the decoded cycles.** Where the digits decode, the pointer of
each record is the decoded cycle. Elsewhere it is the view's pointer. Every other field is
the view's. -/
def decodedBy (digits : DigitPointer O view.logT) : BinaryView O :=
  { view with
    pointer := fun data => by
      classical
      exact if h : digits.Decodes data view.logRecords view.live then Classical.choose h
        else view.pointer data }

/-- **The decoded view meets `PointerDecoded`**: its pointers are the decoded cycles. -/
theorem pointerDecoded_decodedBy (digits : DigitPointer O view.logT) :
    (view.decodedBy digits).PointerDecoded digits := by
  intro data hDecodes
  have hD : digits.Decodes data view.logRecords view.live := hDecodes
  have hPointer : (view.decodedBy digits).pointer data = Classical.choose hD := by
    dsimp only [decodedBy]
    exact dite_eq_left hD
  rw [hPointer]
  exact Classical.choose_spec hD

end BinaryView

/-! ## The router steps -/

section Join

variable {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}

/-- **The port exit of the step before the join.** After the gather residual, the bridge sends
a memory claim $c_{\mathrm{mem}}$ and one increment claim $c_{\Delta,P}$ per provider. The join
takes their sum with the gather residual. Later stages check each of them.

How to read it: `Claims` holds the sent fields. `sent` reads them off the step before the
join, and `reported` off the router steps' output. `MemoryHolds` and `IncrementsHold` say the
fields equal their true values. Their meaning is fixed by the stages that check them.
Why each field is there.
* `reported_after`: the step after the join reports the fields sent before it. So later stages
  check the same fields that entered the join.
* `MemoryHolds`: `memory.read` checks $c_{\mathrm{mem}}$ as one more RAM read target.
* `IncrementsHold`: `reduce.ports` checks each $c_{\Delta,P}$ as its family's residual.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`,
`batch/pipeline.rs::PortBatchInputs::new` -/
structure BinaryHost.CycleJoin.PortExit (link : host.CycleJoin stage) : Type 1 where
  /-- The fields sent after the gather residual: the memory claim and the increment claims. -/
  Claims : Type
  /-- The fields that the step before the join sends. -/
  sent : link.Pre → Claims
  /-- The fields, read back from the router steps' output. -/
  reported : host.Joined → Claims
  /-- The step after the join reports the fields sent before it. -/
  reported_after : ∀ u out (data : O.Data) tr,
    reported ((link.after u out).eval data tr).2.1 = sent u
  /-- The memory claim is the true value of the virtual reads, as `memory.read` checks it. -/
  MemoryHolds : Claims → O.Data → Prop
  /-- Each increment claim is the true increment of its provider, as `reduce.ports` checks it. -/
  IncrementsHold : Claims → O.Data → Prop

/-- **The port exit's claims are true**: the memory claim and every increment claim. -/
def BinaryHost.CycleJoin.PortExit.Holds {link : host.CycleJoin stage} (ports : link.PortExit)
    (claims : ports.Claims) (data : O.Data) : Prop :=
  ports.MemoryHolds claims data ∧ ports.IncrementsHold claims data

/-- **The empty port exit.** Without ported providers the bridge sends no field after the gather
residual. So there is nothing to check, and the join takes the gather residual itself.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::field_count` -/
def BinaryHost.CycleJoin.noPorts (link : host.CycleJoin stage) : link.PortExit where
  Claims := Unit
  sent _ := ()
  reported _ := ()
  reported_after _ _ _ _ := rfl
  MemoryHolds _ _ := True
  IncrementsHold _ _ := True

omit [Choreo.HasUniformChallenges preSpec] in
/-- **The join and the step after it carry any fact about the port exit's fields.** Take a
certificate of the join and the step after it. Add `holds (ports.sent u) data` to its state.
Then `holds` of the reported fields can be added to its output test, at the same error.

How to read it: if the sent fields fail `holds`, so do the reported ones (`reported_after`).
Then no accepting run passes the output test, so the bound is free. The fields are read at the
data `data` the steps start from. -/
theorem BinaryHost.CycleJoin.PortExit.checked_carried_of {link : host.CycleJoin stage}
    (ports : link.PortExit) (holds : ports.Claims → O.Data → Prop) (u : link.Pre)
    (data : O.Data) {state : Prop} {post : host.Joined → O.Data → Prop}
    {joinErr : Errors stage.spec} {afterErr : Errors afterSpec}
    (cert : Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      state post (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        joinErr fun _ => afterErr)) :
    Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      (state ∧ holds (ports.sent u) data)
      (fun z out => post z out ∧ holds (ports.reported z) data)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        joinErr fun _ => afterErr) := by
  by_cases hSent : holds (ports.sent u) data
  · exact cert.weaken (fun h => ⟨h, hSent⟩) fun _ _ h => h.1
  refine Checked.bind (mid := fun _ _ => False) (Checked.impossible fun _ h => h)
    fun out d => Checked.impossible fun tr h => hSent ?_
  rw [ports.reported_after] at h
  exact h.2

omit [Choreo.HasUniformChallenges preSpec] in
/-- **The join and the step after it carry the port exit's claims**: `checked_carried_of` at
`PortExit.Holds`. -/
theorem BinaryHost.CycleJoin.PortExit.checked_carried {link : host.CycleJoin stage}
    (ports : link.PortExit) (u : link.Pre) (data : O.Data) {state : Prop}
    {post : host.Joined → O.Data → Prop} {joinErr : Errors stage.spec}
    {afterErr : Errors afterSpec}
    (cert : Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      state post (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        joinErr fun _ => afterErr)) :
    Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      (state ∧ ports.Holds (ports.sent u) data)
      (fun z out => post z out ∧ ports.Holds (ports.reported z) data)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        joinErr fun _ => afterErr) :=
  ports.checked_carried_of ports.Holds u data cert

/-- **The step before the join carries the gather residual.** Take digits that encode the view's
pointers, with cycle zero at every dead record. Suppose the prior term plus the gather residual
is nonzero, or the outer facts `outerOk` fail. Then the step before the join accepts with a true
join input and a true port exit only after a bad draw.

How to read it: the step before the join is the slot batch and the split of its pending claim
among the providers. That pending claim is shared by all providers. Its trace part is
$c_{\mathrm{trace}} = c_{\mathrm{gather}} + c_{\mathrm{mem}} + \sum_P c_{\Delta,P}$. The memory
and increment claims belong to the shared split, not to the binary product. The binary
product's allocated contribution is its gather residual. The other providers' shares are the
prior term `host.prior`. So the premise asks the prior term plus the gather residual to vanish.
A nonzero residual alone does not break this equation: in characteristic two, a residual equal
to the prior term cancels it. For a fixed prior term, the equation fixes the gather residual.
The join's input alone does not fix it. The join's input and the port exit's claims together
do, given the prior term. The router steps report the port exit's claims
(`PortExit.reported_after`), and `memory.read` and `reduce.ports` check them inside the segment
(`checked_segment_checkingPorts`). Use `noPorts` only when no memory or increment claim
remains. Then its claims are trivially true.
Why the implication: digits that do not encode the pointers are caught elsewhere, by the
certificate (`checked_certified`) or by `PointerDecoded`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def BinaryHost.CycleJoin.PreSound (link : host.CycleJoin stage) (ports : link.PortExit)
    (digits : DigitPointer O view.logT) (data : O.Data) (outerOk : host.Outer → Prop)
    (preErr : Errors preSpec) : Prop :=
  ∀ y sigma lambdas, Checked (link.pre y sigma lambdas) data
    ((digits.Encodes data view.logRecords (view.pointer data) ∧
        (∀ record, view.live ≤ record → view.pointer data record = 0) →
        host.prior y sigma data +
          view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0) ∧
      outerOk y)
    (fun u out => stage.InputHolds (link.statement u) out ∧ ports.Holds (ports.sent u) out)
    preErr

omit [Choreo.HasUniformChallenges preSpec] in
/-- **The join and the step after it are sound.** If the join's input claims are false, the join
and the step after it accept with true join output claims only after a bad draw inside the
join. The step after the join adds no error: it reports the join's output and keeps the data.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
theorem BinaryHost.CycleJoin.checked_joinAfter (link : host.CycleJoin stage) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (u : link.Pre) (data : O.Data) (afterErr : Errors afterSpec) :
    Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      (stage.InputHolds (link.statement u) data)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        (Router.Cycles.configuredRoundError stage.admitted.logT linkError stage.phase
          stage.batch.count stage.batch.Opening) fun _ => afterErr) := by
  refine Checked.bind (mid := fun out d => stage.OutputHolds out d) ?_ fun out d => ?_
  · have sound := Router.Cycles.configured_round_by_round_sound stage.admitted ⟨O, stage.trace⟩
      stage.Stmt stage.phase stage.native stage.hosted linkError agree contract linkSound
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    exact Checked.of_sound (s := stage.join) sound id fun _ h => h
  by_cases hHolds : stage.OutputHolds out d
  · exact checked_of_true hHolds
  refine Checked.impossible fun tr h => hHolds ?_
  rwa [link.after_output, link.after_keeps] at h

/-- **The router steps make false join outputs from a failed residual equation.** Take digits
that encode the view's pointers, with cycle zero at every dead record. Suppose the prior term
plus the gather residual is nonzero, or `outerOk` fails. Then the router steps accept with true
join output claims and a true port exit only after a bad draw. The error is the join's own.

How to read it: the step before the join turns the failed equation into a false join input or a
false port exit (`PreSound`). The configured join is sound (`configured_round_by_round_sound`). The
step after the join reports the join's output and the port exit, and keeps the data
(`BinaryHost.CycleJoin`, `PortExit.checked_carried`). The port exit is read at the data `data`
the steps start from.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
theorem BinaryHost.CycleJoin.checked_outputs (link : host.CycleJoin stage) (ports : link.PortExit)
    (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (digits : DigitPointer O view.logT) (data : O.Data) {outerOk : host.Outer → Prop}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hPre : link.PreSound ports digits data outerOk preErr) (y : host.Outer)
    (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    Checked (host.join y sigma lambdas) data
      ((digits.Encodes data view.logRecords (view.pointer data) ∧
          (∀ record, view.live ≤ record → view.pointer data record = 0) →
          host.prior y sigma data +
            view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0) ∧
        outerOk y)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out ∧
        ports.Holds (ports.reported z) data)
      (stage.joinErrors linkError preErr afterErr) := by
  rw [link.join_eq]
  exact Checked.bind_of_keeps (hPre y sigma lambdas) (link.pre_keeps y sigma lambdas data)
    fun u => ports.checked_carried u data
      (link.checked_joinAfter linkError agree contract linkSound u data afterErr)

end Join

/-! ## The outer batch and the bytecode batch -/

section Batches

variable {view : BinaryView O} {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **The outer batch is sound at the zero-check point.** If the product claim at $\tau$ or the
statement's own claim `start` is false, the outer batch accepts with a true endpoint claim and
true outer facts `outerOk` only after a bad draw inside it. It keeps the data, and it carries
any proposition `keep` through its run.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost` -/
def BinaryHost.OuterSound [Choreo.HasUniformChallenges outerSpec] {drawCount : ℕ}
    (host : BinaryHost view drawCount outerSpec joinSpec bytecodeSpec) (x : host.Input)
    (data : O.Data) (start : Prop) (outerOk : host.Outer → Prop) (outerErr : Errors outerSpec) :
    Prop :=
  ∀ (keep : Prop) tau, Checked (host.outer x tau) data
    (view.ZeroCheckClaim tau data ∧ start ∧ keep)
    (fun y out => out = data ∧ view.EndpointClaim (host.endpoint y) (host.values y) data ∧
      outerOk y ∧ keep) outerErr

/-- **The `memory.bytecode` batch with the record member**, and its own soundness. Rust builds
the member in `RegisteredProduct::prepare` from the registered gathers at
$(\rho, \sigma, \lambda)$, the join's reduced claims and the record draw.

Why each field is there.
* `script`, `statement`, `bytecode_eq`: the host's bytecode step is one batch script, at a
  statement made from the segment's values.
* `keeps`: the batch keeps the oracle data.
* `report`, `report_eq`: the batch's output names the outer output and the join's output it
  was given. The batch's final claims `Done` read the carried claims through it.
* `inputLanguage`, `outputLanguage`, `err`, `sound`: the batch is round-by-round sound.
* `claim_of_input`: a true input of the batch makes the record member's claim true. For a
  batch with one member, the input language is that member's sum, so this holds.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare` call) -/
structure BinaryHost.BytecodeBatch (digits : DigitPointer O view.logT) (writes : Bool)
    (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec) :
    Type 1 where
  /-- The batch's statement. -/
  Stmt : Type
  /-- The batch as a script. -/
  script : Choreo.OracleScript Stmt O host.Output O bytecodeSpec Unit Unit
  /-- The statement made from the outer output, the gather draw, the join's output and the record
  draw. -/
  statement : host.Outer → (Fin view.logRecords → F128) → (Fin 5 → F128) → host.Joined →
    (Fin (view.recordDrawCount digits writes) → F128) → Stmt
  /-- The host's bytecode step is the batch at that statement. -/
  bytecode_eq : ∀ y sigma lambdas z draws,
    host.bytecode y sigma lambdas z draws = script (statement y sigma lambdas z draws)
  /-- The batch keeps the oracle data. -/
  keeps : ∀ s (data : O.Data) tr, ((script s).eval data tr).2.2 = data
  /-- The outer output and the join's output, read back from the batch's output. -/
  report : host.Output → host.Outer × host.Joined
  /-- The batch's output reports the outer output and the join's output it was given. -/
  report_eq : ∀ y sigma lambdas z draws (data : O.Data) tr,
    report ((script (statement y sigma lambdas z draws)).eval data tr).2.1 = (y, z)
  /-- The true input claims of the batch. -/
  inputLanguage : Set (Stmt × O.Data)
  /-- The true output claims of the batch. -/
  outputLanguage : Set (host.Output × O.Data)
  /-- The batch's error at each challenge. -/
  err : Errors bytecodeSpec
  /-- The batch is round-by-round sound. -/
  sound : (Choreo.oracleVerifier script).rbrSoundness inputLanguage outputLanguage err
  /-- A true input makes the record member's claim true. -/
  claim_of_input : ∀ y sigma lambdas z draws (data : O.Data),
    (statement y sigma lambdas z draws, data) ∈ inputLanguage →
      (view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
          (host.recordInput z) =
        cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
          (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data)

namespace BinaryHost.BytecodeBatch

variable {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}

/-- **The final claims of the bytecode batch**: its output claims are true, and the carried claims
`carried` hold for the outer output and the join's output it reports. -/
def Done (batch : host.BytecodeBatch digits writes)
    (carried : host.Outer → host.Joined → O.Data → Prop) (w : host.Output) (out : O.Data) :
    Prop :=
  (w, out) ∈ batch.outputLanguage ∧ carried (batch.report w).1 (batch.report w).2 out

/-- **The bytecode batch checks the claims that its input fixes.** Suppose a true input of the
batch makes `hosted` true. Take any claim `joined` that follows from `hosted` and the carried
claims `carried`. If the record member's claim or `joined` is false, the batch accepts with its
final claims `Done` only after a bad draw. The error is the batch's own.

How to read it: a false member claim or a false `hosted` is a false batch input
(`claim_of_input`, `hIn`), which the batch's soundness catches. False carried claims make `Done`
false outright, since the output reports the values they are about (`report_eq`). Rust hosts
more members than the record member in the batch, the port families among them, and `hosted`
names what those members check. -/
theorem checked_of_input (batch : host.BytecodeBatch digits writes)
    (carried hosted joined : host.Outer → host.Joined → O.Data → Prop)
    (hIn : ∀ y sigma lambdas z draws (data : O.Data),
      (batch.statement y sigma lambdas z draws, data) ∈ batch.inputLanguage → hosted y z data)
    (split : ∀ y z (data : O.Data), hosted y z data → carried y z data → joined y z data)
    (data : O.Data) :
    ∀ (keep : Prop) y sigma lambdas z
      (draws : Fin (view.records digits writes (host.endpoint y) sigma lambdas).drawCount → F128),
      Checked (host.bytecode y sigma lambdas z draws) data
      ((view.records digits writes (host.endpoint y) sigma lambdas).inputClaim draws
          (host.recordInput z) =
        cubeSum ((view.records digits writes (host.endpoint y) sigma lambdas).summand
          (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧
        joined y z data ∧ keep)
      (fun w out => batch.Done carried w out ∧ keep) batch.err := by
  intro keep y sigma lambdas z draws
  refine (congrArg (fun s => Checked s data _ _ batch.err)
    (batch.bytecode_eq y sigma lambdas z draws)).mpr ?_
  by_cases hCarried : carried y z data ∧ keep
  · have sound := batch.sound
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    exact Checked.of_sound (s := batch.script) sound
      (fun h => ⟨batch.claim_of_input y sigma lambdas z draws data h,
        split y z data (hIn y sigma lambdas z draws data h) hCarried.1, hCarried.2⟩)
      fun _ h => h.1.1
  refine Checked.impossible fun tr h => hCarried ⟨?_, h.2⟩
  have hDone := h.1.2
  have hReport := batch.report_eq y sigma lambdas z draws data tr
  have hKeeps := batch.keeps (batch.statement y sigma lambdas z draws) data tr
  rw [hReport, hKeeps] at hDone
  exact hDone

end BinaryHost.BytecodeBatch

end Batches

end BinaryJoltQed.Piop.Binary
