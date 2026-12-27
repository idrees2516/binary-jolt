import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.Lift
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CycleJoinStep
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinSteps
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Lifting

/-!
# Span certificates of the host's stages

Each stage certificate of the scheduled host is a certificate of one script that keeps the
committed data, at rows that price it exactly. The lift
`Schedule.Step.spanCheckedAt_ofScript_of_checkedAt` turns each into a certificate against a rest
at any span map, with the stage's own draws at the unit span. These
are the inputs of the span route to the scheduled verifier's certificate
(`Schedule.scheduled_spanChecked`) for every piece before the cycle reduction's joint draw.

## Main results

* `SlotContents.spanCheckedAt_callAt`, `Schedule.BodyPiece.spanCheckedAt_call`: a slot's call,
  and an exchange piece under its guard.
* `Schedule.Step.ofScript_spanCarriesClaim`: a script that keeps the data carries every fixed
  claim against a rest at any span map.
* `Schedule.JoinSlots.preStep_spanCheckedAt`, `joinStep_spanCheckedAt`,
  `afterStep_spanCheckedAt`: the router steps before, at and after the cycle join.
* `Schedule.CycleJoinStage.toStep_spanCheckedAt`: the router steps around the cycle join as one
  step.
* `Schedule.JoinSlots.slotStep_spanCheckedAt`: the step at `router.slots`, with or without a
  closing gather, at the span maps `Schedule.CycleJoinStage.slotSegs`.
* `Schedule.HostBatches.withJoinSteps_spanCheckedAt`: the host's three router stages at the
  ledger's rows of `router.slots`, `router.cycles` and the memory stream.
* `Schedule.HostBatches.withJoinSteps_routerPieces_spanCheckedAt`,
  `withJoinSteps_streamRestPiece_spanCheckedAt`: the same stages, and the empty image, advice
  reduction and `memory.value`, as pieces of the body, in the form that
  `Schedule.Host.scheduled_spanChecked` takes for its pieces.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Router.Slots (Checked Errors)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims BinaryView BinaryHost CycleStage DigitPointer)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (FullShape KeccakShape lift)
open Verifier.Transcript (F128)
open scoped ENNReal

open Schedule (Step HostBatches JoinSlots joinKeepsData)

namespace SlotContents

variable {H : HostObjects} {σ : Type}

/-- **A slot's certificate gives a span certificate of its call.** The premises are those of
`SlotContents.checkedAt_callAt`. The call is certified against a rest at any span map, with its
exchange at the unit span. -/
theorem spanCheckedAt_callAt (c : SlotContents H) (s : Shape) (a : Schedule.SlotAccess H c s σ)
    (p : ExchangePosition) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    {pre post : σ → Prop} (exact : ExactlyPricedBy (c.events s p) (c.callAt s a p).spec)
    (keeps : (c.callAt s a p).KeepsData)
    (cert : ∀ x, c.SlotChecked s a p r i x d (pre x)
      fun out _ => post ((c.callAt s a p).merge x out)) :
    (c.callAt s a p).step.SpanCheckedAt (c.events s p)
      [⟨(c.callAt s a p).spec, unitSpan oracleRoles (c.callAt s a p).spec⟩] (r, i) d pre post :=
  (c.callAt s a p).spanCheckedAt_step _ r i d exact keeps fun x => (cert x).2

end SlotContents

namespace Schedule

variable {R J : Type} {B : OracleBundle} {σ : Type}
  (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **The span certificate of an exchange piece, from its two cases.** When the exchange runs at
the stage, the call is certified at the slot's rows and its exchange at the unit span. When it
does not, the piece is empty, so its end condition must imply its start condition. -/
theorem BodyPiece.spanCheckedAt_call (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (a : Addon)
    (p : ExchangePosition) (st : Stage) (i : R × J) (d : B.Data) {P Q : σ → Prop}
    (on : a.callsAt facts s p st = true → (calls a p).step.SpanCheckedAt (events a p)
      [⟨(calls a p).spec, unitSpan oracleRoles (calls a p).spec⟩] i d P Q)
    (off : a.callsAt facts s p st = false → ∀ x, Q x → P x) :
    ((BodyPiece.call a p st).step calls facts s host other).SpanCheckedAt
      ((BodyPiece.call a p st).rows hostRows events facts s)
      (bif a.callsAt facts s p st then
        [⟨(calls a p).spec, unitSpan oracleRoles (calls a p).spec⟩] else []) i d P Q :=
  Step.SpanCheckedAt.when on off

variable {I : Type}

/-- **A script that keeps the data carries every fixed claim, against a rest at any span map.**
The claim `S` does not depend on the value passed between stages. If `S` holds there is nothing
to bound. If `S` fails, the script's own output test `S` never holds, so the script needs no
error of its own.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.ofScript_spanCarriesClaim {Y : Type} (p : OracleProtocolSpec)
    [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) (S : Prop)
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d) :
    (Step.ofScript p script merge).SpanCheckedAt rows [⟨p, unitSpan oracleRoles p⟩] i d
      (fun _ => S) (fun _ => S) := by
  refine Step.spanCheckedAt_ofScript p script merge rows i d exact keeps fun _ => ?_
  by_cases holds : S
  · exact Router.Slots.Checked.of_holds holds
  · exact Router.Slots.Checked.impossible fun _ h => holds h

end Schedule

section Parts

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  (r : JoinSlots d)

/-- **The step before the join, against a rest at any span map.** The premises and conditions
are those of `Schedule.JoinSlots.preStep_checkedAt`. The step's own draws take one row each.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
theorem Schedule.JoinSlots.preStep_spanCheckedAt
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows d.preSpec)
    (hPre : d.link.PreSound
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits data outerOk (ledgerError rows d.preSpec))
    (i : I) :
    r.preStep.SpanCheckedAt rows [⟨d.preSpec, unitSpan oracleRoles d.preSpec⟩] i data
      (fun v => JoinStart d.host digits data outerOk (d.outerOf i v) (d.sigmaOf i v)
        (d.lambdasOf i v))
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) :=
  Step.spanCheckedAt_ofScript_of_checkedAt d.preSpec _ r.setPre rows i data exact
    (fun v => d.link.pre_keeps (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) data)
    (r.preStep_checkedAt admitted hlogs mirrors config sameT sent reported reported_after
      digits data rows exact hPre i)

end Parts

section Join

variable {B : OracleBundle} {I σ : Type} {d : Schedule.CycleJoinStage I B σ} (r : JoinSlots d)

/-- **The join, against a rest at any span map.** The premises and conditions are those of
`Schedule.JoinSlots.joinStep_checkedAt`. The join's draws take one row each.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem Schedule.JoinSlots.joinStep_spanCheckedAt (linkError : ℝ≥0∞)
    (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (data : B.Data) (rows : List Ledger.Full.Event)
    (priced : CycleRowsPriceJoin d.stage linkError rows) (keep : d.link.Pre → Prop) (i : I) :
    r.joinStep.SpanCheckedAt rows [⟨d.stage.spec, unitSpan oracleRoles d.stage.spec⟩] i data
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧ keep (r.preOf v))
      (fun v => d.stage.OutputHolds (r.outOf v) data ∧ keep (r.preOf v)) :=
  Step.spanCheckedAt_ofScript_of_checkedAt d.stage.spec _ r.setOut rows i data priced.exact
    (fun _ => joinKeepsData d.stage data _)
    (r.joinStep_checkedAt linkError agree contract linkSound data rows priced keep i)

/-- **The step after the join, against a rest at any span map.** The premises and conditions are
those of `Schedule.JoinSlots.afterStep_checkedAt`. The step's draws take one row each.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
theorem Schedule.JoinSlots.afterStep_spanCheckedAt {C : Type} (sent : d.link.Pre → C)
    (reported : d.host.Joined → C)
    (reported_after : ∀ u out (data : B.Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (holds : C → B.Data → Prop) (data : B.Data) (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows d.afterSpec) (joined : σ → d.host.Joined)
    (joined_merge : ∀ v z, joined (d.merge v z) = z) (i : I) :
    r.afterStep.SpanCheckedAt rows [⟨d.afterSpec, unitSpan oracleRoles d.afterSpec⟩] i data
      (fun v => d.stage.OutputHolds (r.outOf v) data ∧ holds (sent (r.preOf v)) data)
      (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
        holds (reported (joined v)) data) :=
  Step.spanCheckedAt_ofScript_of_checkedAt d.afterSpec _ d.merge rows i data exact
    (fun v => d.link.after_keeps (r.preOf v) (r.outOf v) data)
    (r.afterStep_checkedAt sent reported reported_after holds data rows exact joined
      joined_merge i)

end Join

section CycleJoin

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type}

/-- **The step of a cycle join stage, against a rest at any span map.** The premises and
conditions are those of `Schedule.CycleJoinStage.toStep_checkedAt`. The router steps' draws take
one row each.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
theorem Schedule.CycleJoinStage.toStep_spanCheckedAt
    (d : Schedule.CycleJoinStage I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (preErr : Errors d.preSpec) (afterErr : Errors d.afterSpec)
    (hPre : d.link.PreSound
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits data outerOk preErr)
    (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows (d.stage.joinSpec d.preSpec d.afterSpec))
    (errors : d.stage.joinErrors linkError preErr afterErr =
      ledgerError rows (d.stage.joinSpec d.preSpec d.afterSpec))
    (joined : σ → d.host.Joined) (joined_merge : ∀ v z, joined (d.merge v z) = z) (i : I) :
    d.toStep.SpanCheckedAt rows [⟨d.stage.joinSpec d.preSpec d.afterSpec,
        unitSpan oracleRoles (d.stage.joinSpec d.preSpec d.afterSpec)⟩] i data
      (fun v => JoinStart d.host digits data outerOk (d.outerOf i v) (d.sigmaOf i v)
        (d.lambdasOf i v))
      (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (reported (joined v)) data) :=
  Step.spanCheckedAt_ofScript_of_checkedAt _ _ d.merge rows i data exact
    (fun v => d.host.join_keeps (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) data)
    (d.toStep_checkedAt admitted hlogs mirrors config sameT sent reported reported_after
      linkError agree contract linkSound digits data preErr afterErr hPre rows exact errors
      joined joined_merge i)

/-- **The span maps of the step at `router.slots`**, one per kind of shape. Without a closing
gather the step is the slot batch, whose draws take one row each. With one it is the 17 rounds
on the carried lane pair and mix, whose draws take one row each.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
def Schedule.CycleJoinStage.slotSegs (d : Schedule.CycleJoinStage I (committedBundle s) σ) :
    Option (Schedule.SlotHandoff.SlotRounds d) → List (Σ p : OracleProtocolSpec, SpanMap p)
  | none => [⟨d.preSpec, unitSpan oracleRoles d.preSpec⟩]
  | some h => [⟨slotRoundsSpec h.exit, unitSpan oracleRoles (slotRoundsSpec h.exit)⟩]

/-- **The step at `router.slots`, against a rest at any span map**, for both kinds of shape. The
premises and conditions are those of `Schedule.JoinSlots.slotStep_checkedAt`. Each kind of step
is one script that keeps the committed data, priced exactly by the rows of `router.slots`: the
slot batch without a closing gather (`routerSlotsRows_exactlyPricedBy`), its 17 rounds after one
(`routerSlotsRows_exactlyPricedBy_rounds`). So its certificate lifts to any span map, at the span
maps `Schedule.CycleJoinStage.slotSegs`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`),
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem Schedule.JoinSlots.slotStep_spanCheckedAt (full : FullShape)
    {d : Schedule.CycleJoinStage I (committedBundle s) σ} (r : JoinSlots d)
    {handoff : Option (Schedule.SlotHandoff.SlotRounds d)}
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (i : I) {start : σ → Prop}
    (slots : Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent
      reported reported_after digits data outerOk i handoff start) :
    (r.slotStep handoff).SpanCheckedAt (FullShape.routerSlotsRows full) (d.slotSegs handoff) i
      data start
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) := by
  have cert := r.slotStep_checkedAt admitted hlogs mirrors config sameT full sent reported
    reported_after digits data i slots
  cases slots with
  | «open» shape noClosing hPre =>
    exact Step.spanCheckedAt_ofScript_of_checkedAt d.preSpec _ r.setPre _ i data
      (routerSlotsRows_exactlyPricedBy full shape noClosing)
      (fun v => d.link.pre_keeps (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) data) cert
  | closing q keyOf closing sound =>
    exact Step.spanCheckedAt_ofScript_of_checkedAt (slotRoundsSpec (q.slotRounds keyOf).exit)
      (q.slotRounds keyOf).rounds r.setPre _ i data
      (routerSlotsRows_exactlyPricedBy_rounds full closing q.exit)
      (fun v => (q.slotRounds keyOf).rounds_keeps i v data) cert

/-- **The host's three router stages, each against a rest at any span map.** The premises and
conditions are those of `Schedule.HostBatches.withJoinSteps_checkedAt`, for both kinds of shape
(`Schedule.JoinSlots.SlotsSound`). Each stage's own draws take one row each: the step at
`router.slots` at the span maps `Schedule.CycleJoinStage.slotSegs`, the join at `router.cycles`
and the step after it at `memory.read`, priced by the memory stream's rows.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Schedule.HostBatches.withJoinSteps_spanCheckedAt (full : FullShape)
    (hb : HostBatches I (committedBundle s) σ)
    (d : Schedule.CycleJoinStage I (committedBundle s) σ) (r : JoinSlots d)
    (handoff : Option (Schedule.SlotHandoff.SlotRounds d))
    (ext : Schedule.Extensions I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (i : I) {start : σ → Prop}
    (slots : Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent
      reported reported_after digits data outerOk i handoff start)
    (afterExact : ExactlyPricedBy (FullShape.memoryStreamRows full) d.afterSpec)
    (shape : CycleShapeMatch d.stage full)
    (link : linkError ≤ Ledger.nodeError (Ledger.phaseLoss full.linkGroups))
    (joined : σ → d.host.Joined) (joined_merge : ∀ v z, joined (d.merge v z) = z) :
    let held := PortExitHolds admitted hlogs mirrors config sameT
    let host := hb.withJoinSteps d r handoff
    (Schedule.stageStep host ext.withJoinSteps .routerSlots).SpanCheckedAt
        (FullShape.routerSlotsRows full) (d.slotSegs handoff) i data start
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data) ∧
      (Schedule.stageStep host ext.withJoinSteps .routerCycles).SpanCheckedAt
        (lift (FullShape.routerCyclesRows full))
        [⟨d.stage.spec, unitSpan oracleRoles d.stage.spec⟩] i data
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data) ∧
      (Schedule.stageStep host ext.withJoinSteps .memoryRead).SpanCheckedAt
        (FullShape.memoryStreamRows full) [⟨d.afterSpec, unitSpan oracleRoles d.afterSpec⟩] i
        data
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
          held (reported (joined v)) data) := by
  intro held host
  rw [HostBatches.stageStep_withJoinSteps_routerSlots,
    HostBatches.stageStep_withJoinSteps_routerCycles,
    HostBatches.stageStep_withJoinSteps_memoryRead]
  exact ⟨r.slotStep_spanCheckedAt admitted hlogs mirrors config sameT full sent reported
      reported_after digits data i slots,
    r.joinStep_spanCheckedAt linkError agree contract linkSound data _
      (FullShape.routerCyclesRows_priceJoin d.stage full shape linkError link)
      (fun u => held (sent u) data) i,
    r.afterStep_spanCheckedAt sent reported reported_after held data _ afterExact joined
      joined_merge i⟩

end CycleJoin

namespace Schedule

section Pieces

variable {R J : Type} {B : OracleBundle} {σ : Type}
  (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **A stage piece of the body that runs is certified as its stage.** The piece is the stage
under its condition (`guardedStep`) at the rows chosen for the stage. When the condition holds
there, the piece is the stage itself.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem BodyPiece.stage_spanCheckedAt_of_runs (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) {st : Stage}
    (run : st.runs facts s = true) {segs : List (Σ p : OracleProtocolSpec, SpanMap p)}
    {i : R × J} {d : B.Data} {P Q : σ → Prop}
    (cert : (stageStep host other st).SpanCheckedAt (hostRows st) segs i d P Q) :
    ((BodyPiece.stage st).step calls facts s host other).SpanCheckedAt
      ((BodyPiece.stage st).rows hostRows events facts s) segs i d P Q := by
  show (Step.when (st.runs facts s) (stageStep host other st)).SpanCheckedAt (hostRows st) segs
    i d P Q
  rw [run]
  exact cert

/-- **The image, the advice reduction and `memory.value` are empty pieces of the body** for the
host with the three router steps: the step after the join runs them
(`HostBatches.stageStep_withJoinSteps_streamRest`). At the moved stage rows
(`FullShape.streamAtRead`) they have no rows, so with no segments they carry every condition.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
theorem HostBatches.withJoinSteps_streamRestPiece_spanCheckedAt (facts : DerivedFacts)
    (s : Shape) (full : FullShape) (hb : HostBatches (R × J) B σ)
    (d : CycleJoinStage (R × J) B σ) (r : JoinSlots d) (handoff : Option (SlotHandoff.SlotRounds d))
    (ext : Extensions (R × J) B σ)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p)) {st : Stage}
    (mem : st ∈ [Stage.memoryImage, .adviceReduction, .memoryValue])
    (noSegs : segs (.stage st) = []) (i : R × J) (data : B.Data) (P : σ → Prop) :
    ((BodyPiece.stage st).step calls facts s (hb.withJoinSteps d r handoff)
        ext.withJoinSteps).SpanCheckedAt
      ((BodyPiece.stage st).rows (FullShape.streamAtRead (FullShape.stageRows full)) events
        facts s) (segs (.stage st)) i data P P := by
  show (Step.when (st.runs facts s) (stageStep (hb.withJoinSteps d r handoff) ext.withJoinSteps
    st)).SpanCheckedAt (FullShape.streamAtRead (FullShape.stageRows full) st) (segs (.stage st))
    i data P P
  rw [HostBatches.stageStep_withJoinSteps_streamRest hb d r handoff ext mem,
    FullShape.streamAtRead_of_mem _ mem, noSegs]
  cases st.runs facts s <;> exact Step.SpanCheckedAt.pass fun _ h => h

end Pieces

end Schedule

section RouterPieces

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {R J σ : Type}

open Schedule (Addon AddonCall BodyPiece DerivedFacts Stage)

/-- **The host's three router stages as pieces of the body**, each against a rest at any span
map, in the form the scheduled verifier's span certificate takes for its pieces
(`Schedule.Host.scheduled_spanChecked`). The pieces are the stages `router.slots`,
`router.cycles` and `memory.read` under their conditions, at the stage rows with the memory
stream moved to `memory.read` (`FullShape.streamAtRead`). All three always run, so each piece is
its stage, and the certificates are those of
`Schedule.HostBatches.withJoinSteps_spanCheckedAt`.

Why each premise is there:
* `slotSegs`, `cycleSegs`, `readSegs`: the span maps chosen for the three pieces are the
  stages' own (`Schedule.CycleJoinStage.slotSegs` at `router.slots`).
* The rest: those of `Schedule.HostBatches.withJoinSteps_spanCheckedAt`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Schedule.HostBatches.withJoinSteps_routerPieces_spanCheckedAt (full : FullShape)
    (calls : Addon → ExchangePosition → AddonCall R J (committedBundle s) σ)
    (facts : DerivedFacts) (hb : HostBatches (R × J) (committedBundle s) σ)
    (d : Schedule.CycleJoinStage (R × J) (committedBundle s) σ) (r : JoinSlots d)
    (handoff : Option (Schedule.SlotHandoff.SlotRounds d))
    (ext : Schedule.Extensions (R × J) (committedBundle s) σ)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p))
    (slotSegs : segs (.stage .routerSlots) = d.slotSegs handoff)
    (cycleSegs : segs (.stage .routerCycles) = [⟨d.stage.spec, unitSpan oracleRoles d.stage.spec⟩])
    (readSegs : segs (.stage .memoryRead) = [⟨d.afterSpec, unitSpan oracleRoles d.afterSpec⟩])
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (i : R × J) {start : σ → Prop}
    (slots : Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent
      reported reported_after digits data outerOk i handoff start)
    (afterExact : ExactlyPricedBy (FullShape.memoryStreamRows full) d.afterSpec)
    (shape : CycleShapeMatch d.stage full)
    (link : linkError ≤ Ledger.nodeError (Ledger.phaseLoss full.linkGroups))
    (joined : σ → d.host.Joined) (joined_merge : ∀ v z, joined (d.merge v z) = z) :
    let held := PortExitHolds admitted hlogs mirrors config sameT
    let piece := fun st : Stage =>
      (BodyPiece.stage st).step calls facts s (hb.withJoinSteps d r handoff) ext.withJoinSteps
    let rows := fun st : Stage =>
      (BodyPiece.stage st).rows (FullShape.streamAtRead (FullShape.stageRows full)) events
        facts s
    (piece .routerSlots).SpanCheckedAt (rows .routerSlots) (segs (.stage .routerSlots)) i data
        start
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data) ∧
      (piece .routerCycles).SpanCheckedAt (rows .routerCycles) (segs (.stage .routerCycles)) i
        data
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data) ∧
      (piece .memoryRead).SpanCheckedAt (rows .memoryRead) (segs (.stage .memoryRead)) i data
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
          held (reported (joined v)) data) := by
  intro held piece rows
  obtain ⟨slot, cycle, read⟩ := hb.withJoinSteps_spanCheckedAt admitted hlogs mirrors config
    sameT full d r handoff ext sent reported reported_after linkError agree contract linkSound
    digits data i slots afterExact shape link joined joined_merge
  obtain ⟨slotRows, cycleRows, readRows⟩ := FullShape.streamAtRead_joinStages full
  refine ⟨BodyPiece.stage_spanCheckedAt_of_runs calls facts s _ _ _ events rfl ?_,
    BodyPiece.stage_spanCheckedAt_of_runs calls facts s _ _ _ events rfl ?_,
    BodyPiece.stage_spanCheckedAt_of_runs calls facts s _ _ _ events rfl ?_⟩
  · rw [slotRows, slotSegs]
    exact slot
  · rw [cycleRows, cycleSegs]
    exact cycle
  · rw [readRows, readSegs]
    exact read

end RouterPieces

end BinaryJoltQed.Piop.Composition.Full
