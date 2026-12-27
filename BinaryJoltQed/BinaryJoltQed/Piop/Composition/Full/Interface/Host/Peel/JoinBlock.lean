import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.ClosingBlock

/-!
# The host's registrations and slot step as one block, with the closing gather from the split

With a closing gather, the host's registration stages and its step at `router.slots` are
certified as one block at the slot section's rows, given the keyed closing gather
(`HostBatches.withJoinSteps_closingBlock_checkedAt`). This file supplies that gather from the
registered split, in one of three ways (`StateBatch.SplitClosing`): the last occupied crossing
family, a product registered after the certified one, or the certified product itself. Each way
is one of the closing block theorems at the ledger's rows
(`StateBatch.crossingClosingBlock_checkedAt`,
`StateBatch.laterProductClosingBlock_checkedAt`, `StateBatch.certifiedClosingBlock_checkedAt`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations and the slot batch)

## Main results

* `SlotHandoff.StateBatch.splitClosingBlock_checkedAt`: the closing block at the ledger's rows,
  for a closing gather from the split.
* `HostBatches.withJoinSteps_splitClosingBlock_checkedAt`: the host's registration stages and its
  step at `router.slots` as one block, with that gather.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive OracleComp
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape)
open Piop.Binary (BinaryView DigitPointer PortedClaims)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Router.Slots.Virtual (Weights)
open Schedule.SlotHandoff (productSigma productLambdas)
open Ledger.Full (FullShape KeccakShape)
open BinaryJoltQed.Spec (StraddleFamily)
open scoped ENNReal

namespace Schedule.SlotHandoff.StateBatch

variable {I : Type} {B : OracleBundle} {σ : Type} {d : CycleJoinStage I B σ}

/-- **A closing gather built from the registered split.** `SplitClosing … site guard head claims
gatherStart gstep` says that the closing gather is the step `gstep` at the ledger's closing phase
`(site, guard, head, claims)`, certified from `gatherStart`, and that it is one of:

* `crossing`: the last occupied crossing family `family`, three coefficients
  (`KeyedClosing.ofCrossingSplit`);
* `laterProduct`: a product `view` registered after the certified one
  (`KeyedClosing.ofLaterProductSplit`). Its claims are "if the digits `digits` encode its
  pointers, its packed claim gives its endpoint claim and membership relation", so its record
  point's bound needs no premise (`productMembership_encoded`);
* `certified`: the certified product closing its own registration
  (`KeyedClosing.ofProductSplit`).

In each case `store`, `stateOf`, `lanes_store`, `mix_store`, `key_store` and `native_const` say
how the value stores the gather's draws, and `draw` how the closing provider's draw changes the
split.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
products' and the crossing families' registrations) -/
inductive SplitClosing (q : StateBatch d σ) (keyOf : I → σ → σ) (i : I) (data : B.Data)
    (native : σ → Prop) (encoded : Prop)
    (split : d.RegisteredSplit i data encoded q.gathersOf) :
    Ledger.Epoch1.Site → Ledger.Epoch1.Guard → List Ledger.ChallengeGroup → ℕ → (σ → Prop) →
      Step I B σ → Prop
  /-- The last occupied crossing family closes the slot inputs. -/
  | crossing (family : StraddleFamily) (store : σ → (Fin (3 + 2) → F128) × Weights → σ)
      (stateOf : σ → (Fin 3 → F128) → σ)
      (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
      (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
      (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
      (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
      (errors : σ → Fin 3 → F128)
      (draw : split.ClosingDraw stateOf fun v c => dotProduct c (errors v)) :
      SplitClosing q keyOf i data native encoded split (.straddleGather family) (.phase 1) [] 3
        (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧ errors v = 0)
        (KeyedClosing.ofCrossingSplit split crossing_phaseLoss store stateOf lanes_store
          mix_store key_store native_const errors draw).step
  /-- A product registered after the certified one closes the slot inputs. -/
  | laterProduct (view : BinaryView B) (site : Ledger.Epoch1.Site) (guard : Ledger.Epoch1.Guard)
      (store : σ → (Fin (view.logRecords + 5 + 2) → F128) × Weights → σ)
      (stateOf : σ → (Fin (view.logRecords + 5) → F128) → σ)
      (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
      (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
      (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
      (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
      (rhoOf : σ → Fin view.logRecords → F128) (valuesOf : σ → Fin 4 → F128)
      (digits : DigitPointer B view.logT)
      (draw : split.ClosingDraw stateOf fun v c => view.gatherResidual (rhoOf v)
        (productSigma view c) (valuesOf v) (productLambdas view c) data) :
      SplitClosing q keyOf i data native encoded split site guard
        (Ledger.group (.point view.logRecords) 0) 5
        (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧
          (digits.Encodes data view.logRecords (view.pointer data) →
            view.PackedClaim (rhoOf v) (valuesOf v) data →
              view.EndpointClaim (rhoOf v) (valuesOf v) data ∧ view.MembershipHolds data))
        (KeyedClosing.ofLaterProductSplit split view rfl store stateOf lanes_store mix_store
          key_store native_const rhoOf valuesOf _ draw
          fun v => productMembership_encoded view digits data (rhoOf v) (valuesOf v)).step
  /-- The certified product closes its own registration. -/
  | certified (site : Ledger.Epoch1.Site) (guard : Ledger.Epoch1.Guard)
      (digits : DigitPointer B d.view.logT)
      (encodes : encoded → digits.Encodes data d.view.logRecords (d.view.pointer data))
      (store : σ → (Fin (d.view.logRecords + 5 + 2) → F128) × Weights → σ)
      (stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ)
      (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
      (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
      (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
      (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
      (draw : split.ProductDraw stateOf) :
      SplitClosing q keyOf i data native encoded split site guard
        (Ledger.group (.point d.view.logRecords) 0) 5
        (fun v => encoded → (d.view.PackedClaim (d.host.endpoint (d.outerOf i v))
          (d.host.values (d.outerOf i v)) data → d.view.EndpointClaim
            (d.host.endpoint (d.outerOf i v)) (d.host.values (d.outerOf i v)) data ∧
              d.view.MembershipHolds data))
        (KeyedClosing.ofProductSplit split digits encodes rfl store stateOf lanes_store
          mix_store key_store native_const draw).step

/-- **With a closing gather from the split, the registrations, that gather and the slot rounds
are certified as one block at the slot section's rows**, whichever provider closes
(`crossingClosingBlock_checkedAt`, `laterProductClosingBlock_checkedAt`,
`certifiedClosingBlock_checkedAt`). The premises other than `closes` are those of
`closingBlock_checkedAt`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem splitClosingBlock_checkedAt (q : StateBatch d σ) (full : FullShape) (keyOf : I → σ → σ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {native : σ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data (q.Gathered data) native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard} {head : List Ledger.ChallengeGroup} {claims : ℕ}
    (phase : FullShape.closingPhase full = some (site, guard, head, claims))
    {i : I} {encoded : Prop} {split : d.RegisteredSplit i data encoded q.gathersOf}
    {gatherStart : σ → Prop} {gstep : Step I B σ}
    (closes : q.SplitClosing keyOf i data native encoded split site guard head claims
      gatherStart gstep) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts head claims true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        ((pre.andThen gstep).andThen (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents
          i data regStart finish := by
  cases closes with
  | crossing _ store stateOf lanes_store mix_store key_store native_const errors draw =>
    exact q.crossingClosingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
      split store stateOf lanes_store mix_store key_store native_const errors draw
  | laterProduct view _ _ store stateOf lanes_store mix_store key_store native_const rhoOf
      valuesOf digits draw =>
    exact q.laterProductClosingBlock_checkedAt full keyOf pre setPre finish_post sound closing
      view phase split store stateOf lanes_store mix_store key_store native_const rhoOf valuesOf
      _ draw fun v => productMembership_encoded view digits data (rhoOf v) (valuesOf v)
  | certified _ _ digits encodes store stateOf lanes_store mix_store key_store native_const
      draw =>
    exact q.certifiedClosingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
      split digits encodes store stateOf lanes_store mix_store key_store native_const draw

end Schedule.SlotHandoff.StateBatch

open Schedule (Step HostBatches JoinSlots stageStep)

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type}

/-- **With a closing gather from the split, the host's registration stages and its step at
`router.slots` are certified as one block at the slot section's rows**, from the registrations'
start condition to a true join input and true port exit claims at the stored output. This is
`withJoinSteps_closingBlock_checkedAt` with the slot batch read at the value
(`q : StateBatch d σ`), its soundness from `reads` (`StateBatch.joinSound`), and the closing
gather `gstep` from the split (`closes`, `StateBatch.splitClosingBlock_checkedAt`).

Why each premise is there:
* `reads`: a true join input gives a true batch output (`StateBatch.JoinInputReadsBatch`,
  unproved: the full configuration leaves the join's statement abstract).
* `closing`, `phase`: a gather closes the slot inputs, at the ledger's closing phase.
* `closes`: the closing gather from the split; its native part is the native slot claims.
* `regForm`: the host's registration stages run `pre` and then the closing gather. The host's
  stages are abstract here (`HostBatches`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations and the slot batch) -/
theorem Schedule.HostBatches.withJoinSteps_splitClosingBlock_checkedAt (full : FullShape)
    (hb : HostBatches I (committedBundle s) σ)
    (d : Schedule.CycleJoinStage I (committedBundle s) σ) (r : JoinSlots d)
    (q : Schedule.SlotHandoff.StateBatch d σ) (keyOf : I → σ → σ)
    (ext : Schedule.Extensions I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (data : (committedBundle s).Data) (i : I)
    (reads : q.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after)
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard} {head : List Ledger.ChallengeGroup} {claims : ℕ}
    (phase : FullShape.closingPhase full = some (site, guard, head, claims))
    {encoded : Prop} {split : d.RegisteredSplit i data encoded q.gathersOf}
    {gatherStart : σ → Prop} {gstep : Step I (committedBundle s) σ}
    (closes : q.SplitClosing keyOf i data (q.NativeClaimsHold data) encoded split site guard
      head claims gatherStart gstep)
    (pre : Step I (committedBundle s) σ)
    (regForm : (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
          .mRegistration).andThen
        ((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .productRegistration).andThen
          (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .crossingValues)) =
      pre.andThen gstep) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts head claims true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        (((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
              .mRegistration).andThen
            ((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
                .productRegistration).andThen
              (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
                .crossingValues))).andThen
          (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .routerSlots)).CheckedAt
          full.slotEvents i data regStart
          (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
            PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) := by
  obtain ⟨preRows, rowsEq, block⟩ := q.splitClosingBlock_checkedAt full keyOf pre r.setPre
    (finish := fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
      PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data)
    (fun v u held => by
      rw [r.preOf_setPre] at held
      exact ⟨held.1, (portedExit_holds_iff admitted hlogs mirrors config sameT d.link
        sent reported reported_after (sent u) data).2 held.2⟩)
    (q.joinSound admitted hlogs mirrors config sameT sent reported reported_after data full
      closing reads) closing phase closes
  refine ⟨preRows, rowsEq, fun preChecked => ?_⟩
  rw [regForm, HostBatches.stageStep_withJoinSteps_routerSlots]
  exact block preChecked

end BinaryJoltQed.Piop.Composition.Full
