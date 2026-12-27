import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.PrefixRounds
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot

/-!
# The slot handoff whose rounds are the epoch-1 prefix

`BatchSound.ofPrefixRounds` proves the slot batch sound from a handoff whose rounds are the
epoch-1 prefix after its mix. This file builds such a handoff (`PrefixHandoff.handoff`) from the
epoch-1 router slots' routing, native input and gathers, so the rounds are the prefix by
definition. Its batch is sound at any rows that charge each of the 17 rounds two losses, from
the gathers' registered sum and the native slot claims to the batch's output language.

The routing's identity and final check (`Router.Slots.NativeRouting.SumsToClaim`,
`Router.Slots.NativeRouting.FinalValueMatches`) are facts about the routing, not about the
gathers: the slot contents (`SlotContents`) give the gathers only. So `PrefixHandoff` carries
the two facts with the routing. For the routing of the epoch-1 trace they are proved
(`placed_initial`, `placed_terminal`).

## Two kinds of shape

* With a closing gather, the rows of `router.slots` are the 17 rounds, each at two losses
  (`routerSlotsRows_errors_of_closing`).
* Without one, the rows draw the lane pair and the mix first: one row each, each at one loss,
  then the 17 rounds at two losses each (`routerSlotsRows_split_of_open`). The mix row draws
  $1 + [\text{gathers}]$ coefficients as one linear group, so it charges one loss, as Rust's
  mix draws the slot coefficient and one multiplier $\alpha$ for every gather
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify` and
  `crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`). The batch's bounds at the two
  draws are one loss each (`SlotHandoff.BatchSound`), the rows' charges.

## Main definitions

* `Schedule.SlotHandoff.PrefixHandoff`: the routing, native input, gathers and stored output
  of the epoch-1 slot batch, with the routing's two facts.
* `Schedule.SlotHandoff.PrefixHandoff.handoff`: the slot handoff whose rounds are the prefix.
* `Schedule.SlotHandoff.PrefixHandoff.Gathered`, `BatchOutputHolds`: the gathers' registered
  sum and the batch's output language at the stored output.

## Main results

* `Schedule.SlotHandoff.prefixRounds_keeps`: the prefix rounds keep the committed data.
* `nodeError_two_le_of_errors`, `Schedule.SlotHandoff.BatchSound.ofPrefixRoundsAt`: rows that
  charge each round two losses price the prefix rounds.
* `routerSlotsRows_split_of_open`: without a closing gather the rows of `router.slots` are the
  lane row and the mix row at one loss each, then the rounds at two losses each.
* `Schedule.SlotHandoff.PrefixHandoff.batchSound`, `batchSound_closing`, `batchSound_open`: the
  slot batch of the handoff is sound at the rows of `router.slots`, with or without a closing
  gather.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights RoutedGather VirtualOutput)
open Ledger.Full (FullShape)
open scoped ENNReal

open private prefix_data from BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot

/-- **Rows that charge each of 17 draws two losses charge each slot round two losses or more.** -/
theorem nodeError_two_le_of_errors {rows : List Ledger.Full.Event}
    (errors : (ledgerNodes rows).map (·.charge.error) = List.replicate 17 (Ledger.nodeError 2))
    (exit : ExitShape) (c : ChallengeNode oracleRoles (slotRoundsSpec exit)) :
    Ledger.nodeError 2 ≤ ledgerError rows (slotRoundsSpec exit) c := by
  unfold ledgerError
  rw [ite_eq_right ((count_slotRoundsSpec exit).not_subsingleton_range c), ← List.getElem?_map,
    errors, List.getElem?_replicate]
  split <;> simp

/-- **Without a closing gather the rows of `router.slots` are the lane row, the mix row and the
rounds.** The lane row and the mix row charge one loss each: each is one linear group, of the two
lane coefficients and of the $1 + [\text{gathers}]$ mix coefficients. The rounds that follow
charge two losses each.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (the coefficient), then
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` (one $\alpha$ for every gather) -/
theorem routerSlotsRows_split_of_open (full : FullShape)
    (noClosing : full.base.gathered = false) :
    ∃ rounds, FullShape.routerSlotsRows full =
        Ledger.Full.lift (Ledger.Epoch1.plainLinear .slotLanes 2 ++
          Ledger.Epoch1.plainLinear .slotMix
            (1 + (full.base.reserved.isSome || full.bigint.isSome || full.keccak.isSome).toNat)) ++
          rounds ∧
      (ledgerNodes (Ledger.Full.lift (Ledger.Epoch1.plainLinear .slotLanes 2 ++
          Ledger.Epoch1.plainLinear .slotMix
            (1 + (full.base.reserved.isSome || full.bigint.isSome ||
              full.keccak.isSome).toNat)))).map (·.charge.error) =
        [Ledger.nodeError 1, Ledger.nodeError 1] ∧
      (ledgerNodes rounds).map (·.charge.error) = List.replicate 17 (Ledger.nodeError 2) := by
  refine ⟨Ledger.Full.lift (Ledger.Epoch1.sumcheck ⟨.slots, .binary, 17, 2, [],
      if full.slotPrefix then List.replicate 6 2 else [],
      if full.slotPrefix then
        [(6, .slotExit :: if full.keccak.isNone && full.bigint.isNone &&
          full.base.crossings.isEmpty then [] else [.slotMemory])]
      else []⟩ ++ full.base.exit .slots), ?_, ?_, ?_⟩
  · simp only [FullShape.routerSlotsRows, noClosing, Bool.false_eq_true, ↓reduceIte,
      Ledger.Full.lift_append, List.append_assoc]
  · cases (full.base.reserved.isSome || full.bigint.isSome || full.keccak.isSome) <;> rfl
  · cases full.slotPrefix <;> rfl

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type} {d : CycleJoinStage I B σ}

namespace SlotHandoff

/-- **The prefix rounds keep the committed data.** They read the committed oracles and change
nothing. -/
theorem prefixRounds_keeps (routing : Router.Slots.NativeRouting ⟨d.view.logT⟩ B)
    (inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩) (exit : ExitShape)
    (gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      List (RoutedGather B))
    (toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre)
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128)
    (lanes : Fin 2 → F128) (mix : Weights) (data : B.Data)
    (tr : Generic.Transcript oracleRoles (slotRoundsSpec exit)) :
    ((prefixRounds routing inputOf exit gathersOf toPre y sigma lambdas lanes mix).eval data
      tr).2.2 = data := by
  have keeps := prefix_data (Router.Slots.slotsNative routing (inputOf y) lanes) d.view.logT
    (gathersOf y sigma lambdas) exit
    (Router.Slots.Virtual.prefixClaims (inputOf y) lanes (gathersOf y sigma lambdas)) data
    (⟨mix, tr⟩ : Generic.Transcript oracleRoles (Router.Slots.Virtual.prefixProtocolSpec exit))
  rw [eval_prefixProtocol] at keeps
  rw [prefixRounds, Choreo.eval_mapStmt]
  dsimp only
  exact keeps

variable {h : SlotHandoff d} {data : B.Data}
  {gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    List (RoutedGather B)}
  {toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    VirtualOutput ⟨d.view.logT⟩ h.exit → d.link.Pre}

/-- **The slot batch's split soundness with the epoch-1 rounds, at rows that charge each round
two losses.** `BatchSound.ofPrefixRounds` at any such rows: the prefix charges each round at most
two losses (`prefixRoundError_le`). The premises are those of `prefixRounds_tail`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def BatchSound.ofPrefixRoundsAt {rows : List Ledger.Full.Event}
    (errors : (ledgerNodes rows).map (·.charge.error) = List.replicate 17 (Ledger.nodeError 2))
    (rounds_eq : h.rounds = prefixRounds h.routing h.inputOf h.exit gathersOf toPre)
    (sums : h.routing.SumsToClaim) (terminal : h.routing.FinalValueMatches)
    {gathered : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    (registered : ∀ y sigma lambdas, Router.Slots.Virtual.RegisteredSum d.view.logT
      (gathersOf y sigma lambdas) (Router.Slots.Virtual.jointValue (gathersOf y sigma lambdas))
      data → gathered y sigma lambdas)
    {post : d.link.Pre → B.Data → Prop}
    (post_output : ∀ y sigma lambdas out data', post (toPre y sigma lambdas out) data' →
      (out, data') ∈ Router.Slots.Virtual.outputLanguage h.routing (gathersOf y sigma lambdas)
        h.exit) :
    h.BatchSound data gathered (fun y _ _ => h.NativeClaimsHold data y) post
      (ledgerError rows (slotRoundsSpec h.exit)) :=
  BatchSound.ofLaneTest (prefixRounds_tail rounds_eq sums terminal registered post_output)
    (prefixRoundError_mix h.exit) fun _ c =>
      (prefixRoundError_le h.exit _).trans (nodeError_two_le_of_errors errors h.exit c)

/-- **The epoch-1 slot batch as a handoff.** The routing, the native input at the outer output,
the gathers at the outer output and the gather draw, and how the step before the join stores the
batch's output; the lane pair and the mix that the value carries; and the routing's two facts.

* `sums`, `terminal`: the batch's identity and its final check under `routing`. They hold for
  the routing of the epoch-1 trace (`placed_initial`, `placed_terminal`); the handoff carries
  them because no other component of the full configuration fixes the routing.

`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
structure PrefixHandoff (d : CycleJoinStage I B σ) where
  /-- The exit shape of the slot batch. -/
  exit : ExitShape
  /-- The carried lane pair. -/
  lanesOf : I → σ → Fin 2 → F128
  /-- The carried mix. -/
  mixOf : I → σ → Weights
  /-- The slot batch's routing: the true lane factor values at a point. -/
  routing : Router.Slots.NativeRouting ⟨d.view.logT⟩ B
  /-- The slot batch's native input at the outer output. -/
  inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩
  /-- The gathers that the slot batch reads, at the outer output and the gather draw. -/
  gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    List (RoutedGather B)
  /-- The output of the step before the join, from the batch's output. -/
  toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre
  /-- The batch's identity under the routing. -/
  sums : routing.SumsToClaim
  /-- The batch's final check under the routing. -/
  terminal : routing.FinalValueMatches

namespace PrefixHandoff

variable (p : PrefixHandoff d)

/-- **The slot handoff whose rounds are the epoch-1 prefix after its mix.** -/
def handoff : SlotHandoff d where
  exit := p.exit
  lanesOf := p.lanesOf
  mixOf := p.mixOf
  rounds := prefixRounds p.routing p.inputOf p.exit p.gathersOf p.toPre
  rounds_keeps := prefixRounds_keeps p.routing p.inputOf p.exit p.gathersOf p.toPre
  routing := p.routing
  inputOf := p.inputOf

/-- **The gathers' registered sum** at the outer output `y` and the gather draw
$(\sigma, \lambda)$: the joint value is the sum of the joint gather polynomial over the word-bit
cube. This is the part of the batch's start that the gathers carry. After a closing gather it is
read at the draw that gather stores (`ClosingGather.drawOf`). -/
def Gathered (data : B.Data) (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128)
    (lambdas : Fin 5 → F128) : Prop :=
  Router.Slots.Virtual.RegisteredSum d.view.logT (p.gathersOf y sigma lambdas)
    (Router.Slots.Virtual.jointValue (p.gathersOf y sigma lambdas)) data

/-- **The batch's output is true at the stored output `u`**: every batch output that the step
before the join stores as `u` is in the batch's output language, at its gathers. -/
def BatchOutputHolds (u : d.link.Pre) (data : B.Data) : Prop :=
  ∀ y sigma lambdas out, p.toPre y sigma lambdas out = u →
    (out, data) ∈ Router.Slots.Virtual.outputLanguage p.routing (p.gathersOf y sigma lambdas)
      p.exit

/-- **The slot batch of the handoff is sound at rows that charge each round two losses**, from
the gathers' registered sum and the native slot claims to a true batch output. -/
def batchSound {rows : List Ledger.Full.Event}
    (errors : (ledgerNodes rows).map (·.charge.error) = List.replicate 17 (Ledger.nodeError 2))
    (data : B.Data) :
    p.handoff.BatchSound data (p.Gathered data) (fun y _ _ => p.handoff.NativeClaimsHold data y)
      p.BatchOutputHolds (ledgerError rows (slotRoundsSpec p.exit)) :=
  BatchSound.ofPrefixRoundsAt (h := p.handoff) (gathersOf := p.gathersOf) (toPre := p.toPre)
    errors rfl p.sums p.terminal (fun _ _ _ held => held)
    fun y sigma lambdas out _ held => held y sigma lambdas out rfl

/-- **With a closing gather the slot batch of the handoff is sound at the rows of
`router.slots`.** No premise remains beyond the closing gather.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def batchSound_closing (full : FullShape) (closing : full.base.gathered = true) (data : B.Data) :
    p.handoff.BatchSound data (p.Gathered data) (fun y _ _ => p.handoff.NativeClaimsHold data y)
      p.BatchOutputHolds (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec p.exit)) :=
  p.batchSound (routerSlotsRows_errors_of_closing full closing) data

/-- **Without a closing gather the slot batch of the handoff is sound at the rows of
`router.slots`.** Those rows are the lane row and the mix row, at one loss each, and then the
rows of the rounds (`routerSlotsRows_split_of_open`). The batch's bounds at the lane pair and the
mix are one loss each (`SlotHandoff.BatchSound`), and its rounds are sound at the rows of the
rounds.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem batchSound_open (full : FullShape) (noClosing : full.base.gathered = false)
    (data : B.Data) :
    ∃ rounds, FullShape.routerSlotsRows full =
        Ledger.Full.lift (Ledger.Epoch1.plainLinear .slotLanes 2 ++
          Ledger.Epoch1.plainLinear .slotMix
            (1 + (full.base.reserved.isSome || full.bigint.isSome || full.keccak.isSome).toNat)) ++
          rounds ∧
      Nonempty (p.handoff.BatchSound data (p.Gathered data)
        (fun y _ _ => p.handoff.NativeClaimsHold data y) p.BatchOutputHolds
        (ledgerError rounds (slotRoundsSpec p.exit))) := by
  obtain ⟨rounds, rowsEq, -, errors⟩ := routerSlotsRows_split_of_open full noClosing
  exact ⟨rounds, rowsEq, ⟨p.batchSound errors data⟩⟩

end PrefixHandoff

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
