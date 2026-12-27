import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.PrefixHandoff
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedAppend

/-!
# The epoch-1 slot batch without a closing gather

When no gather closes the slot inputs, the step at `router.slots` is the whole slot batch: it
draws the lane pair, then the mix, then runs the 17 rounds
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, the lane pair;
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, the mix;
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in`, the rounds). The
rows of `router.slots` are then the lane row and the mix row, at one loss each, and the rows of the
rounds (`routerSlotsRows_split_of_open`).

This file certifies that batch from the split soundness of the epoch-1 handoff
(`SlotHandoff.BatchSound`): the lane pair is charged for a false native part, the mix for a
false state after the lane pair, and the rounds at their own rows. The certificate is
conditional: it assumes that the step before the join, which the configuration supplies as
`d.link.pre`, is this script with its wire and its draws (`PrefixHandoff.OpenShape`), the
gathers' registered sum, the handoff's laws `sums` and `terminal`, and an end condition that
implies a true batch output (`BatchOutputHolds`). No assembled host here chooses this branch:
the schedule step at `router.slots` runs whichever branch its caller selects
(`Schedule.JoinSlots.slotStep`).

The script runs the prefix rounds, so it is Rust's batch only when some gather is read: with no
gather Rust runs the native rounds instead
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`), which
`PrefixHandoff` does not model.

## Main definitions

* `laneMixSpec`, `laneMixDraw`: the lane pair and the mix as a script.
* `Schedule.SlotHandoff.PrefixHandoff.openBatch`: the two draws, then the handoff's rounds.
* `Schedule.SlotHandoff.PrefixHandoff.OpenShape`: the step before the join is `openBatch`.

## Main results

* `batchProtocolSpec_eq_laneMix`: the wire of the slot batch with gathers is the two draws
  followed by the rounds.
* `laneMixRows_price`: rows with two nodes of one loss each price the two draws.
* `Schedule.SlotHandoff.PrefixHandoff.checked_open`: with no closing gather, if the step before
  the join is `openBatch`, it is certified at the rows of `router.slots` from the gathered part
  and the native slot claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp Interaction.TwoParty.Lens
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights RoutedGather)
open Ledger.Full (FullShape)
open scoped ENNReal

/-- **The wire of the slot batch's two draws before its rounds**: the lane pair, then the mix.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` -/
abbrev laneMixSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 2 → F128)
    (OracleProtocolSpec.challenge Weights OracleProtocolSpec.done)

/-- **The lane pair and the mix as a script**: it draws both and returns them. It keeps the
committed data. -/
def laneMixDraw (B : OracleBundle) :
    Choreo .oracle (.base B) B Unit Unit ((Fin 2 → F128) × Weights) laneMixSpec :=
  .challenge _ fun lanes => .challenge Weights fun mix =>
    Choreo.done (lanes, mix) (OracleMap.id (Choreo.OracleScope.base B).bundle)

/-- The lane pair and the mix keep the committed data. -/
theorem laneMixDraw_keeps {B : OracleBundle} (data : B.Data) (tr) :
    ((laneMixDraw B).eval data tr).2.2 = data :=
  rfl

/-- Uniform sampling of every challenge of the two draws followed by the rounds. -/
@[reducible] instance laneMixRoundsUniform (exit : ExitShape) :
    Choreo.HasUniformChallenges (laneMixSpec.append fun _ => slotRoundsSpec exit) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

private theorem append_done_spec :
    (p : OracleProtocolSpec) → FreeM.append p (fun _ => OracleProtocolSpec.done) = p
  | .pure () => rfl
  | .liftBind a rest => congrArg (FreeM.liftBind a) (funext fun b => append_done_spec (rest b))

/-- **The wire of the slot batch with gathers is the lane pair, the mix and the rounds.** -/
theorem batchProtocolSpec_eq_laneMix (exit : ExitShape) :
    Router.Slots.Virtual.batchProtocolSpec exit =
      laneMixSpec.append fun _ => slotRoundsSpec exit := by
  rw [batchProtocolSpec_eq_rounds, append_done_spec]
  rfl

/-- **Rows with two nodes of one loss each price the lane pair and the mix**, each at one loss.
These are the first two rows of `router.slots` without a closing gather
(`routerSlotsRows_split_of_open`). -/
theorem laneMixRows_price {rows : List Ledger.Full.Event}
    (nodes : (ledgerNodes rows).map (·.charge.error) = [Ledger.nodeError 1, Ledger.nodeError 1]) :
    ExactlyPricedBy rows laneMixSpec ∧
      ledgerError rows laneMixSpec ⟨.inl ⟨⟩, rfl⟩ = Ledger.nodeError 1 ∧
      ∀ lanes, errChild oracleRoles (ledgerError rows laneMixSpec) lanes ⟨.inl ⟨⟩, rfl⟩ =
        Ledger.nodeError 1 := by
  have wide : ¬ Subsingleton (Fin 2 → F128) := fun single => by
    have := (subsingleton_vector_iff F128 2).mp single
    omega
  have width := drawWidth_challenge (Fin 2 → F128)
  simp only [wide, ↓reduceIte] at width
  refine ⟨PricedByNodeCount.of_count (Count.challenge (Count.challenge Count.done)) rows
      (by simpa using congrArg List.length nodes), ?_, fun lanes => ?_⟩
  · unfold ledgerError
    split
    · exact (wide ‹_›).elim
    · rw [← List.getElem?_map, nodes]
      rfl
  · unfold errChild ledgerError
    split
    · exact (wide ‹_›).elim
    · rw [← List.getElem?_map, nodes]
      change ([_, _][drawWidth oracleRoles (OraclePos.challenge _) + 0]?.getD ⊤) = _
      rw [width]
      rfl

/-- **A certificate moves along an equality of scripts with their wires and draws.** -/
theorem checked_of_script_eq {B : OracleBundle} {Y S L A : Type}
    {a b : Σ (P : OracleProtocolSpec) (_ : Choreo.HasUniformChallenges P),
      Y → S → L → Choreo .oracle (.base B) B Unit Unit A P}
    (same : a = b) (y : Y) (s : S) (l : L) {data : B.Data} {state : Prop}
    {post : A → B.Data → Prop} {rows : List Ledger.Full.Event}
    (cert : @Checked B B A b.1 b.2.1 (b.2.2 y s l) data state post (ledgerError rows b.1)) :
    @Checked B B A a.1 a.2.1 (a.2.2 y s l) data state post (ledgerError rows a.1) := by
  subst same
  exact cert

namespace Schedule.SlotHandoff.PrefixHandoff

variable {I : Type} {B : OracleBundle} {σ : Type} {d : CycleJoinStage I B σ}
  (p : PrefixHandoff d)

/-- **The epoch-1 slot batch without a closing gather**, at the outer output `y` and the gather
draw $(\sigma, \lambda)$: it draws the lane pair and the mix, then runs the handoff's rounds on
them.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def openBatch (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128)
    (lambdas : Fin 5 → F128) :
    Choreo .oracle (.base B) B Unit Unit d.link.Pre
      (laneMixSpec.append fun _ => slotRoundsSpec p.exit) :=
  (laneMixDraw B).bind fun draws => p.handoff.rounds y sigma lambdas draws.1 draws.2

/-- **The step before the join is the epoch-1 slot batch without a closing gather**: its wire,
its uniform draws and its script at every outer output and gather draw are those of
`openBatch`. This is a fact about the configuration's step before the join
(`BinaryHost.CycleJoin.pre`), which the full configuration leaves abstract.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
abbrev OpenShape : Prop :=
  (⟨d.preSpec, d.preUniform, d.link.pre⟩ : Σ (P : OracleProtocolSpec)
      (_ : Choreo.HasUniformChallenges P), d.host.Outer → (Fin d.view.logRecords → F128) →
        (Fin 5 → F128) → Choreo .oracle (.base B) B Unit Unit d.link.Pre P) =
    ⟨_, inferInstance, p.openBatch⟩

/-- Under `OpenShape` the step before the join has the wire of the slot batch with gathers. -/
theorem OpenShape.slotBatch {p : PrefixHandoff d} (shape : p.OpenShape)
    (gather : RoutedGather B) : SlotBatchHasShape d :=
  ⟨p.exit, [gather],
    (congrArg Sigma.fst shape).trans (batchProtocolSpec_eq_laneMix p.exit).symm⟩

variable {p} {data : B.Data}
  {gathered native :
    d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
  {post : d.link.Pre → B.Data → Prop}

/-- **The batch without a closing gather is certified at its rows**, from the gathered part and
the native part of its start. The lane pair errs at one loss from a false native part; from a
false gathered part no lane pair helps, since the state after the lane pair keeps it. The mix
errs at one loss from a false state after the lane pair. The rounds are certified at the rows
that follow. -/
theorem checked_openBatch {laneRows rounds : List Ledger.Full.Event}
    (nodes : (ledgerNodes laneRows).map (·.charge.error) =
      [Ledger.nodeError 1, Ledger.nodeError 1])
    (sound : p.handoff.BatchSound data gathered native post
      (ledgerError rounds (slotRoundsSpec p.exit)))
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128) :
    Checked (p.openBatch y sigma lambdas) data
      (gathered y sigma lambdas ∧ native y sigma lambdas) post
      (ledgerError (laneRows ++ rounds) (laneMixSpec.append fun _ => slotRoundsSpec p.exit)) := by
  obtain ⟨exact, rootPrice, mixPrice⟩ := laneMixRows_price nodes
  rw [← ledgerError_append _ exact]
  refine Checked.bind_of_accepts
    (mid := fun draws _ => sound.afterMix y sigma lambdas draws.1 draws.2) ?_ fun tr _ => ?_
  swap
  · rw [laneMixDraw_keeps]
    exact sound.rounds_checked y sigma lambdas _ _
  refine Checked.draw (fun lanes => sound.afterLanes y sigma lambdas lanes)
    (fun false_start => ?_) fun lanes => ?_
  · rw [rootPrice]
    by_cases held : gathered y sigma lambdas
    · exact sound.lanes_bound y sigma lambdas fun native_held =>
        false_start ⟨held, native_held⟩
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun lanes _ after =>
        held (sound.lanes_gathered y sigma lambdas lanes after)]
      exact zero_le
  · refine Checked.draw (fun mix => sound.afterMix y sigma lambdas lanes mix)
      (fun false_lanes => ?_) fun mix => ?_
    · rw [mixPrice lanes]
      exact sound.mix_bound y sigma lambdas lanes false_lanes
    · by_cases holds : sound.afterMix y sigma lambdas lanes mix
      · exact Checked.of_holds holds
      · exact Checked.impossible fun _ accepts => holds accepts

/-- **Without a closing gather, if the step before the join is `openBatch`, it is certified at
the rows of `router.slots`**, from the gathered part and the native slot claims to any end
condition `post` that implies a true batch output. This certifies the case with no closing
gather under four assumptions: the configured `d.link.pre` is `openBatch` (`shape`), the
registered sum (`registered`), the handoff's laws `sums` and `terminal` (fields of `p`), and
`output`. It says nothing about which branch an assembled host runs. The rows are the lane row
and the mix row at one loss each, then the rows of the rounds (`routerSlotsRows_split_of_open`);
the rounds are the epoch-1 prefix, sound at the rows of the rounds (`batchSound`).

Why each premise is there:
* `noClosing`: no gather closes the slot inputs, so the batch draws its own lane pair and mix.
* `shape`: the step before the join, which the configuration supplies, is the lane pair, the
  mix and the handoff's rounds (`OpenShape`).
* `registered`: the gathers' registered sum gives the gathered part.
* `output`: the end condition implies a true batch output (`BatchOutputHolds`) at every stored
  output and data, so `post` must be at least as strong as `BatchOutputHolds`. The choice
  `post = True` meets `output` only when every stored output and data, including a wrong
  terminal claim, is in the batch's output language. The handoff's laws `sums` and `terminal`
  (the batch's identity and final check under its routing) make that output language sound.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem checked_open (full : FullShape) (noClosing : full.base.gathered = false)
    (shape : p.OpenShape) (registered : ∀ y sigma lambdas, p.Gathered data y sigma lambdas →
      gathered y sigma lambdas)
    (output : ∀ u data', post u data' → p.BatchOutputHolds u data')
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128) :
    Checked (d.link.pre y sigma lambdas) data
      (gathered y sigma lambdas ∧ p.handoff.NativeClaimsHold data y) post
      (ledgerError (FullShape.routerSlotsRows full) d.preSpec) := by
  obtain ⟨rounds, rowsEq, nodes, errors⟩ := routerSlotsRows_split_of_open full noClosing
  rw [rowsEq]
  exact checked_of_script_eq shape y sigma lambdas
    (checked_openBatch nodes (BatchSound.ofPrefixRoundsAt (h := p.handoff)
      (gathersOf := p.gathersOf) (toPre := p.toPre) errors rfl p.sums p.terminal registered
      fun y sigma lambdas out data' held => output _ data' held y sigma lambdas out rfl)
      y sigma lambdas)

end Schedule.SlotHandoff.PrefixHandoff

end BinaryJoltQed.Piop.Composition.Full
