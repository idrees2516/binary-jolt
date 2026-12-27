import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.CycleJoinStage
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.BytecodeRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.DrawCounts
import BinaryJoltQed.Piop.Composition.Proofs.Position.Native
import BinaryJoltQed.Piop.Router.Slots.Defs.Virtual

/-!
# Exact pricing of the slot batch

The host runs the step before the cycle join at the stage `router.slots`, and the scheduled host
prices it by the ledger's rows of that stage (`FullShape.routerSlotsRows`). Rust runs the slot
batch there (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:251-264`, the call of `slots::verify_stream`). The batch draws, in order
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, then
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`):

1. the lane pair $(c_A, c_B)$ as one squeeze
   (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`);
2. the mix: the slot coefficient and, with gathers, one multiplier $\alpha$ that every gather
   takes (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, then
   `crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`);
3. one challenge per round of the 17 slot rounds, six of them hosting the gathers when gathers
   exist (`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in`).

The Lean wire of the batch is the configured epoch-1 slot batch
(`Router.Slots.Virtual.configuredProtocolSpec`). Every path of it takes these 19 draws
(`count_configuredSlots`).

## When the rows price the batch

Without a closing gather the ledger has one row for the lane pair, one for the mix and one per
round: 19 rows, and the rows price the batch exactly (`routerSlotsRows_exactlyPricedBy`).

A closing gather is the last product gather or crossing gather (`ReplayShape.gathered`). Rust's
grinding phase of that gather also covers the lane pair and the mix, which the slot batch draws
later under the same nonce (`grinding/phase.rs::PhaseGroups::gather`). The ledger therefore charges
the two draws in the gather's registration rows (`FullShape.slotRegistrationRows`), and the rows of
`router.slots` are the 17 rounds alone. The slot batch still draws 19 times, so the rows do not
price it exactly (`routerSlotsRows_exactlyPricedBy_iff`). What they price exactly is the batch after
the lane pair and the mix (`slotRoundsSpec`, `routerSlotsRows_exactlyPricedBy_rounds`).

## Main definitions

* `SlotBatchHasShape`: the step before the join is the configured slot batch.
* `slotRoundsSpec`: the slot batch with gathers after its lane pair and mix.
* `SlotRoundsHaveShape`: with a closing gather, the step at `router.slots` is those rounds.

## Main results

* `PricedByNodeCount.of_count`, `Count.nonempty_path`: a protocol with `n` draws on every path is
  priced exactly by any rows with `n` nodes, and it has a path.
* `count_configuredSlots`: the slot batch takes 19 draws on every path.
* `FullShape.length_ledgerNodes_routerSlotsRows`: the rows have 19 nodes without a closing gather
  and 17 with one.
* `routerSlotsRows_exactlyPricedBy`: without a closing gather the rows price the slot batch
  exactly; `routerSlotsRows_exactlyPricedBy_iff`: and only then.
* `routerSlotsRows_exactlyPricedBy_rounds`, `routerSlotsRows_exactlyPricedBy_of_rounds`: with a
  closing gather the rows price the batch after its lane pair and mix exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger.Full (FullShape lift)
open Router.Slots.Virtual (RoutedGather)
open VirtualOperands (ExitShape)
open Integer.Bridge (wordBits)

/-! ### Draw counts -/

/-- **A protocol with `n` draws on every path is priced exactly by any rows with `n` nodes.** A
prover message or oracle takes no row, and a challenge with two values or more takes one. -/
theorem PricedByNodeCount.of_count {p : OracleProtocolSpec} {n : ℕ} (h : Count p n) :
    PricedByNodeCount n p := by
  induction h with
  | done => exact PricedByNodeCount.done
  | message _ ih => exact PricedByNodeCount.message ih
  | oracle _ ih => exact PricedByNodeCount.oracle ih
  | challenge _ ih =>
    rw [Nat.add_comm]
    exact PricedByNodeCount.challenge (not_subsingleton _) ih

/-- **A protocol counted by `Count` has a path**: each message type is inhabited and each
challenge has a value. -/
theorem _root_.BinaryJoltQed.Piop.Composition.Count.nonempty_path {p : OracleProtocolSpec} {n : ℕ}
    (h : Count p n) :
    Nonempty (FreeM.Path p) := by
  induction h with
  | done => exact ⟨⟨⟩⟩
  | @message X _ _ _ _ ih =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨path⟩ := ih x
    exact ⟨⟨x, path⟩⟩
  | oracle _ ih =>
    obtain ⟨path⟩ := ih
    exact ⟨⟨(), path⟩⟩
  | challenge _ ih =>
    obtain ⟨path⟩ := ih
    exact ⟨⟨(), path⟩⟩

/-- Scheduled Sum-check rounds take one draw per round. -/
private theorem count_scheduled (bound : ℕ) (degrees : ℕ → ℕ) :
    ∀ rounds : ℕ, Count (Hosted.scheduledSumcheckProtocolSpec bound degrees rounds) rounds
  | 0 => Count.done
  | n + 1 => by
    have step : Count (Hosted.scheduledCodec bound (degrees n)).roundProtocolSpec 1 := by
      change Count (OracleProtocolSpec.message (Fin (degrees n) → F128) fun _ =>
        OracleProtocolSpec.challenge F128 OracleProtocolSpec.done) 1
      exact Count.message fun _ => Count.challenge Count.done
    have total := step.append (count_scheduled bound degrees n)
    rwa [Nat.add_comm 1 n] at total

/-! ### The slot batch -/

/-- **The slot batch with gathers after its lane pair and mix**: the six prefix rounds that host
the joint gather, the prover's $c_{\mathrm{native}}$ and port fields, the eleven native rounds and
the five router folds.
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
abbrev slotRoundsSpec (exit : ExitShape) : OracleProtocolSpec :=
  FreeM.append (Hosted.prefixHeadProtocolSpec Router.Slots.slotsShape
      [Router.Slots.Virtual.jointShape] wordBits) fun _ =>
    OracleProtocolSpec.message F128 fun _ =>
      OracleProtocolSpec.message (Fin exit.fieldCount → F128) fun _ =>
        FreeM.append (Hosted.prefixTailProtocolSpec Router.Slots.slotsShape
            wordBits) fun _ =>
          OracleProtocolSpec.message (Fin Router.Slots.slotsShape.valueCount → F128) fun _ =>
            OracleProtocolSpec.done

/-- **The slot batch with gathers is the lane pair, the mix, then `slotRoundsSpec`.** -/
theorem batchProtocolSpec_eq_rounds (exit : ExitShape) :
    Router.Slots.Virtual.batchProtocolSpec exit =
      OracleProtocolSpec.challenge (Fin 2 → F128)
        (FreeM.append (Batching.combineClaimsProtocolSpec Router.Slots.Virtual.Weights) fun _ =>
          FreeM.append (slotRoundsSpec exit) fun _ => OracleProtocolSpec.done) :=
  rfl

/-- The slot batch after its lane pair and mix takes one draw per round, 17 in all. -/
theorem count_slotRoundsSpec (exit : ExitShape) : Count (slotRoundsSpec exit) 17 := by
  have rounds : Count (slotRoundsSpec exit)
      (wordBits + (Router.Slots.slotsShape.rounds - wordBits + 0)) :=
    (count_scheduled _ _ _).append (Count.message fun _ => Count.message fun _ =>
      (count_scheduled _ _ _).append (Count.message fun _ => Count.done))
  exact rounds

/-- **The slot batch takes 19 draws on every path**: the lane pair, the mix and 17 rounds, with
or without gathers.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem count_configuredSlots {B : OracleBundle} (exit : ExitShape) :
    (gathers : List (RoutedGather B)) →
      Count (Router.Slots.Virtual.configuredProtocolSpec exit gathers) (2 + 17)
  | [] => count_slots.append Count.done
  | _ :: _ => by
    change Count (Router.Slots.Virtual.batchProtocolSpec exit) _
    rw [batchProtocolSpec_eq_rounds]
    exact Count.challenge
      ((Count.challenge Count.done).append ((count_slotRoundsSpec exit).append Count.done))

/-- **The step before the join is the configured slot batch.** Its wire is the epoch-1 slot
batch at some exit shape and gather list (`Router.Slots.Virtual.configuredProtocolSpec`): the
native batch without gathers, the batch with the prefix otherwise. Either way the batch draws its
own lane pair and mix.

This describes the step at `router.slots` only when no gather closes the slot inputs
(`ReplayShape.gathered` false). With a closing gather, the closing registration draws the lane
pair and the mix, and the step at `router.slots` is the 17 rounds after them
(`SlotRoundsHaveShape`, `Schedule.SlotHandoff.roundsStep`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
def SlotBatchHasShape {I : Type} {B : OracleBundle} {σ : Type}
    (d : Schedule.CycleJoinStage I B σ) : Prop :=
  ∃ (exit : ExitShape) (gathers : List (RoutedGather B)),
    d.preSpec = Router.Slots.Virtual.configuredProtocolSpec exit gathers

/-- The slot batch takes 19 draws on every path. -/
theorem SlotBatchHasShape.count {I : Type} {B : OracleBundle} {σ : Type}
    {d : Schedule.CycleJoinStage I B σ} (h : SlotBatchHasShape d) : Count d.preSpec (2 + 17) := by
  obtain ⟨exit, gathers, wire⟩ := h
  rw [wire]
  exact count_configuredSlots exit gathers

/-- **The step at `router.slots` after a closing gather has the slot rounds' wire.** Its wire is
the slot batch after its lane pair and mix, at some exit shape (`slotRoundsSpec`): the closing
registration has drawn the two, so the step draws only its 17 rounds. This is the counterpart of
`SlotBatchHasShape` at shapes with a closing gather.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def SlotRoundsHaveShape (wire : OracleProtocolSpec) : Prop :=
  ∃ exit : ExitShape, wire = slotRoundsSpec exit

/-- The step after a closing gather takes 17 draws on every path. -/
theorem SlotRoundsHaveShape.count {wire : OracleProtocolSpec} (h : SlotRoundsHaveShape wire) :
    Count wire 17 := by
  obtain ⟨exit, rfl⟩ := h
  exact count_slotRoundsSpec exit

/-! ### The rows of `router.slots` -/

/-- **The rows of `router.slots` have 19 nodes without a closing gather and 17 with one.**
Without it they draw the lane pair and the mix, one node each. The slot window has one node per
round, and the exit has none. -/
theorem FullShape.length_ledgerNodes_routerSlotsRows (full : FullShape) :
    (ledgerNodes (FullShape.routerSlotsRows full)).length =
      (if full.base.gathered then 0 else 2) + 17 := by
  have window := length_ledgerNodes_lift_sumcheck ⟨.slots, .binary, 17, 2, [],
    if full.slotPrefix then List.replicate 6 2 else [],
    if full.slotPrefix then
      [(6, .slotExit :: if full.keccak.isNone && full.bigint.isNone &&
        full.base.crossings.isEmpty then [] else [.slotMemory])]
    else []⟩
  simp only [FullShape.routerSlotsRows, Ledger.Full.lift_append, ledgerNodes_append,
    List.length_append]
  rw [window]
  cases full.base.gathered
  · simp only [Bool.false_eq_true, ↓reduceIte, Ledger.Full.lift_append, ledgerNodes_append,
      List.length_append, length_ledgerNodes_plainLinear, OfNat.ofNat_ne_zero,
      Nat.add_eq_zero_iff, one_ne_zero, false_and]
    rfl
  · rfl

section Slots

variable {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
  {d : Schedule.CycleJoinStage I B σ}

/-- **Without a closing gather the rows of `router.slots` price the slot batch exactly.** The
batch draws the lane pair, the mix and 17 rounds on every path, and the rows have one node for
each: the premise `preExact` of the host's router stages
(`Schedule.HostBatches.withJoinSteps_checkedAt`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem routerSlotsRows_exactlyPricedBy (h : SlotBatchHasShape d)
    (noClosing : full.base.gathered = false) :
    ExactlyPricedBy (FullShape.routerSlotsRows full) d.preSpec :=
  PricedByNodeCount.of_count h.count _ (by
    rw [FullShape.length_ledgerNodes_routerSlotsRows, noClosing]
    rfl)

/-- **The rows of `router.slots` price the slot batch exactly when no gather closes the slot
inputs, and only then.** With a closing gather, Rust's phase of that gather covers the lane pair
and the mix, and the ledger charges them among the registrations. The rows then have 17 nodes,
while the batch draws 19 times.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
theorem routerSlotsRows_exactlyPricedBy_iff (h : SlotBatchHasShape d) :
    ExactlyPricedBy (FullShape.routerSlotsRows full) d.preSpec ↔
      full.base.gathered = false := by
  refine ⟨fun exact => ?_, routerSlotsRows_exactlyPricedBy full h⟩
  obtain ⟨path⟩ := h.count.nonempty_path
  have count := (PricedByNodeCount.of_count h.count).length_eq path exact
  rw [FullShape.length_ledgerNodes_routerSlotsRows] at count
  cases gathered : full.base.gathered
  · rfl
  · rw [gathered] at count
    exact absurd count (by decide)

/-- **With a closing gather the rows of `router.slots` price the slot batch after its lane pair
and mix exactly.** The rows are the 17 rounds, and the batch after the two draws takes one draw
per round.
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem routerSlotsRows_exactlyPricedBy_rounds (closing : full.base.gathered = true)
    (exit : ExitShape) :
    ExactlyPricedBy (FullShape.routerSlotsRows full) (slotRoundsSpec exit) :=
  PricedByNodeCount.of_count (count_slotRoundsSpec exit) _ (by
    rw [FullShape.length_ledgerNodes_routerSlotsRows, closing]
    rfl)

/-- **With a closing gather the rows of `router.slots` price any step with the slot rounds' wire
exactly.**
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem routerSlotsRows_exactlyPricedBy_of_rounds (closing : full.base.gathered = true)
    {wire : OracleProtocolSpec} (h : SlotRoundsHaveShape wire) :
    ExactlyPricedBy (FullShape.routerSlotsRows full) wire := by
  obtain ⟨exit, rfl⟩ := h
  exact routerSlotsRows_exactlyPricedBy_rounds full closing exit

end Slots

end BinaryJoltQed.Piop.Composition.Full
