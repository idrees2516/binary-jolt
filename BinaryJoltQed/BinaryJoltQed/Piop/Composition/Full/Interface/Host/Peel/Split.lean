import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinSteps

/-!
# The registered gathers split in the order of the transcript

The slot batch tests one sum, the residuals of every registered gather under one shared $\alpha$
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`). For a binary product
$P$, the transcript orders the other providers around $P$'s coefficients $\lambda$:

* before $\lambda$: Xbigint's registration and Xkeccak's native stream and RAM registration,
  before the outer stage
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:153-181`); then
  M's coverage and the binary products registered before $P$
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:204-217`);
* after $\lambda$: the binary products registered after $P$
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`), then
  the crossing families, load then store
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:228-247`).

The gathers' list in Rust is in another order: M's, the products', Xbigint's, Xkeccak's, the
crossings' (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:206-245`). Only the sum matters, so the split states the sum: at the state after registration, the
residual sum of the registered gathers is the residual through $P$ (the prior term plus $P$'s gather
residual) plus the residuals of the later gathers (`RegisteredSplit`). The prior term is the
residual of the earlier gathers only (`RegisteredSplit.ofPerm`).

* With no later gather, the registered sum gives the join's gathered part
  (`RegisteredSplit.joinGathered_of_nil`).
* With later providers, their peel steps compose: from "the residual through $P$ is zero" to
  "the residual sum of the registered gathers is zero", at the later providers' rows
  (`Schedule.peelChain_checkedAt`, `Schedule.CycleJoinStage.laterPeel_checkedAt`).

## Main definitions

* `Schedule.CycleJoinStage.residualThrough`: the residual through $P$ at a state.
* `Schedule.CycleJoinStage.RegisteredSplit`: the split of the registered sum at a state.

## Main results

* `Schedule.CycleJoinStage.RegisteredSplit.ofPerm`: the split from the gathers' list.
* `Schedule.CycleJoinStage.RegisteredSplit.joinGathered_of_nil`: the case without later gathers.
* `Schedule.peelChain_checkedAt`: peel steps in sequence.
* `Schedule.CycleJoinStage.laterPeel_checkedAt`: the later providers' steps, from the join's
  gathered part to the registered sum.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer)
open Router.Slots.Virtual (RoutedGather RegisteredSum jointValue)

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **Peel steps in sequence.** Take steps, each with its rows, and residuals `through n` between
them: `through 0` is the residual through the provider being certified, `through n` the residual
through the `n`-th later provider. Suppose the `n`-th step is certified from "`through n` is zero
and `claims n`" to "`through (n + 1)` is zero and `claims (n + 1)`", where `claims n` carries the
claims of the providers not yet peeled, and nothing is left to carry at the end (`last`). Then
the steps in sequence are certified at their rows, concatenated, from "`through 0` is zero and
`claims 0`" to "the last residual is zero". Each step is a crossing family's value and gather
steps (`keptStep_checkedAt`, `straddlePeel_checkedAt`) or a product's gather step
(`productPeel_checkedAt`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem peelChain_checkedAt (i : I) (data : B.Data) :
    ∀ (steps : List (Step I B σ × List Ledger.Full.Event)) (through : ℕ → σ → F128)
      (claims : ℕ → σ → Prop),
      (∀ n (h : n < steps.length), steps[n].1.CheckedAt steps[n].2 i data
        (fun v => through n v = 0 ∧ claims n v)
        fun w => through (n + 1) w = 0 ∧ claims (n + 1) w) →
      (∀ w, claims steps.length w) →
      (Step.chain (steps.map Prod.fst)).CheckedAt (steps.flatMap Prod.snd) i data
        (fun v => through 0 v = 0 ∧ claims 0 v) fun w => through steps.length w = 0
  | [], _, _, _, last => Step.CheckedAt.pass fun w held => ⟨held, last w⟩
  | _ :: steps, through, claims, peel, last => by
    have tail := peelChain_checkedAt i data steps (fun n => through (n + 1))
      (fun n => claims (n + 1)) (fun n h => peel (n + 1) (Nat.succ_lt_succ h)) last
    rw [List.map_cons, List.flatMap_cons]
    exact (peel 0 (Nat.succ_pos _)).andThen tail

namespace CycleJoinStage

variable (d : CycleJoinStage I B σ) (i : I) (data : B.Data)

/-- **The residual through the binary product at a state**: the prior term plus the product's
gather residual, at the outer output and the gather draw $(\sigma, \lambda)$ that the state
carries. The join's gathered part says it is zero (`CycleJoinStage.JoinGathered`). -/
def residualThrough (v : σ) : F128 :=
  d.host.prior (d.outerOf i v) (d.sigmaOf i v) data +
    d.view.gatherResidual (d.host.endpoint (d.outerOf i v)) (d.sigmaOf i v)
      (d.host.values (d.outerOf i v)) (d.lambdasOf i v) data

/-- **The binary product's gathers at a state**, at the view's pointers. Their residual sum is
the product's gather residual. -/
def binaryGathersAt (v : σ) : List (RoutedGather B) :=
  d.view.binaryGathers (d.host.endpoint (d.outerOf i v)) (d.sigmaOf i v)
    (BinaryView.gatheredValues (d.host.values (d.outerOf i v))) (d.lambdasOf i v)
    (d.view.pointer data)

/-- **The registered gathers split in the order of the transcript.** At every state `v` after
registration where `encoded` holds, the residual sum of the registered gathers `gathersOf v` is
the residual through the binary product plus the residual sum of the gathers `after v`, those of
the providers that register after the product's coefficients. `encoded` is the condition under
which the registered gathers are the view's (for the join, that the digits encode the view's
pointers).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
structure RegisteredSplit (encoded : Prop) (gathersOf : σ → List (RoutedGather B)) where
  /-- The gathers registered after the product's coefficients. -/
  after : σ → List (RoutedGather B)
  /-- The registered sum is the residual through the product plus the later gathers'. -/
  total_eq : ∀ v, encoded → ((gathersOf v).map fun g => g.residual d.view.logT data).sum =
    d.residualThrough i data v + ((after v).map fun g => g.residual d.view.logT data).sum

variable {d i data}

/-- **The split from the gathers' list.** If the registered gathers are, up to order, the gathers
`before v` of the providers registered before the product's coefficients, then the product's
gathers, then the gathers `after v`, and the prior term is the residual sum of `before v`, then
the registered sum splits as `RegisteredSplit` says. -/
def RegisteredSplit.ofPerm {encoded : Prop} {gathersOf : σ → List (RoutedGather B)}
    (before after : σ → List (RoutedGather B))
    (perm : ∀ v, encoded → (gathersOf v).Perm (before v ++ d.binaryGathersAt i data v ++ after v))
    (prior_eq : ∀ v, ((before v).map fun g => g.residual d.view.logT data).sum =
      d.host.prior (d.outerOf i v) (d.sigmaOf i v) data) :
    d.RegisteredSplit i data encoded gathersOf where
  after := after
  total_eq v held := by
    rw [((perm v held).map _).sum_eq, List.map_append, List.map_append, List.sum_append,
      List.sum_append, prior_eq]
    rfl

end CycleJoinStage

end Schedule

section Join

variable {s : Shape} {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ} {i : I}
  {digits : DigitPointer (committedBundle s) d.view.logT} {data : (committedBundle s).Data}

/-- The condition of the join's gathered part: the digits encode the view's pointers, with cycle
zero at every dead record. -/
abbrev Schedule.CycleJoinStage.Encoded (d : Schedule.CycleJoinStage I (committedBundle s) σ)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data) :
    Prop :=
  digits.Encodes data d.view.logRecords (d.view.pointer data) ∧
    ∀ record, d.view.live ≤ record → d.view.pointer data record = 0

/-- **Without a later gather, the registered sum gives the join's gathered part.** The registered
sum holds exactly when the gathers' residuals add up to zero
(`Router.Slots.Virtual.registeredSum_iff`); with no gather after the product's coefficients, that
sum is the residual through the product.
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` -/
theorem Schedule.CycleJoinStage.RegisteredSplit.joinGathered_of_nil
    {gathersOf : σ → List (RoutedGather (committedBundle s))}
    (split : d.RegisteredSplit i data (d.Encoded digits data) gathersOf) (v : σ)
    (none_after : split.after v = [])
    (held : RegisteredSum d.view.logT (gathersOf v) (jointValue (gathersOf v)) data) :
    d.JoinGathered digits data (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) := by
  intro encoded
  have zero := (Router.Slots.Virtual.registeredSum_iff d.view.logT _ data).1 held
  rw [split.total_eq v encoded, none_after, List.map_nil, List.sum_nil, add_zero] at zero
  exact zero

/-- **The later providers' steps carry the join's gathered part to the registered sum.** Take the
peel steps of the providers registered after the product's coefficients, as in
`Schedule.peelChain_checkedAt`, with `through 0` the residual through the product and the last
residual the registered sum at the state after registration. Then the steps in sequence are
certified at their rows from "the join's gathered part holds and `claims 0`" to "the registered
gathers' joint value is their registered sum", the gathered part of the slot batch's start
(`SlotHandoff.PrefixHandoff.Gathered`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations after the binary product) -/
theorem Schedule.CycleJoinStage.laterPeel_checkedAt
    (gathersOf : σ → List (RoutedGather (committedBundle s)))
    (steps : List (Schedule.Step I (committedBundle s) σ × List Ledger.Full.Event))
    (through : ℕ → σ → F128) (claims : ℕ → σ → Prop)
    (peel : ∀ n (h : n < steps.length), steps[n].1.CheckedAt steps[n].2 i data
      (fun v => through n v = 0 ∧ claims n v) fun w => through (n + 1) w = 0 ∧ claims (n + 1) w)
    (last : ∀ w, claims steps.length w)
    (through_zero : ∀ v, through 0 v = d.residualThrough i data v)
    (through_last : ∀ w, through steps.length w =
      ((gathersOf w).map fun g => g.residual d.view.logT data).sum) :
    (Schedule.Step.chain (steps.map Prod.fst)).CheckedAt (steps.flatMap Prod.snd) i data
      (fun v => d.JoinGathered digits data (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) ∧
        claims 0 v)
      fun w => RegisteredSum d.view.logT (gathersOf w) (jointValue (gathersOf w)) data := by
  have chain := Schedule.peelChain_checkedAt i data steps through claims peel last
  intro q hq rest k fin x hk
  let _ := (Schedule.Step.chain (steps.map Prod.fst)).uniform q hq
  refine (chain q hq rest k fin x fun y => (hk y).weaken (fun held => ?_) fun _ _ h => h).weaken
    (fun held => ⟨fun _ => (through_zero x).symm.trans held.1, held.2⟩) fun _ _ h => h
  change through steps.length y = 0
  rw [through_last]
  exact (Router.Slots.Virtual.registeredSum_iff d.view.logT _ data).1 held

end Join

end BinaryJoltQed.Piop.Composition.Full
