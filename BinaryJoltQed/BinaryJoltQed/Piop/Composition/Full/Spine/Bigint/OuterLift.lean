import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.OuterCertificate
import BinaryJoltQed.Piop.Composition.Full.Spine.SegmentLift

/-!
# The lift of the Xbigint exchange before `spartan.outer` to the whole verifier

`BigintParts.OuterRoute.lifts` asks that the whole verifier certify what the exchange before
`spartan.outer` certifies (`BigintParts.outerExchange_checked`). This file proves that field's
statement (`BigintParts.lifts_of_split`) from a split of the host's verifier around the exchange
(`BigintParts.OuterSplit`), through `Host.checked_of_segment`.

## What the split assumes

The exchange's certificate ends with `outerPost`: the router's sum over the slot gathers and the
claim `deferred` of the front's other leaves. No check of the exchange tests them;
`router.slots` and `router.cycles` test the sum
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`), and later
stages the leaves. So the lift is false without the later stages' soundness
(`Spine/SegmentLift.lean`),
and the split carries it as `OuterSplit.after_checks` and `OuterSplit.close_checks`. Those two
fields are unproved: no Lean statement certifies `spartan.outer`, the router stages, the record
phase, `reduce.cycles` and the openings as one run.

The other fields are structural: the host's verifier is the stages before the exchange, the
exchange, the stages after it and the closing script (`realizes`; definitional for
`Spine.fullHost`), the ledger rows price the exchange (`exact`, `errors_le`), the exchange keeps the
host's data (from `BigintParts.TailKeeps`, by `BigintParts.outerExchange_keepsData`, a premise of
the lift rather than a field), and the stages before it keep a claim fixed before them
(`before_keeps`, from `Schedule.Step.spanCheckedAt_ofScript_const` stage by stage).

## Main definitions

* `BigintParts.outerExchangeStep`: the exchange as a step of the host's verifier.
* `BigintParts.OuterSplit`: the host's verifier around that step, and what the lift needs of it.

## Main results

* `BigintParts.lifts_of_split`: the statement of `OuterRoute.lifts`, from a split at every
  instance.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Interaction Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Router.Slots (Checked)
open Schedule (Step Rest)

variable {H : Host} (C : BigintParts H.toHostObjects)

/-- **The Xbigint exchange before `spartan.outer`, as a step of the host's verifier.** At the
incoming value `x` it runs the exchange at the host's transcript `transcript x` and draws
`draws x`, on the default route, and merges its result into the value it passes on.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def outerExchangeStep {I σ : Type} (s : Shape) (i : H.Instance s)
    (transcript : σ → H.Transcript s) (draws : σ → H.Draws s .beforeOuter)
    (merge : σ → C.Early s × H.Transcript s → σ) :
    Step I (H.Bundle s) σ :=
  Step.ofScript (u := C.outerUniform s) (C.outerSpec s)
    (fun _ x => (C.outerExchange s i (transcript x) (draws x)).protocol (H.defaultRoute s)) merge

/-- **The host's verifier around the Xbigint exchange before `spartan.outer`, at one
instance.** The verifier runs the stages `before`, the exchange (`outerExchangeStep`), the
stages `after` and the closing script `close`, from the value `start`.

`after_checks` and `close_checks` are unproved: the stages after the exchange, with the closing
script, reject a false `outerPost` after a bad draw only. `router.slots` and `router.cycles`
check the router's sum over the slot gathers, at the router residual `other` of the rest of the
router, fixed before the registration's draws.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure OuterSplit
    (deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop) (s : Shape)
    (i : H.Instance s) where
  /-- The instance type of the host's stages. -/
  {I : Type}
  /-- The value the host's stages pass on. -/
  {σ : Type}
  /-- The instance the stages run at. -/
  inst : I
  /-- The value the stages start from. -/
  start : σ
  /-- The host's transcript at the exchange. -/
  transcript : σ → H.Transcript s
  /-- The host's draws at the exchange. -/
  draws : σ → H.Draws s .beforeOuter
  /-- The router residual of the rest of the router, fixed before the exchange. -/
  other : σ → F128
  /-- The merge of the exchange's result into the value passed on. -/
  merge : σ → C.Early s × H.Transcript s → σ
  /-- The stages before the exchange. -/
  before : Step I (H.Bundle s) σ
  /-- The stages after the exchange. -/
  after : Step I (H.Bundle s) σ
  /-- The ledger rows of the stages before the exchange. -/
  rowsBefore : List Ledger.Full.Event
  /-- The ledger rows of the exchange. -/
  rows : List Ledger.Full.Event
  /-- The ledger rows of the stages after the exchange. -/
  rowsAfter : List Ledger.Full.Event
  /-- The ledger rows of the closing script. -/
  closeRows : List Ledger.Full.Event
  /-- The segments of the stages before the exchange. -/
  segsBefore : List (Σ p : OracleProtocolSpec, SpanMap p)
  /-- The segments of the stages after the exchange. -/
  segsAfter : List (Σ p : OracleProtocolSpec, SpanMap p)
  /-- The wire of the closing script. -/
  closeWire : OracleProtocolSpec
  /-- The closing script draws its challenges uniformly. -/
  closeUniform : Choreo.HasUniformChallenges closeWire
  /-- The closing script. -/
  close : σ → Rest (H.Bundle s) closeWire
  /-- The span map of the closing script. -/
  closeSpan : SpanMap closeWire
  /-- The span map of the whole run. -/
  span : SpanMap ((before.andThen ((C.outerExchangeStep s i transcript draws merge).andThen
    after)).wire closeWire)
  /-- The span map of the whole run is the pieces' in order. -/
  span_eq : HEq span (appendAllSpan (segsBefore ++
    ([⟨C.outerSpec s, unitSpan oracleRoles (C.outerSpec s)⟩] ++ segsAfter)) closeSpan)
  /-- The host's verifier and error are those of the run. -/
  realizes : ∀ d S,
    haveI := (before.andThen ((C.outerExchangeStep s i transcript draws merge).andThen
      after)).uniform closeWire closeUniform
    Checked ((before.andThen ((C.outerExchangeStep s i transcript draws merge).andThen
        after)).run inst start closeWire close) d S (fun _ _ => True)
        (spanLedgerError (rowsBefore ++ (rows ++ rowsAfter) ++ closeRows) _ span) →
      Checked (H.remaining s (H.defaultRoute s) i) d S (fun _ _ => True) (H.error s)
  /-- The exchange's rows price it exactly. -/
  exact : ExactlyPricedBy rows (C.outerSpec s)
  /-- The exchange's errors are at most the ledger's at its rows. -/
  errors_le : ∀ c, C.outerErrors s c ≤ ledgerError rows (C.outerSpec s) c
  /-- The stages before the exchange keep a claim fixed before them. -/
  before_keeps : ∀ d S, before.SpanCheckedAt rowsBefore segsBefore inst d (fun _ => S)
    fun _ => S
  /-- What the exchange hands on, on the value passed on. -/
  handed : (H.Bundle s).Data → σ → Prop
  /-- What the stages after the exchange hand to the closing script. -/
  closing : (H.Bundle s).Data → σ → Prop
  /-- What the exchange hands on, read at its merged result, is its end claim. -/
  outerPost_of : ∀ d x out data, handed d (merge x out) →
    C.outerPost deferred s i d (other x) out data
  /-- The stages after the exchange carry what it hands on to `closing` (unproved). -/
  after_checks : ∀ d, after.SpanCheckedAt rowsAfter segsAfter inst d (handed d) (closing d)
  /-- The closing script rejects a false `closing` (unproved). -/
  close_checks : ∀ d y,
    haveI := closeUniform
    Checked (close y) d (closing d y) (fun _ _ => True) (spanLedgerError closeRows closeWire
      closeSpan)

/-- **The whole verifier certifies what the exchange before `spartan.outer` certifies**, at a
shape where the host's verifier splits around the exchange at every instance: the statement of
`OuterRoute.lifts`. The exchange's certificate at the split's transcript, draws and router
residual is the segment's, and `Host.checked_of_segment` lifts it. The exchange keeps the host's
data where the front's tail does (`outerExchange_keepsData`). -/
theorem lifts_of_split
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    (keeps : C.TailKeeps) {s : Shape} (split : ∀ i, C.OuterSplit deferred s i) :
    ∀ i d, (∀ t v other,
      letI := C.outerUniform s
      Checked ((C.outerExchange s i t v).protocol (H.defaultRoute s)) d (C.outerStart s i d)
        (C.outerPost deferred s i d other) (C.outerErrors s)) →
    Checked (H.remaining s (H.defaultRoute s) i) d (C.outerStart s i d) (fun _ _ => True)
      (H.error s) := fun i d cert =>
  letI := C.outerUniform s
  letI := (split i).closeUniform
  H.checked_of_segment (split i).inst
    (fun _ x => (C.outerExchange s i ((split i).transcript x) ((split i).draws x)).protocol
      (H.defaultRoute s)) (split i).merge (split i).close (split i).closeSpan (split i).start
    (split i).span (split i).span_eq ((split i).realizes d _) (split i).exact
    (fun x => C.outerExchange_keepsData keeps s i ((split i).transcript x) ((split i).draws x)
      (H.defaultRoute s) d) (split i).errors_le
    (fun x => (cert ((split i).transcript x) ((split i).draws x) ((split i).other x)).weaken id
      fun out data h => (split i).outerPost_of d x out data h)
    ((split i).before_keeps d _) ((split i).after_checks d) ((split i).close_checks d)

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
