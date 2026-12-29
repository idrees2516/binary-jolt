import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchLaws
import BinaryJoltQed.Piop.Openings.Proofs.Security
import BinaryJoltQed.Piop.Reduce.Cycles.Proofs.Security
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws
import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsData
import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsOutput

/-!
# The ported exit closed by the cycle reduction and the opening

The two-family port certificate `PortInventory.portChecked_of_keccak_bigint` takes a premise
`finish`. `PortInventory.holds_checked_of_continuation` composes that certificate, taken at each
memory output, with the memory segment into the whole exit. This file removes `finish`. The
port reduction's output test becomes the host's output language. The next two stages then take
that test as their input claim.

## What the host output language asks

`Hosted.hostOutputLanguage native members` holds of a host output and the committed data when:
* the native values are the bytecode native part's values at the native point;
* each member's output claims are its true outputs at its own point;
* the residual is present exactly when a member defers. It then equals that member's weight,
  times its idle scale, times its summand at its point.

Each condition is a claim about the committed tables. The host cannot check any of them on
its own output. So `finish` is not a fact about the host output alone.

## Which stages reduce these claims

Rust runs `router.cycles`, then `memory.read`, then `openings::verify_stream`
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`). The memory segment ends with
`memory.bytecode` and the port reduction. `openings::verify_stream` runs `reduce.cycles` first
(`crates/binary-jolt-verifier/src/verifier/openings.rs:99`), then the opening (line 100).
`reduce.cycles` reads the bytecode output in
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`. It reads the port
packet and the Keccak and Xbigint claims as family claims
(`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`, via `family_claims`).

## Which certificates cover each stage

* The cycle reduction: `Reduce.Cycles.reduceCycles_round_by_round_sound`. It is sound from
  `inputLanguage` (the claims `InputClaimsHold`) to `outputLanguage`.
* The opening: `Openings.configured_opening_round_by_round_sound`. It is sound from
  `outputLanguage` to every output, when the column reader agrees with the table.
* The epoch-1 composition on the original sheets: `CrossingRegistration.checked_reduce_original`
  composes the two stages at every configured input. `BytecodeFinish.checked_bytecode_finish`
  binds the epoch-1 bytecode batch to them with `Checked.bind`. Its bridge is
  `PacketClaims.finish_input_projects`: true cycle input claims give the bytecode reports and
  the packet. That bridge covers the epoch-1 bytecode output only, not the hosted members.
* `Composition/Full`: `Full.Interface.Decomposition` lists `reduce.cycles` in Rust's order.
  `Full.Schedule.portProtocol_keeps` shows the port reduction keeps the oracle data. No theorem
  there composes the host output with the cycle reduction.

## The results

* `finish_of_portedHostTrue`: the output test `PortedHostTrue` closes `finish` by itself.
* `checked_cycles_then_opening`: the cycle reduction, then the opening, at one input.
* `checked_through_opening`: any certificate that keeps its data, followed by both stages.

With `portPost := PortedHostTrue`, `finish_of_portedHostTrue` is the premise `finish` of
`portChecked_of_keccak_bigint`. The output test of `holds_checked_of_continuation` then has the
shape `post` asks of `checked_through_opening`. Its port reduction keeps the data by
`Full.Schedule.portProtocol_keeps`, and `bindPair_keeps` lifts that to the memory segment.

## What remains as a premise

`CyclesCoverExit`: true cycle input claims, projected from the exit's output, give the memory
read's output test and the host output language. Missing: a projection from the hosted bytecode
output to the cycle reduction's input, and the analogue of `PacketClaims.finish_input_projects`
for the hosted members. Every other premise is one of `portChecked_of_keccak_bigint` or
`holds_checked_of_continuation`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPair pairErrors)
open Memory.Bytecode.HostComposition (errors)
open Reduce.Cycles (TableView BatchShape ConfiguredInput InputClaimsHold reduceCycles
  reduceCyclesRoundError familyDeferred outputLanguage reduceCycles_round_by_round_sound)
open Openings (ColumnAccess configuredOpening openingRoundError
  configured_opening_round_by_round_sound)

section Tail

variable {admitted : Verifier.Admitted} {O : OracleBundle} {view : TableView admitted O}
  {sh : BatchShape admitted}

/-- **The cycle reduction's input claims cover an earlier output test.** For each output `x` of
an earlier step, true cycle input claims at `project x` make the test `post x` true.

How to read it. `project x` is the cycle reduction's input built from `x`. `InputClaimsHold`
says each of its claims is the true value on the committed table at `data`.

Why it is needed. A false output of the earlier step must give a false cycle input. Then the
cycle reduction and the opening reject it, off a bad draw.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def CyclesCoverExit {X : Type} (project : X → ConfiguredInput view sh)
    (post : X → O.Data → Prop) (data : O.Data) : Prop :=
  ∀ x, InputClaimsHold view sh (project x) data → post x data

/-- **The cycle reduction, then the opening, are sound at one input.** If some input claim is
false, both stages pass their checks only on a bad draw.

How to read it. `Checked s data state post err` is a round-by-round soundness tree for one run.
When `state` is false, each challenge is bad with probability at most its entry in `err`. Here
`state` is `InputClaimsHold` and the output test is `True`. The error lists the cycle
reduction's errors, then the opening's.

Why each premise is there. `agree` says the opening's column reader reads the committed table.

`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
theorem checked_cycles_then_opening {access : ColumnAccess view} (agree : access.Agrees)
    (input : ConfiguredInput view sh) (data : O.Data) :
    Checked ((reduceCycles view sh input).bind (configuredOpening view sh access)) data
      (InputClaimsHold view sh input data) (fun _ _ => True)
      (errors (reduceCyclesRoundError view sh)
        (openingRoundError view (familyDeferred view sh))) := by
  have cycles := reduceCycles_round_by_round_sound view sh
  rw [Choreo.rbrSoundness_iff_uniformDraw] at cycles
  have opening := configured_opening_round_by_round_sound view sh access agree
  rw [Choreo.rbrSoundness_iff_uniformDraw] at opening
  exact Router.Slots.Checked.bind
    (Router.Slots.Checked.of_sound (s := reduceCycles view sh) (a := input) (d := data)
      (state := InputClaimsHold view sh input data)
      (post := fun out e => (out, e) ∈ outputLanguage view sh) cycles (fun h => h)
      (fun _ h => h))
    fun out e => Router.Slots.Checked.of_sound (s := configuredOpening view sh access) (a := out)
      (d := e) (post := fun _ _ => True) opening id (fun _ _ => Set.mem_univ _)

/-- **Any data-keeping step, then the cycle reduction and the opening.** Let a step be checked
with output test `post`. Let true cycle input claims give `post`. Then the step followed by
both stages is checked with output test `True`.

How to read it. The composed script runs `s`, then the cycle reduction on `project x`, then
the opening. Its error lists the step's errors, then the two stages' errors.

Why each premise is there.
* `first`: the step's own certificate.
* `keeps`: the step returns the data it starts from. Then the later stages need a certificate
  at `data` only.
* `agree`: the opening reads the committed table.
* `covers`: true cycle input claims make the step's output test true.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem checked_through_opening {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {X : Type} {s : Choreo .oracle (.base O) O Unit Unit X p} {data : O.Data} {state : Prop}
    {post : X → O.Data → Prop} {err : Errors p}
    (first : Checked s data state post err) (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    {access : ColumnAccess view} (agree : access.Agrees) (project : X → ConfiguredInput view sh)
    (covers : CyclesCoverExit project post data) :
    Checked (s.bind fun x => (reduceCycles view sh (project x)).bind
        (configuredOpening view sh access)) data state (fun _ _ => True)
      (errors err (errors (reduceCyclesRoundError view sh)
        (openingRoundError view (familyDeferred view sh)))) := by
  exact Router.Slots.Checked.bind_of_keeps first keeps fun x =>
    (checked_cycles_then_opening agree (project x) data).weaken (covers x) fun _ _ _ => trivial

end Tail

/-- **A pair of steps keeps the data when each step does.** If `s` keeps `data` and every
`k a` keeps every datum, then `bindPair s k` keeps `data`.

Why each premise is there. `hs` is needed at `data` only, since `bindPair` starts there. `hk`
is needed at every datum, since `k a` starts at the data `s` returns. -/
theorem bindPair_keeps {O : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}
    {s : Choreo .oracle (.base O) O Unit Unit A p}
    {k : A → Choreo .oracle (.base O) O Unit Unit B q} {data : O.Data}
    (hs : ∀ tr, (s.eval data tr).2.2 = data) (hk : ∀ a d tr, ((k a).eval d tr).2.2 = d) :
    ∀ tr, ((bindPair s k).eval data tr).2.2 = data := by
  intro tr
  unfold bindPair
  rw [← Generic.Transcript.append_split p
    (fun _ => FreeM.append q fun _ => OracleProtocolSpec.done) tr, Choreo.eval_bind]
  exact (Composition.Full.Schedule.bind_keeps (hk _) (fun _ _ _ => rfl) _ _).trans (hs _)

section Host

open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle} {S : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId) {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **The port reduction's output is a true host output.** The host output is in
`Hosted.hostOutputLanguage`, at the members of the draws the output reports.

How to read it. `out.1` is the port packet and `out.2` the host output. The packet keeps the
draws, `out.1.draws`, which fix the members `membersAt`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
def PortedHostTrue (out : PortOutput contracts ids ×
    Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (data : O.Data) : Prop :=
  (out.2, data) ∈ Hosted.hostOutputLanguage native
    (membersAt contracts ids preceding statement out.1.draws)

/-- **The output test `PortedHostTrue` gives the premise `finish`.** An output that passes the
test is a true host output, at the draws of the run.

How to read it. This is the premise `finish` of `portProtocol_checked_of_lawful`, with the
output test `PortedHostTrue`. It needs no fact about the committed tables.

Why each premise is there. `_undeferred` is the port reduction's final check. The proof does
not use it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem finish_of_portedHostTrue (draws : Draws contracts ids)
    (result : Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (data : O.Data) (_undeferred : result.2.2.2.2.isNone = true)
    (holds : PortedHostTrue contracts ids native preceding statement
      (portOutput contracts ids draws preceding result, result) data) :
    (result, data) ∈ Hosted.hostOutputLanguage native
      (membersAt contracts ids preceding statement draws) := by
  exact holds

end Host

end BinaryJoltQed.Piop.Binary
