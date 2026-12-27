import BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Ledger

/-!
# Today's reader without an M reservation, one step per host stage

Without an integer reservation, today's verifier after the sheet message has three parts
(`UnreservedVerifier.remaining`).

1. The empty-front check. With M on and no M records, the verifier checks that the placement
   holds no integer pointer.
2. Spartan's outer batch, `IndexedOuter.run`. It returns the outer point and claims.
3. The slot exchange, `RunSlots.exchange`. It reads the outer result and runs registration,
   `router.slots` and everything after them.

This file makes the first two parts the host steps of the stages `mFront` and `spartanOuter`.
The third part is the closing script: it still fuses every later host stage. The steps pass the
outer result from the outer batch to the exchange.

`chain_unreserved` shows that, on a plain shape, chaining the table's guarded steps gives the
empty-front check followed by the outer batch. `fullRemaining_unreserved` shows that the whole
schedule then is today's script.

## The public wire of the exchange

Today's exchange wire is written per instance (`RunSlots.exchangeWire`). All instances of a shape
have the same one, by `WireShape.sameTail` and `WireShape.sameExchange`. A step needs one wire
for the whole shape, so `exchangeSpec` picks it as `WireShape.spec` does for the whole wire.

## Main definitions

* `OuterResult`, `startValue`: the value the steps pass on, and its value before the outer batch.
* `frontStep`, `outerStep`: the host steps of `mFront` and `spartanOuter`.
* `exchangeSpec`, `closeExchange`: the public wire of the exchange and the closing script.
* `host`: today's reader without a reservation, as host batches.

## Main results

* `chain_unreserved`: on a plain shape the guarded body is the front step, then the outer step.
* `fullRemaining_unreserved`: the full verifier of `host` is `UnreservedVerifier.remaining`.
* `fullRemaining_unreserved_public`: it is also `PublicVerifier.remaining`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule.Unreserved

open Interactive Interaction PFunctor Hosted
open Spec.Full.Epoch1 (Shape)
open Spec.Epoch1 (Instance)
open BinaryJoltQed.Piop.Composition.Epoch1
open BinaryJoltQed.Piop.Composition.Epoch1.CrossingRegistration
open BinaryJoltQed.Piop.Composition.Epoch1.Commitment (Bundle)
open private PublicVerifier.branch_off from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

variable {s : Spec.Epoch1.Shape}

/-- **The value the steps pass on: the result of Spartan's outer batch.** It holds the outer
point, the claims at that point and the values the slot exchange reads.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
abbrev OuterResult (s : Spec.Epoch1.Shape) : Type :=
  HostOutput (outerShape s.logT) []

/-- **The value before the outer batch.** It is all zeros. No step reads it: the outer batch
always runs, and it overwrites the value before the exchange reads it. -/
def startValue (s : Spec.Epoch1.Shape) : OuterResult s :=
  (0, 0, 0, fun _ _ => 0, none)

/-- **The empty-front check, as a step.** With M on, the verifier rejects a placement that holds
an integer pointer. Without a reservation the check always passes (`OuterBind.noPointer_eq`).
With M off the step does nothing. The step adds no move.
`crates/binary-jolt-verifier/src/bitz/front.rs::empty_front` -/
def frontStep : Step (Instance s) (Bundle s) (OuterResult s) :=
  Step.checkIf s.configuration.m "FrontError::Shape" fun i _ => OuterBind.noPointer i

/-- With M off, the empty-front step is the empty step. -/
theorem frontStep_eq_pass (off : s.configuration.m = false) :
    (frontStep : Step (Instance s) (Bundle s) (OuterResult s)) = Step.pass := by
  rw [frontStep, off]
  exact Step.checkIf_false _ _

/-- **Spartan's outer batch, as a step.** It runs today's `IndexedOuter.run` and passes the outer
result on. The premise `off` says the placement reserves no integer pointer.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
def outerStep (off : s.placement.integer = none) : Step (Instance s) (Bundle s) (OuterResult s) :=
  Step.ofScript (IndexedOuter.spec s) (fun i _ => IndexedOuter.run off i) fun _ out => out

open Classical in
/-- **The public wire of the slot exchange.** It is the exchange wire of any instance of the
shape, and the empty wire for a shape with no instance. -/
def exchangeSpec (s : Spec.Epoch1.Shape) : OracleProtocolSpec :=
  if h : Nonempty (Instance s) then RunSlots.exchangeWire (Classical.choice h)
  else OracleProtocolSpec.done

/-- **Every instance has the public exchange wire.** -/
theorem exchangeSpec_eq (i : Instance s) : exchangeSpec s = RunSlots.exchangeWire i := by
  rw [exchangeSpec, dite_eq_left (show Nonempty (Instance s) from ⟨i⟩)]
  show GroupedSlots.wire _ (ResumeCycles.localTail _).spec =
    GroupedSlots.wire i.frame (ResumeCycles.localTail i).spec
  rw [WireShape.sameTail _ i]
  exact WireShape.sameExchange _ i _

/-- The verifier draws every challenge of the public exchange wire uniformly. -/
@[reducible] instance exchangeUniform (s : Spec.Epoch1.Shape) :
    Choreo.HasUniformChallenges (exchangeSpec s) := by
  unfold exchangeSpec
  split
  · rename_i h
    exact @GroupedSlots.wireUniform (Classical.choice h).frame
      (ResumeCycles.localTail (Classical.choice h)).spec
      ⟨(ResumeCycles.localTail (Classical.choice h)).uniform⟩
  · exact Choreo.HasUniformChallenges.done

/-- **The slot exchange and everything after it, as the closing script.** It reads the outer
result and runs today's exchange on the public wire. The route `route` gives the crossing
pointers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def closeExchange (off : s.placement.integer = none) (route : UnreservedVerifier.Route)
    (i : Instance s) (out : OuterResult s) : Rest (Bundle s) (exchangeSpec s) :=
  GroupedSlots.align (exchangeSpec_eq i)
    (OuterBind.callback i (RunSlots.exchange off i route) out)

/-- **Today's reader without a reservation, as host batches.** The stage `mFront` runs the
empty-front check, the stage `spartanOuter` runs the outer batch, and every other host stage is
empty. The slot exchange closes the verifier.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def host (off : s.placement.integer = none) (route : UnreservedVerifier.Route) :
    HostBatches (Instance s) (Bundle s) (OuterResult s) where
  start _ := startValue s
  bytecode := .plain Step.pass
  step
    | .mFront => frontStep
    | .spartanOuter => outerStep off
    | _ => Step.pass
  closeWire := exchangeSpec s
  closeUniform := exchangeUniform s
  close := closeExchange off route

/-- The stages before `spartanOuter`, and the body after it. -/
private theorem body_split :
    Stage.body = [.commit, .mFront, .bigintFront, .bigintRegistration, .keccakNative, .keccakRam,
      .spartanOuter] ++ Stage.body.drop 7 := by
  decide

/-- No stage after `spartanOuter` is `mFront` or `spartanOuter`. -/
private theorem tail_ne : ∀ st ∈ Stage.body.drop 7, st ≠ .mFront ∧ st ≠ .spartanOuter := by
  decide

/-- **A body that is empty outside two stages** is those two stages in sequence. -/
theorem chain_of_two {I : Type} {B : OracleBundle} {σ : Type} (g : Stage → Step I B σ)
    (empty : ∀ st, st ≠ .mFront → st ≠ .spartanOuter → g st = Step.pass) :
    Step.chain (Stage.body.map g) = (g .mFront).andThen (g .spartanOuter) := by
  have tail : Step.chain ((Stage.body.drop 7).map g) = Step.pass :=
    Step.chain_eq_pass _ fun a mem => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.1 mem
      exact empty st (tail_ne st hst).1 (tail_ne st hst).2
  rw [body_split, List.map_append, Step.chain_append, tail]
  simp only [List.map_cons, List.map_nil]
  rw [empty .commit (by decide) (by decide), empty .bigintFront (by decide) (by decide),
    empty .bigintRegistration (by decide) (by decide), empty .keccakNative (by decide) (by decide),
    empty .keccakRam (by decide) (by decide)]
  rfl

variable {t : Shape} (plain : PlainShape t) (cfg : t.configuration = s.configuration)
  (facts : DerivedFacts) (off : s.placement.integer = none) (route : UnreservedVerifier.Route)
  (ext : Extensions (Instance s) (Bundle s) (OuterResult s))

include plain cfg in
/-- **On a plain shape the guarded body is the front step, then the outer step.** The full shape
`t` and today's shape `s` share their configuration (`cfg`). Every extension stage is off, every
other host stage is empty, and the empty-front step is empty when M is off. -/
theorem chain_unreserved :
    fullStep facts t (host off route) ext = frontStep.andThen (outerStep off) := by
  rw [fullStep, chain_of_two]
  · have front : guardedStep facts t (host off route) ext .mFront = frontStep := by
      show Step.when (t.configuration.m && !t.configuration.xbigint) frontStep = frontStep
      rw [plain.xbigint, cfg]
      cases hm : s.configuration.m
      · exact (frontStep_eq_pass hm).symm
      · rfl
    rw [front]
    rfl
  · intro st h1 h2
    rw [guardedStep, stageStep]
    cases hx : st.isExtension
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have empty : (host off route).hostStep st = Step.pass := by
        cases st <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
      rw [empty]
      exact Step.when_pass _
    · simp only [↓reduceIte]
      rw [Stage.runs_of_plain plain facts st ((Stage.isExtension_iff st).1 hx)]
      rfl

/-- A step equal to another runs as it, up to the equality of their wires. -/
private theorem run_heq {I : Type} {B : OracleBundle} {σ : Type} {X Y : Step I B σ} (h : X = Y)
    {W : OracleProtocolSpec} (start : I → σ) (close : I → σ → Rest B W) :
    HEq (fun i => X.run i (start i) W (close i)) (fun i => Y.run i (start i) W (close i)) := by
  subst h
  rfl

/-- Aligning the continuation of a script changes it only up to the wire equality. -/
private theorem align_heq {B : OracleBundle} {Y : Type} {p r u : OracleProtocolSpec} (e : r = u)
    (body : ∀ q, (Y → Rest B q) → Rest B (FreeM.append p fun _ => q)) (k : Y → Rest B u) :
    HEq (body r fun y => GroupedSlots.align e (k y)) (body u k) := by
  subst e
  rfl

include plain cfg in
/-- **The schedule of `host` is today's reader without a reservation.** On a plain shape whose
configuration is that of `s`, chaining the table's steps and closing with the slot exchange gives
`UnreservedVerifier.remaining`. The two wires are equal as a theorem, so this is an `HEq`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem fullRemaining_unreserved :
    HEq (fullRemaining facts t (host off route) ext) (UnreservedVerifier.remaining off route) := by
  refine (run_heq (chain_unreserved plain cfg facts off route ext) (fun _ => startValue s)
    (closeExchange off route)).trans ?_
  refine Function.hfunext rfl fun i j hij => ?_
  cases hij
  refine HEq.trans ?_ (cast_heq _ _).symm
  exact align_heq (exchangeSpec_eq i)
    (fun q k => if s.configuration.m then
        Choreo.check "FrontError::Shape" (OuterBind.noPointer i) ((IndexedOuter.run off i).bind k)
      else (IndexedOuter.run off i).bind k)
    (OuterBind.callback i (RunSlots.exchange off i route))

include plain cfg in
/-- **The schedule of `host` is today's public verifier** on a shape without a reservation, for
every lane cursor `cursor` and every choice of record pointers `π`: without a reservation the
verifier draws no prime, so the cursor does not change it. -/
theorem fullRemaining_unreserved_public (cursor : Integer.LaneCursor) (π : ℕ → ℕ) :
    HEq (fullRemaining facts t (host off route) ext)
      (PublicVerifier.remaining (s := s) cursor π route) := by
  refine (fullRemaining_unreserved plain cfg facts off route ext).trans ?_
  delta PublicVerifier.remaining PublicVerifier.rest
  rw [PublicVerifier.branch_off off]
  exact HEq.rfl

end BinaryJoltQed.Piop.Composition.Full.Schedule.Unreserved
