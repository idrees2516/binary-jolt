import ArkLib.Interactive.Choreo.Composition
import ArkLib.Interactive.Choreo.Draw

/-!
# One stage of the full verifier, written in continuation-passing form

The full verifier runs its stages one after another. Each stage reads the committed oracles,
exchanges messages and challenges with the prover, and then hands over to the rest of the
verifier. This file gives that shape a name, `Step`.

A step does not know what comes after it. It receives the rest of the verifier as an argument,
together with that rest's wire. This is the form that today's verifier uses for its outer batch
(`OuterBind.run` takes the slot exchange as its child). It lets the schedule put a stage in
front of any rest.

A step passes a value of type `σ` to the rest. The schedule uses `σ` for the results that later
stages read, such as registered shares and drawn points.

## A step always hands over to the rest

A step must not drop the rest of the verifier. Otherwise one stage could erase every later
check. So a step is built from four forms only (`RawStep.Continues`):

* the empty stage, which calls the rest at once;
* a fixed script followed by the rest (`Step.ofScript`);
* a named check followed by the rest (`Step.checkIf`);
* two such stages in sequence.

A failed check does not stop a `Choreo` script. It records the failure, and the script goes on
to the rest. So every branch of a step, accepting or not, reaches the rest. A rejection shows
in the verdict, never as a missing rest.

## Main definitions

* `Rest`: the verifier from some point on, ending with no oracle and no output.
* `RawStep`: a stage as a map on wires and a run that receives the rest.
* `RawStep.Continues`: the stage is built from the four forms above.
* `Step`: a stage built from those forms.
* `Step.pass`, `Step.ofScript`, `Step.checkIf`, `Step.andThen`: the four forms.
* `Step.when`: a stage that runs only when a Boolean condition holds.
* `Step.chain`: a list of stages in sequence.

## Main results

* `Step.when_false`, `Step.when_pass`: a stage that is off, or empty, is the empty stage.
* `Step.chain_eq_pass`: a list of empty stages is the empty stage.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor

/-- **The verifier from some point on.** It reads the committed oracles `B`, runs the moves of
the wire `q`, and ends with no new oracle and no output.

Read it as ArkLib's `Choreo` script in oracle mode. The prover's private state is `Unit`, so
only the public moves matter. -/
abbrev Rest (B : OracleBundle) (q : OracleProtocolSpec) : Type 1 :=
  Choreo .oracle (.base B) .empty Unit Unit Unit q

/-- **One stage of the verifier, waiting for the rest, with no law yet.** The stage serves
every instance of type `I` over the committed oracles `B`. It passes a value of type `σ` on.

* `wire q` is the wire of the stage followed by a rest with wire `q`. It does not read the
  instance, so the public wire is the same for every instance of a shape.
* `uniform` says that the stage draws every challenge uniformly.
* `run i x q k` runs the stage at the instance `i` with incoming value `x`, then the rest `k`.

A `Step` adds the law that `run` hands over to `k` on every branch.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure RawStep (I : Type) (B : OracleBundle) (σ : Type) where
  /-- The wire of the stage followed by a rest with wire `q`. -/
  wire : OracleProtocolSpec → OracleProtocolSpec
  /-- The stage draws every challenge uniformly, whenever the rest does. -/
  uniform : ∀ q, Choreo.HasUniformChallenges q → Choreo.HasUniformChallenges (wire q)
  /-- The stage at an instance, given the incoming value and the rest. -/
  run : I → σ → ∀ q, (σ → Rest B q) → Rest B (wire q)

namespace RawStep

variable {I : Type} {B : OracleBundle} {σ Y : Type}

/-- **The empty stage.** It adds no move and hands its incoming value to the rest. -/
def pass : RawStep I B σ where
  wire q := q
  uniform _ h := h
  run _ x _ k := k x

/-- **A fixed script, then the rest.** The script runs on the wire `p` and returns a value of
type `Y`. The stage merges that value into the value it passes on, and calls the rest.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
def ofScript (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
    RawStep I B σ where
  wire q := FreeM.append p fun _ => q
  uniform q h := @Choreo.HasUniformChallenges.append p (fun _ => q) u fun _ => h
  run i x _ k := (script i x).bind fun y => k (merge x y)

/-- **A named check, then the rest.** When `on` holds, the verifier checks `ok` under the name
`name`. In every case it then calls the rest with its incoming value. The stage adds no move. -/
def checkIf (on : Bool) (name : String) (ok : I → σ → Bool) : RawStep I B σ where
  wire q := q
  uniform _ h := h
  run i x _ k := if on then Choreo.check name (ok i x) (k x) else k x

/-- **Two stages in sequence.** The stage `a` runs first. Its rest is the stage `b`, followed
by the rest of the verifier. -/
def andThen (a b : RawStep I B σ) : RawStep I B σ where
  wire q := a.wire (b.wire q)
  uniform q h := a.uniform _ (b.uniform q h)
  run i x q k := a.run i x (b.wire q) fun y => b.run i y q k

/-- **The stage hands over to the rest on every branch.** It is built from the empty stage, a
fixed script, a named check, and sequencing. Each form calls the rest after its own moves, and
a failed check is recorded but does not stop the script. So no stage can skip a later check. -/
inductive Continues : RawStep I B σ → Prop
  /-- The empty stage calls the rest at once. -/
  | pass : Continues pass
  /-- A fixed script calls the rest with its merged result. -/
  | ofScript {Y : Type} (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
      (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
      Continues (ofScript p script merge)
  /-- A named check calls the rest with its incoming value. -/
  | checkIf (on : Bool) (name : String) (ok : I → σ → Bool) : Continues (checkIf on name ok)
  /-- Two stages that hand over are, in sequence, a stage that hands over. -/
  | andThen {a b : RawStep I B σ} : Continues a → Continues b → Continues (andThen a b)

end RawStep

/-- **One stage of the verifier, waiting for the rest.** It is a `RawStep` built from the
forms of `RawStep.Continues`, so it calls the rest on every branch.

* `wire q` is the wire of the stage followed by a rest with wire `q`.
* `run i x q k` runs the stage at the instance `i` with incoming value `x`, then the rest `k`.
* `continues` is the law that the run never drops `k`.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure Step (I : Type) (B : OracleBundle) (σ : Type) extends RawStep I B σ where
  /-- The stage hands over to the rest on every branch. -/
  continues : toRawStep.Continues

namespace Step

variable {I : Type} {B : OracleBundle} {σ Y : Type}

/-- **The empty stage.** It adds no move and hands its incoming value to the rest. A stage
whose condition fails runs as this stage. -/
def pass : Step I B σ :=
  { toRawStep := RawStep.pass, continues := .pass }

/-- **A script that keeps the committed oracles, as a step.** The script runs on the wire `p`
and returns a value of type `Y`. The step merges that value into the value it passes on.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
def ofScript (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
    Step I B σ :=
  { toRawStep := RawStep.ofScript p script merge, continues := .ofScript p script merge }

/-- **A named check that runs when `on` holds, as a step.** It adds no move. -/
def checkIf (on : Bool) (name : String) (ok : I → σ → Bool) : Step I B σ :=
  { toRawStep := RawStep.checkIf on name ok, continues := .checkIf on name ok }

/-- **Two stages in sequence.** The stage `a` runs first. Its rest is the stage `b`, followed
by the rest of the verifier. -/
def andThen (a b : Step I B σ) : Step I B σ :=
  { toRawStep := a.toRawStep.andThen b.toRawStep, continues := .andThen a.continues b.continues }

/-- **A stage that runs only when the condition `b` holds.** When `b` is false the stage is
the empty stage, so it adds no move.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def when : Bool → Step I B σ → Step I B σ
  | true, a => a
  | false, _ => pass

/-- **A list of stages in sequence**, the head first. The empty list is the empty stage. -/
def chain (steps : List (Step I B σ)) : Step I B σ :=
  steps.foldr andThen pass

/-- A check that is off is the empty stage. -/
theorem checkIf_false (name : String) (ok : I → σ → Bool) :
    checkIf false name ok = (pass : Step I B σ) :=
  rfl

/-- A stage whose condition fails is the empty stage. -/
theorem when_false (a : Step I B σ) : when false a = pass :=
  rfl

/-- The empty stage stays empty under any condition. -/
theorem when_pass (b : Bool) : when b (pass : Step I B σ) = pass := by
  cases b <;> rfl

/-- The empty stage followed by a stage is that stage. -/
theorem pass_andThen (a : Step I B σ) : pass.andThen a = a :=
  rfl

/-- **A list of empty stages is the empty stage.** -/
theorem chain_eq_pass (steps : List (Step I B σ)) (empty : ∀ a ∈ steps, a = pass) :
    chain steps = pass := by
  induction steps with
  | nil => rfl
  | cons a rest ih =>
    rw [chain, List.foldr_cons, ← chain,
      ih fun b mem => empty b (List.mem_cons_of_mem a mem), empty a List.mem_cons_self]
    rfl

/-- **Sequencing two lists is the list of both.** -/
theorem chain_append (xs ys : List (Step I B σ)) :
    chain (xs ++ ys) = (chain xs).andThen (chain ys) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append, chain, List.foldr_cons, ← chain, ih]
    rfl

end Step

end BinaryJoltQed.Piop.Composition.Full.Schedule
