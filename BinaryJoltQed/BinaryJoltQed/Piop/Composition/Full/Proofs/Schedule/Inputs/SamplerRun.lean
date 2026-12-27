import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.SamplerRun

/-!
# The ledger's prices do not read the sampler run

The full ledger's nodes, and so its error, are the same at every sampler run of the front under
Xbigint. This file proves it in three steps.

* The front's prime phase and integer argument give the same nodes at every run. The sampler's
  node is priced by the plan's row, interval column and residual bound. The `𝔽_q` nodes are
  priced by the plan's lower bound on `q`.
* Every other part of the schedule reads the front only through fields the run leaves alone.
* So the full ledger's nodes are the same, and the shape's ledger error too.

The nonces do depend on the run: the `𝔽_q` nonces read the selected modulus.

## Main results

* `Piop.Ledger.Full.FullShape.nodes_withSampler`,
  `Piop.Ledger.Full.FullShape.ledgerError_withSampler`:
  the full ledger's nodes and error at another run.
* `Shape.ledgerError_withSampler`, `Shape.ledgerError_arithmeticInputAt`: the same for the
  shape's ledger.
-/

namespace BinaryJoltQed.Piop.Ledger.Full

open Epoch1 (FrontShape SamplerRun Field)

/-- The nodes of lifted epoch-1 events are their epoch-1 nodes, lifted. -/
theorem lift_flatMap_nodes (events : List Epoch1.Event) :
    (lift events).flatMap Event.nodes = (events.flatMap Epoch1.Event.nodes).map Node.ofBase := by
  induction events with
  | nil => rfl
  | cons event rest ih => simp [lift, Event.nodes, ← ih]

/-- **A draw's nodes read its field only through the price.** Two fields with the same prices
give a draw the same nodes. -/
theorem fieldDraw_nodes_congr {field field' : Field}
    (h : ∀ loss, field.price loss = field'.price loss)
    (site : Epoch1.Site) (guard : Epoch1.Guard) (parts : List (List ChallengeGroup))
    (shared : List (Epoch1.Subdraw × ℕ)) :
    (Epoch1.fieldDraw site field guard parts shared).flatMap Epoch1.Event.nodes =
      (Epoch1.fieldDraw site field' guard parts shared).flatMap Epoch1.Event.nodes := by
  unfold Epoch1.fieldDraw
  split <;> simp [Epoch1.Event.nodes, Epoch1.Squeeze.nodes, h]

/-- **A window's nodes read its field only through the price.** Two fields with the same prices
give a window the same nodes. -/
theorem sumcheck_nodes_congr {field field' : Field}
    (h : ∀ loss, field.price loss = field'.price loss)
    (stage : Epoch1.Stage) (rounds degree : ℕ) (members : List (List ℕ))
    (prefixDegrees : List ℕ)
    (exits : List (ℕ × List Epoch1.Absorb)) :
    (Epoch1.sumcheck ⟨stage, field, rounds, degree, members, prefixDegrees, exits⟩).flatMap
        Epoch1.Event.nodes =
      (Epoch1.sumcheck ⟨stage, field', rounds, degree, members, prefixDegrees, exits⟩).flatMap
        Epoch1.Event.nodes := by
  unfold Epoch1.sumcheck
  split <;> simp [Epoch1.Event.nodes, Epoch1.Window.nodes, Epoch1.Window.degrees, h]

/-- The node of the sampler's draw: one node at the sampled-prime price, whatever the positive
number of raw draws. -/
theorem samplerSqueeze_nodes (rank : Fin 12) (choice : Fin 5) (logBound bits draws : ℕ)
    (hDraws : 0 < draws) :
    Epoch1.Squeeze.nodes ⟨.primeSampler, .sampler rank choice logBound, .projection bits,
        [group (.linear draws) 0], []⟩ =
      [⟨.draw .primeSampler 0, .primeSample rank choice logBound⟩] := by
  have hne : draws ≠ 0 := Nat.pos_iff_ne_zero.mp hDraws
  simp [Epoch1.Squeeze.nodes, Epoch1.Guard.priced, group, GroupKind.len, Epoch1.coordinates, hne,
    Epoch1.Field.price]

/-- **The prime phase gives the same nodes at every run.** -/
theorem ArithmeticFront.primeEvents_nodes_withSampler (arithmetic : ArithmeticFront)
    (run : SamplerRun) :
    (arithmetic.withSampler run).primeEvents.flatMap Epoch1.Event.nodes =
      arithmetic.primeEvents.flatMap Epoch1.Event.nodes := by
  have hPlan : (arithmetic.withSampler run).front.plan = arithmetic.front.plan := rfl
  have hDefect : (arithmetic.withSampler run).defectBits = arithmetic.defectBits := rfl
  have hRun : 0 < (arithmetic.withSampler run).front.primeDraws := by
    unfold FrontShape.primeDraws; omega
  have hZero : 0 < arithmetic.front.primeDraws := by
    unfold FrontShape.primeDraws; omega
  unfold ArithmeticFront.primeEvents
  rw [hPlan, hDefect]
  cases arithmetic.front.plan.prime with
  | fixed => rfl
  | sampled choice =>
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Epoch1.Event.nodes,
      samplerSqueeze_nodes _ _ _ _ _ hRun, samplerSqueeze_nodes _ _ _ _ _ hZero]

/-- **The integer argument over `𝔽_q` gives the same nodes at every run.** Its draws and windows
are priced at the plan's lower bound on `q`, which the run does not change. -/
theorem ArithmeticFront.arithmeticEvents_nodes_withSampler (arithmetic : ArithmeticFront)
    (run : SamplerRun) :
    (arithmetic.withSampler run).arithmeticEvents.flatMap Epoch1.Event.nodes =
      arithmetic.arithmeticEvents.flatMap Epoch1.Event.nodes := by
  have h : ∀ loss, (arithmetic.withSampler run).front.field.price loss =
      arithmetic.front.field.price loss := fun _ => rfl
  simp only [ArithmeticFront.arithmeticEvents, List.flatMap_append, fieldDraw_nodes_congr h,
    sumcheck_nodes_congr h]
  rfl

/-- **The front before the forest gives the same nodes at every run.** -/
theorem ArithmeticFront.openingEvents_nodes_withSampler (arithmetic : ArithmeticFront)
    (run : SamplerRun) :
    (arithmetic.withSampler run).openingEvents.flatMap Epoch1.Event.nodes =
      arithmetic.openingEvents.flatMap Epoch1.Event.nodes := by
  simp only [ArithmeticFront.openingEvents, List.flatMap_append,
    arithmetic.primeEvents_nodes_withSampler run, arithmetic.arithmeticEvents_nodes_withSampler run]
  rfl

namespace FullShape

variable (full : FullShape) (run : SamplerRun)

/-- **The parts of the schedule that read the front see no change.** A function of the front
that ignores the run takes the same value on the full shape at every run. -/
theorem front_map_withSampler {α : Type} (g : FrontShape → α)
    (hg : ∀ front, g (front.withSampler run) = g front) :
    (full.withSampler run).front.map g = full.front.map g := by
  unfold FullShape.front FullShape.withSampler
  dsimp only
  cases full.xbigint with
  | false => rfl
  | true =>
    cases full.arithmetic with
    | none => rfl
    | some arithmetic => exact congrArg some (hg arithmetic.front)

/-- A chained front's nodes read its opening events only through their nodes. -/
theorem chainedFront_nodes_congr {front front' : FrontShape} {opening opening' : List Epoch1.Event}
    (hLayers : forestLayers front = forestLayers front')
    (hExponent : front.exponentEvents = front'.exponentEvents)
    (hShared : ∀ shape, sharedExponentEvents front shape = sharedExponentEvents front' shape)
    (hOpening : opening.flatMap Epoch1.Event.nodes = opening'.flatMap Epoch1.Event.nodes) :
    (full.chainedFront front opening).flatMap Event.nodes =
      (full.chainedFront front' opening').flatMap Event.nodes := by
  unfold FullShape.chainedFront
  cases full.keccak with
  | none => simp only [lift_flatMap_nodes, List.flatMap_append, hOpening, hExponent]
  | some shape =>
    simp only [hLayers]
    split <;> simp only [lift_flatMap_nodes, List.flatMap_append, hOpening, hExponent, hShared]

/-- **The front's events give the same nodes at every run.** -/
theorem frontEvents_nodes_withSampler :
    (full.withSampler run).frontEvents.flatMap Event.nodes =
      full.frontEvents.flatMap Event.nodes := by
  unfold FullShape.frontEvents FullShape.withSampler
  dsimp only
  cases full.xbigint with
  | false => rfl
  | true =>
    cases full.arithmetic with
    | none => rfl
    | some arithmetic =>
      exact chainedFront_nodes_congr _ rfl rfl (fun _ => rfl)
        (arithmetic.openingEvents_nodes_withSampler run)

/-- **The full ledger's nodes do not depend on the sampler run.** -/
theorem nodes_withSampler : (full.withSampler run).nodes = full.nodes := by
  have hKeccak : (full.withSampler run).keccakEvents = full.keccakEvents := by
    unfold FullShape.keccakEvents FullShape.sharedTicks
    rw [full.front_map_withSampler run _ fun _ => rfl]
    rfl
  have hOuter : (full.withSampler run).outerEvents = full.outerEvents := by
    unfold FullShape.outerEvents FullShape.outerMembers
    rw [full.front_map_withSampler run _ fun _ => rfl,
      full.front_map_withSampler run FrontShape.outerMembers fun _ => rfl]
    rfl
  have hOpening : (full.withSampler run).openingEvents = full.openingEvents := by
    unfold FullShape.openingEvents
    rw [full.front_map_withSampler run _ fun _ => rfl]
    rfl
  unfold FullShape.nodes FullShape.schedule
  simp only [List.flatMap_append, full.frontEvents_nodes_withSampler run, hKeccak, hOuter,
    hOpening]
  rfl

/-- **The full ledger's error does not depend on the sampler run.**

The run is the offset and the extra draws of Rust's prime search. It changes the selected
modulus and the sampler's draw count, and so some nonces. It changes no price.

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem ledgerError_withSampler : (full.withSampler run).ledgerError = full.ledgerError := by
  unfold FullShape.ledgerError
  rw [full.nodes_withSampler run]

end FullShape

end BinaryJoltQed.Piop.Ledger.Full

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Epoch1 (SamplerRun)

/-- **The shape's ledger error does not depend on the front's sampler run.** Replacing the run
of the inputs' front under Xbigint leaves the error unchanged.

Read `inputs.arithmetic.withSampler run` as the inputs' front at the run `run`.

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem Shape.ledgerError_withSampler (s : Shape) (inputs : LedgerInputs) (run : SamplerRun) :
    (s.ledgerShape { inputs with arithmetic := inputs.arithmetic.withSampler run }).ledgerError =
      (s.ledgerShape inputs).ledgerError := by
  have h : s.ledgerShape { inputs with arithmetic := inputs.arithmetic.withSampler run } =
      (s.ledgerShape inputs).withSampler run := by
    unfold Shape.ledgerShape Shape.arithmeticFront Piop.Ledger.Full.FullShape.withSampler
    split <;> rfl
  rw [h, Piop.Ledger.Full.FullShape.ledgerError_withSampler]

/-- **The shape's ledger error is the same at every sampler run of the joint plan's front.** It
equals the error at the zero run, which `Shape.ledgerInputs` uses.

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem Shape.ledgerError_arithmeticInputAt (s : Shape) (parts : LedgerInputParts)
    (run : SamplerRun) :
    (s.ledgerShape
        { s.ledgerInputs parts with arithmetic := s.arithmeticInputAt run }).ledgerError =
      (s.ledgerShape (s.ledgerInputs parts)).ledgerError := by
  cases hp : s.plan with
  | none =>
    have h : s.arithmeticInputAt run = (s.ledgerInputs parts).arithmetic := by
      simp only [Shape.arithmeticInputAt, Shape.ledgerInputs, Shape.arithmeticInput, hp,
        Option.map_none, Option.getD_none]
    rw [h]
  | some plan =>
    have h : s.arithmeticInputAt run = (s.ledgerInputs parts).arithmetic.withSampler run := by
      simp only [Shape.arithmeticInputAt, Shape.ledgerInputs, Shape.arithmeticInput, hp,
        Option.map_some, Option.getD_some]
      rfl
    rw [h]
    exact s.ledgerError_withSampler (s.ledgerInputs parts) run

end BinaryJoltQed.Spec.Full.Epoch1
