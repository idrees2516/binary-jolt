import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.StepLift
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Addons

/-!
# Stages run beside an added oracle ignore the route

After the BitZ front commits the auxiliary payload
(`crates/binary-jolt-verifier/src/bitz/front.rs:455`), the stages that do not read it run on the
host's oracles `B` with the payload `E` beside them (`Step.liftAux`). The route steers only the
honest prover, so the lifted stages must have the same public part at every route
(`Step.RouteFree` at `B.sum E`).

That law does not follow from `Step.RouteFree` at `B`: a rest over `B.sum E` is not a rest over
`B`, and a stage has many decompositions into the four forms of `RawStep.Continues`, whose lifts
differ as scripts. So the law is carried by the forms. A stage is built from route-free forms
(`RawStep.FreeForms`) when every script's public part and every check ignore the route; the lift
along those forms (`RawStep.FreeLift`) is route-free, since a lifted script has the public part of
the script, moved to `B.sum E` (`Integer.toPublic_onHostJoin`). `Step.liftAuxFree` takes that
lift when the stage has route-free forms. Rust's verifier stages read the statement and the
transcript, never the prover's hidden choices
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`).

## Main definitions

* `RawStep.FreeForms`, `Step.FreeForms`: the stage is built from forms that ignore the route.
* `RawStep.FreeLift`: `t'` is the lift of `t` along route-free forms.
* `Step.liftAuxFree`: the lift along route-free forms when the stage has them.

## Main statements

* `toPublic_auxScript_congr`: scripts with the same public part lift to scripts with the same
  public part.
* `RawStep.FreeLift.routeFree`, `RawStep.FreeLift.auxLift`: a lift along route-free forms is
  route-free, and it is a lift.
* `Step.routeFree_liftAuxFree`, `Step.auxLift_liftAuxFree`: the same for `Step.liftAuxFree`.
* `AddonCall.step_freeForms`, `slotExtensions_freeForms`: the add-ons' calls and stages have
  route-free forms.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

variable {R J : Type} {B : OracleBundle} {σ : Type} (E : OracleBundle)

/-- **Scripts with the same public part lift to scripts with the same public part.** The lifted
script reads the left part of `B.sum E` and hands the right part on; neither map reads a prover
message. -/
theorem toPublic_auxScript_congr {Y : Type} {p : OracleProtocolSpec}
    {s₁ s₂ : Choreo .oracle (.base B) B Unit Unit Y p} (h : s₁.toPublic = s₂.toPublic) :
    (auxScript E s₁).toPublic = (auxScript E s₂).toPublic := by
  unfold auxScript
  rw [Integer.toPublic_onHostJoin, Integer.toPublic_onHostJoin, h]

namespace RawStep

/-- **The stage is built from forms that ignore the route.** Each script has the same public
part at every route, and each check reads only the statement. -/
inductive FreeForms : RawStep (R × J) B σ → Prop
  /-- The empty stage. -/
  | pass : FreeForms pass
  /-- A script whose public part ignores the route. -/
  | ofScript {Y : Type} (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
      (script : R × J → σ → Choreo .oracle (.base B) B Unit Unit Y p)
      (merge : σ → Y → σ)
      (h : ∀ (r r' : R) (j : J) (x : σ),
        (script (r, j) x).toPublic = (script (r', j) x).toPublic) :
      FreeForms (ofScript p script merge)
  /-- A check that reads only the statement. -/
  | checkIf (on : Bool) (name : String) (ok : R × J → σ → Bool)
      (h : ∀ (r r' : R) (j : J), ok (r, j) = ok (r', j)) : FreeForms (checkIf on name ok)
  /-- A sequence of stages built from such forms. -/
  | andThen {a b : RawStep (R × J) B σ} : FreeForms a → FreeForms b → FreeForms (andThen a b)

/-- **`t'` is the lift of `t` beside `E` along route-free forms.** This is `AuxLift` with the
route law asked of each script and check. -/
inductive FreeLift : RawStep (R × J) B σ → RawStep (R × J) (B.sum E) σ → Prop
  /-- The empty stage lifts to the empty stage. -/
  | pass : FreeLift pass pass
  /-- A script whose public part ignores the route lifts to the script run beside `E`. -/
  | ofScript {Y : Type} (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
      (script : R × J → σ → Choreo .oracle (.base B) B Unit Unit Y p)
      (merge : σ → Y → σ)
      (h : ∀ (r r' : R) (j : J) (x : σ),
        (script (r, j) x).toPublic = (script (r', j) x).toPublic) :
      FreeLift (ofScript p script merge)
        (ofScript p (fun i x => auxScript E (script i x)) merge)
  /-- A check that reads only the statement lifts to the same check. -/
  | checkIf (on : Bool) (name : String) (ok : R × J → σ → Bool)
      (h : ∀ (r r' : R) (j : J), ok (r, j) = ok (r', j)) :
      FreeLift (checkIf on name ok) (checkIf on name ok)
  /-- A sequence lifts to the sequence of the lifts. -/
  | andThen {a b : RawStep (R × J) B σ} {a' b' : RawStep (R × J) (B.sum E) σ} :
      FreeLift a a' → FreeLift b b' → FreeLift (andThen a b) (andThen a' b')

variable {E}

/-- **A stage with route-free forms has a lift along them**, and the lift is built from the
four forms. -/
theorem FreeForms.exists_freeLift {t : RawStep (R × J) B σ} (h : t.FreeForms) :
    ∃ t' : RawStep (R × J) (B.sum E) σ, t'.Continues ∧ FreeLift E t t' := by
  induction h with
  | pass => exact ⟨_, .pass, .pass⟩
  | ofScript p script merge h =>
    exact ⟨_, .ofScript p (fun i x => auxScript E (script i x)) merge,
      .ofScript p script merge h⟩
  | checkIf on name ok h => exact ⟨_, .checkIf on name ok, .checkIf on name ok h⟩
  | andThen _ _ iha ihb =>
    obtain ⟨a', ca, la⟩ := iha
    obtain ⟨b', cb, lb⟩ := ihb
    exact ⟨_, .andThen ca cb, .andThen la lb⟩

/-- A lift along route-free forms is a lift. -/
theorem FreeLift.auxLift {t : RawStep (R × J) B σ} {t' : RawStep (R × J) (B.sum E) σ}
    (h : FreeLift E t t') : AuxLift E t t' := by
  induction h with
  | pass => exact .pass
  | ofScript p script merge _ => exact .ofScript p script merge
  | checkIf on name ok _ => exact .checkIf on name ok
  | andThen _ _ iha ihb => exact .andThen iha ihb

/-- **A lift along route-free forms ignores the route.** At two routes and one statement, before
two rests over `B.sum E` with the same public part at every value, the lift has the same public
part: each lifted script has the public part of the script, moved to `B.sum E`. -/
theorem FreeLift.routeFree {t : RawStep (R × J) B σ} {t' : RawStep (R × J) (B.sum E) σ}
    (h : FreeLift E t t') (r r' : R) (j : J) (x : σ) (q : OracleProtocolSpec)
    (k k' : σ → Rest (B.sum E) q) (hk : ∀ y, (k y).toPublic = (k' y).toPublic) :
    (t'.run (r, j) x q k).toPublic = (t'.run (r', j) x q k').toPublic := by
  induction h generalizing x q k k' with
  | pass => exact hk x
  | ofScript p script merge h =>
    change ((auxScript E (script (r, j) x)).bind fun y => k (merge x y)).toPublic =
      ((auxScript E (script (r', j) x)).bind fun y => k' (merge x y)).toPublic
    rw [Choreo.toPublic_bind, Choreo.toPublic_bind, toPublic_auxScript_congr E (h r r' j x)]
    simp only [hk]
  | checkIf on name ok h =>
    change (if on then Choreo.check name (ok (r, j) x) (k x) else k x).toPublic =
      (if on then Choreo.check name (ok (r', j) x) (k' x) else k' x).toPublic
    rw [h r r' j]
    cases on
    · exact hk x
    · simp only [ite_true, Choreo.check, Choreo.toPublic, hk x]
  | andThen _ _ iha ihb => exact iha x _ _ _ fun y => ihb y q k k' hk

end RawStep

namespace Step

/-- **The stage is built from forms that ignore the route** (`RawStep.FreeForms`). -/
def FreeForms (t : Step (R × J) B σ) : Prop :=
  t.toRawStep.FreeForms

/-- The empty stage has route-free forms. -/
theorem freeForms_pass : (pass : Step (R × J) B σ).FreeForms :=
  RawStep.FreeForms.pass

/-- A script whose public part ignores the route is a stage with route-free forms. -/
theorem freeForms_ofScript {Y : Type} (p : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges p]
    (script : R × J → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (h : ∀ (r r' : R) (j : J) (x : σ),
      (script (r, j) x).toPublic = (script (r', j) x).toPublic) :
    (ofScript p script merge).FreeForms :=
  RawStep.FreeForms.ofScript p script merge h

/-- A check that reads only the statement is a stage with route-free forms. -/
theorem freeForms_checkIf (on : Bool) (name : String) {ok : R × J → σ → Bool}
    (h : ∀ (r r' : R) (j : J), ok (r, j) = ok (r', j)) :
    (checkIf on name ok : Step (R × J) B σ).FreeForms :=
  RawStep.FreeForms.checkIf on name ok h

/-- Two stages with route-free forms, in sequence, have route-free forms. -/
theorem FreeForms.andThen {a b : Step (R × J) B σ} (ha : a.FreeForms) (hb : b.FreeForms) :
    (a.andThen b).FreeForms :=
  RawStep.FreeForms.andThen ha hb

/-- A guarded stage with route-free forms has route-free forms, whatever the guard. -/
theorem FreeForms.when (c : Bool) {a : Step (R × J) B σ} (ha : a.FreeForms) :
    (when c a).FreeForms := by
  cases c
  · exact freeForms_pass
  · exact ha

/-- **A list of stages with route-free forms, in sequence, has route-free forms.** -/
theorem freeForms_chain :
    ∀ steps : List (Step (R × J) B σ), (∀ a ∈ steps, a.FreeForms) →
      (chain steps).FreeForms
  | [], _ => freeForms_pass
  | a :: rest, h =>
    FreeForms.andThen (h a List.mem_cons_self)
      (freeForms_chain rest fun b mem => h b (List.mem_cons_of_mem a mem))

open Classical in
/-- **A step run beside `E`, along route-free forms when it has them.** When the stage is built
from route-free forms, this is the lift along those forms; otherwise it is `liftAux`. Either way
it is a lift (`auxLift_liftAuxFree`). -/
def liftAuxFree (t : Step (R × J) B σ) : Step (R × J) (B.sum E) σ :=
  if h : t.FreeForms then
    { toRawStep := Classical.choose (h.exists_freeLift (E := E))
      continues := (Classical.choose_spec (h.exists_freeLift (E := E))).1 }
  else t.liftAux E

/-- `liftAuxFree` is a lift, so every certificate of the stage is one of it. -/
theorem auxLift_liftAuxFree (t : Step (R × J) B σ) : t.AuxLift (t.liftAuxFree E) := by
  by_cases h : t.FreeForms
  · simp only [liftAuxFree, h, ↓reduceDIte]
    exact (Classical.choose_spec (h.exists_freeLift (E := E))).2.auxLift
  · simp only [liftAuxFree, h, ↓reduceDIte]
    exact auxLift_liftAux t

/-- **A stage with route-free forms, run beside `E`, ignores the route.** -/
theorem routeFree_liftAuxFree {t : Step (R × J) B σ} (h : t.FreeForms) :
    (t.liftAuxFree E).RouteFree := by
  simp only [liftAuxFree, h, ↓reduceDIte]
  exact (Classical.choose_spec (h.exists_freeLift (E := E))).2.routeFree

end Step

/-- **The call of an add-on's exchange has route-free forms.** It is one script, whose public
part is the same at every route (`StageExchange.public_eq`). -/
theorem AddonCall.step_freeForms (c : AddonCall R J B σ) : c.step.FreeForms :=
  Step.freeForms_ofScript (u := c.uniform) c.spec _ c.merge fun r r' j x =>
    (c.exchange j x).public_eq r r'

/-- **The add-on stages have route-free forms** when the image and advice stages do. Each
add-on stage is a chain of guarded calls. -/
theorem slotExtensions_freeForms (calls : Addon → ExchangePosition → AddonCall R J B σ)
    (facts : DerivedFacts) (s : Shape) (other : Extensions (R × J) B σ)
    (forms : ∀ st, (other st).FreeForms) (st : Stage) :
    (slotExtensions calls facts s other st).FreeForms := by
  unfold slotExtensions
  split
  · refine Step.freeForms_chain _ fun x mem => ?_
    obtain ⟨⟨a, p⟩, -, rfl⟩ := List.mem_map.1 mem
    exact Step.FreeForms.when _ (calls a p).step_freeForms
  · exact forms st

end BinaryJoltQed.Piop.Composition.Full.Schedule
