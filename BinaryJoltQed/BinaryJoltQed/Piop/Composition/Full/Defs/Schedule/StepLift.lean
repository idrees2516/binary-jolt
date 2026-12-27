import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Step
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.OnHost

/-!
# A stage on the host's bundle, run beside an added oracle

The BitZ front commits the auxiliary payload after its prime and bit query
(`crates/binary-jolt-verifier/src/bitz/front.rs:439`). Every later stage then runs on the host's
committed oracles `B` with the payload `E` beside them, the bundle `B.sum E`. A stage that does
not read the payload is the stage at `B`, run on the left part of the data, and it hands the
payload on unchanged.

A `Step` cannot be lifted from its run alone: the run takes a rest over `B`, and a rest over
`B.sum E` reads the payload, so it is not a rest over `B`. A step is built from four forms
(`RawStep.Continues`), and each form lifts: the empty stage and a named check stay as they are,
and a script runs on the left part and ends with its output beside the payload
(`auxScript`). `RawStep.AuxLift` is the lift on the forms. Because `Continues` is a
proposition, the lift of a given step is chosen from the proof that it exists
(`Step.liftAux`), and every statement about it goes through `AuxLift`.

## Main definitions

* `auxScript`: a script on `B` run on the left part of `B.sum E`, keeping the right part.
* `RestAgree`: a rest over `B.sum E` and a rest over `B` evaluate alike at payload data `e`.
* `RawStep.AuxLift`: `t'` is the lift of `t`, form by form.
* `Step.liftAux`: a lift of a step.

## Main statements

* `eval_auxScript`: the lifted script evaluates as the script on the left part, then hands on
  the payload data.
* `RawStep.AuxLift.normal`: a lift has the stage's wire and draws, and its run at `(d, e)`
  evaluates as the stage's run at `d`, for rests that agree at `e`.
* `Step.auxLift_liftAux`, and the closure of `AuxLift` under sequencing, guards and lists.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction

variable {I : Type} {B : OracleBundle} {σ Y : Type} (E : OracleBundle)

/-- **Data of the added oracle, fixed.** The map reads the host's bundle `B` as `B.sum E` with
the right part fixed to `e`. Queries to the right part are answered from `e` directly. -/
def auxFix (e : E.Data) : OracleMap B (B.sum E) where
  f d := (d, e)
  impl := ⟨fun
    | .inl q => liftM (B.spec.query q)
    | .inr q => pure (E.answer e q)⟩
  law _ q := by
    rcases q with q | q <;> rfl

/-- The glue that ends a lifted script: the script's output on the left, the input's right
part, the added oracle, on the right. -/
def auxGlue (B : OracleBundle) : OracleMap ((B.sum E).sum B) (B.sum E) :=
  (OracleMap.snd (B.sum E) B).pair ((OracleMap.snd B E).comp (OracleMap.fst (B.sum E) B))

/-- **A script on the host's bundle, run beside the added oracle.** The script reads the left
part of `B.sum E`, and its run ends with its output bundle on the left and the input's right part
on the right. Its wire, checks and output statement are those of the script. -/
def auxScript {p : OracleProtocolSpec} (s : Choreo .oracle (.base B) B Unit Unit Y p) :
    Choreo .oracle (.base (B.sum E)) (B.sum E) Unit Unit Y p :=
  Integer.onHostJoin (OracleMap.fst B E) (auxGlue E B) s

/-- The lifted script at `(d, e)` has the checks and output statement of the script at `d`, and
ends with the script's output data beside `e`. -/
theorem eval_auxScript {p : OracleProtocolSpec} (s : Choreo .oracle (.base B) B Unit Unit Y p)
    (d : B.Data) (e : E.Data) (tr : Generic.Transcript oracleRoles p) :
    (auxScript E s).eval (d, e) tr = ((s.eval d tr).1, (s.eval d tr).2.1, ((s.eval d tr).2.2, e)) :=
  Integer.eval_onHostJoin (OracleMap.fst B E) (auxGlue E B) s (d, e) tr

/-- **Two rests that evaluate alike at the payload data `e`.** On every host data `d` and
transcript, the rest `k'` over `B.sum E` at `(d, e)` has the checks, output and output data of
the rest `k` over `B` at `d`. -/
def RestAgree {q : OracleProtocolSpec} (e : E.Data) (k' : Rest (B.sum E) q) (k : Rest B q) :
    Prop :=
  ∀ d tr, k'.eval (d, e) tr = k.eval d tr

/-- A rest over `B`, read through `fst`, agrees with itself at every payload data. -/
theorem restAgree_mapBundle {q : OracleProtocolSpec} (e : E.Data) (k : Rest B q) :
    RestAgree E e (k.mapBundle (c' := .base (B.sum E)) (OracleMap.fst B E)) k := fun d tr =>
  Choreo.eval_mapBundle (c := .base B) (c' := .base (B.sum E)) k (OracleMap.fst B E) (d, e) tr

/-- A rest over `B.sum E`, read with the payload fixed to `e`, agrees with itself at `e`. -/
theorem restAgree_auxFix {q : OracleProtocolSpec} (e : E.Data) (k' : Rest (B.sum E) q) :
    RestAgree E e k' (k'.mapBundle (c' := .base B) (auxFix E e)) := fun d tr =>
  (Choreo.eval_mapBundle (c := .base (B.sum E)) (c' := .base B) k' (auxFix E e) d tr).symm

/-- A script run beside the added oracle, then a rest, agrees with the script, then a rest, when
the two rests agree at every output. -/
theorem restAgree_bind {p q : OracleProtocolSpec} (s : Choreo .oracle (.base B) B Unit Unit Y p)
    (e : E.Data) (k' : Y → Rest (B.sum E) q) (k : Y → Rest B q)
    (hk : ∀ y, RestAgree E e (k' y) (k y)) :
    RestAgree E e ((auxScript E s).bind k') (s.bind k) := by
  intro d tr
  obtain ⟨tr₁, tr₂, rfl⟩ :
      ∃ tr₁ tr₂, tr = Generic.Transcript.append p (fun _ => q) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split p (fun _ => q) tr).symm⟩
  rw [Choreo.eval_bind, Choreo.eval_bind, eval_auxScript]
  generalize s.eval d tr₁ = r
  obtain ⟨cs, y, d'⟩ := r
  dsimp only
  rw [hk y d' tr₂]

/-- A named check before two rests that agree keeps them agreeing. -/
theorem restAgree_check {q : OracleProtocolSpec} (e : E.Data) (name : String) (b : Bool)
    {k' : Rest (B.sum E) q} {k : Rest B q} (hk : RestAgree E e k' k) :
    RestAgree E e (Choreo.check name b k') (Choreo.check name b k) := fun d tr => by
  rw [Choreo.eval_check, Choreo.eval_check, hk d tr]

namespace RawStep

/-- **`t'` is the lift of the stage `t` beside the added oracle `E`**, form by form: the empty
stage and a named check stay as they are, a script becomes `auxScript` of the script, and a
sequence becomes the sequence of the lifts. -/
inductive AuxLift : RawStep I B σ → RawStep I (B.sum E) σ → Prop
  /-- The empty stage lifts to the empty stage. -/
  | pass : AuxLift pass pass
  /-- A script lifts to the script run beside the added oracle. -/
  | ofScript {Y : Type} (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
      (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
      AuxLift (ofScript p script merge) (ofScript p (fun i x => auxScript E (script i x)) merge)
  /-- A named check lifts to the same check. -/
  | checkIf (on : Bool) (name : String) (ok : I → σ → Bool) :
      AuxLift (checkIf on name ok) (checkIf on name ok)
  /-- A sequence lifts to the sequence of the lifts. -/
  | andThen {a b : RawStep I B σ} {a' b' : RawStep I (B.sum E) σ} :
      AuxLift a a' → AuxLift b b' → AuxLift (andThen a b) (andThen a' b')

variable {E}

/-- **Every stage built from the four forms has a lift that is built from them too.** -/
theorem Continues.exists_auxLift {t : RawStep I B σ} (h : t.Continues) :
    ∃ t' : RawStep I (B.sum E) σ, t'.Continues ∧ AuxLift E t t' := by
  induction h with
  | pass => exact ⟨RawStep.pass, .pass, .pass⟩
  | ofScript p script merge =>
    exact ⟨_, .ofScript p (fun i x => auxScript E (script i x)) merge, .ofScript p script merge⟩
  | checkIf on name ok => exact ⟨_, .checkIf on name ok, .checkIf on name ok⟩
  | andThen _ _ iha ihb =>
    obtain ⟨a', ca, la⟩ := iha
    obtain ⟨b', cb, lb⟩ := ihb
    exact ⟨_, .andThen ca cb, .andThen la lb⟩

/-- **The evaluation law of a lift.** A lift `t'` of `t` has the wire and the draws of `t`. Its
run at the payload data `e` agrees with the run of `t`, whenever the rests agree at `e` at every
value they start from. -/
theorem AuxLift.normal {t : RawStep I B σ} {t' : RawStep I (B.sum E) σ} (h : AuxLift E t t') :
    ∃ run' : I → σ → ∀ q, (σ → Rest (B.sum E) q) → Rest (B.sum E) (t.wire q),
      t' = { wire := t.wire, uniform := t.uniform, run := run' } ∧
      ∀ (e : E.Data) i x q (k' : σ → Rest (B.sum E) q) (k : σ → Rest B q),
        (∀ y, RestAgree E e (k' y) (k y)) → RestAgree E e (run' i x q k') (t.run i x q k) := by
  induction h with
  | pass => exact ⟨_, rfl, fun _ _ x _ _ _ hk => hk x⟩
  | ofScript p script merge =>
    exact ⟨_, rfl, fun e i x q k' k hk =>
      restAgree_bind E (script i x) e _ _ fun y => hk (merge x y)⟩
  | checkIf on name ok =>
    refine ⟨_, rfl, fun e i x q k' k hk => ?_⟩
    cases on
    · exact hk x
    · exact restAgree_check E e name (ok i x) (hk x)
  | andThen _ _ iha ihb =>
    obtain ⟨ra, rfl, la⟩ := iha
    obtain ⟨rb, rfl, lb⟩ := ihb
    exact ⟨_, rfl, fun e i x q k' k hk =>
      la e i x _ _ _ fun y => lb e i y q k' k hk⟩

end RawStep

namespace Step

variable {E}

/-- **`t'` is the lift of the step `t` beside the added oracle `E`** (`RawStep.AuxLift`). -/
def AuxLift (t : Step I B σ) (t' : Step I (B.sum E) σ) : Prop :=
  RawStep.AuxLift E t.toRawStep t'.toRawStep

variable (E) in
/-- **A step on the host's bundle, run beside the added oracle `E`.** Each script of the step
runs on the left part and hands the right part on; each check and the order stay as they are.
It is one lift built from the same four forms, chosen from the proof that one exists. -/
def liftAux (t : Step I B σ) : Step I (B.sum E) σ where
  toRawStep := Classical.choose (t.continues.exists_auxLift (E := E))
  continues := (Classical.choose_spec (t.continues.exists_auxLift (E := E))).1

/-- `liftAux` is a lift. -/
theorem auxLift_liftAux (t : Step I B σ) : t.AuxLift (t.liftAux E) :=
  (Classical.choose_spec (t.continues.exists_auxLift (E := E))).2

/-- The empty stage lifts to the empty stage. -/
theorem AuxLift.pass : (pass : Step I B σ).AuxLift (pass : Step I (B.sum E) σ) :=
  RawStep.AuxLift.pass

/-- A sequence of lifts is a lift of the sequence. -/
theorem AuxLift.andThen {a b : Step I B σ} {a' b' : Step I (B.sum E) σ} (ha : a.AuxLift a')
    (hb : b.AuxLift b') : (a.andThen b).AuxLift (a'.andThen b') :=
  RawStep.AuxLift.andThen ha hb

/-- A guarded lift is a lift of the guarded stage. -/
theorem AuxLift.when (c : Bool) {a : Step I B σ} {a' : Step I (B.sum E) σ} (ha : a.AuxLift a') :
    (when c a).AuxLift (when c a') := by
  cases c
  · exact AuxLift.pass
  · exact ha

/-- **A list of lifts in sequence is a lift of the list.** -/
theorem AuxLift.chain : ∀ (steps : List (Step I B σ)) (steps' : List (Step I (B.sum E) σ)),
    List.Forall₂ AuxLift steps steps' → (chain steps).AuxLift (chain steps')
  | [], [], .nil => AuxLift.pass
  | _ :: rest, _ :: rest', .cons h hs => AuxLift.andThen h (AuxLift.chain rest rest' hs)

end Step

end BinaryJoltQed.Piop.Composition.Full.Schedule
