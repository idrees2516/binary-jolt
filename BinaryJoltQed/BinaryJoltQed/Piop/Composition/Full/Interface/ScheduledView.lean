import BinaryJoltQed.Piop.Composition.Full.Interface.TranscriptSplit

/-!
# The honest view of the scheduled host

`HonestViewProjects` asks that every reading of an honest run is an honest view. For the
scheduled host the reading is the split at the stages (`scheduledReading`). At the cuts
`scheduledCut` its laws hold (`scheduledCut_laws`).

`Host.scheduled` keeps the honest view of the host it is given. For that host the views remain a
premise (`ScheduledViewsHonest`). This file also builds the scheduled host whose honest view is
read from the honest run of the full schedule (`Host.scheduledWithRunView`). Its view projects by
construction, and it always continues because the run always has an outcome.

## Main definitions

* `ScheduledViewsHonest`: every reading of an honest run of the full schedule is an honest view
  of the given host.
* `scheduledRunView`: the honest view read from the honest run of the full schedule.
* `Host.scheduledWithRunView`: the scheduled host with that honest view.

## Main results

* `scheduled_honestViewProjects`: with lawful cuts and that premise, the scheduled host's honest
  view projects.
* `Host.remaining_support_nonempty`: every run of the verifier has an outcome.
* `scheduledWithRunView_honestViewProjects`: the view read from the run projects.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Choreo OracleComp
open Spec.Full.Epoch1 (Shape)
open Schedule

variable (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)

/-- **Every reading of an honest run of the full schedule is an honest view of `H`.** Take an
honest input `x` with witness `w`. Run the honest prover on its route with the full verifier
`fullRemaining`, on the honest commitment. At every outcome and position `p`, the stage reading
of the outcome's transcript is an honest view of `H`.

This is the premise that remains for `Host.scheduled`, which copies the honest view of `H`.
Nothing in the schedule proves it. `Host.scheduledWithRunView` needs no such premise.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def ScheduledViewsHonest (cut : HostPosition → ℕ × ℕ)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p) : Prop :=
  let R := scheduledReading H σ facts batches ext hostFree extFree cut decode expose
  ∀ s (x : H.Input s) (w : H.Witness s), H.HonestInput s x w →
    ∀ obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => fullRemaining (facts s) s (batches s) (ext s) (H.honestRoute s x w, x.1))
      () (H.commit s x w) ()),
    ∀ p, H.HonestView s x w p (R.read s x.1 obs.1 p).1 (R.read s x.1 obs.1 p).2.1
      (R.read s x.1 obs.1 p).2.2

/-- **The scheduled host's honest view projects** onto its stage reading. The reading obeys its
laws (`scheduledReading_laws` gives them from ordered cuts and a decoder that starts right). The
views of the honest run are honest views of `H` (`ScheduledViewsHonest`). -/
theorem scheduled_honestViewProjects (cut : HostPosition → ℕ × ℕ)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)
    (laws : (scheduledReading H σ facts batches ext hostFree extFree cut decode
      expose).Laws)
    (views : ScheduledViewsHonest H σ facts batches ext hostFree extFree cut decode
      expose) :
    HonestViewProjects (H.scheduled σ facts batches ext hostFree extFree)
      (scheduledReading H σ facts batches ext hostFree extFree cut decode expose) :=
  ⟨laws, views⟩

/-! ### The honest view read from the run -/

/-- **Every run of the verifier after the commitments has an outcome.** Every challenge of the
wire has a uniform sampler, so its type has an element. Every prover coin is a number below a
bound. So the run of the honest prover with `remaining` reaches some outcome. -/
theorem Host.remaining_support_nonempty (G : Host) (s : Shape) (r : G.Route s)
    (i : PublicStatement s) (d : (G.Bundle s).Data) :
    (support (Choreo.jointRun (fun (_ : Unit) => G.remaining s r i) () d ())).Nonempty := by
  have : ∀ n,
      Nonempty ((unifSpec + challengeSpec Choreo.Mode.oracle.roles (G.wire s)).Range n) := by
    rintro (k | n)
    · exact ⟨(0 : Fin (k + 1))⟩
    · exact (inferInstance : Nonempty ((challengeSpec oracleRoles (G.wire s)).Range n))
  exact OracleComp.support_nonempty _

variable (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)

/-- **The honest view read from the honest run of the full schedule.** On the input `x` with
witness `w`, at the position `p`, the host may go from `t`, expose `v` and reach `t'` when some
outcome of the honest run reads `v` and `t'` at `p`, and either

* the same outcome reads `t` before the step at `p`, or
* no outcome reads `t` there.

The reading is `scheduledReading` at the cuts `scheduledCut`. The second case only keeps the view
total: a transcript that no honest run reaches still has a next view (`Host.honestView_exists`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def scheduledRunView (s : Shape) (x : FullInput s) (w : Spec.Full.Epoch1.Witness s)
    (p : HostPosition) (t : H.Transcript s) (v : H.Draws s p) (t' : H.Transcript s) : Prop :=
  let R := scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
    expose
  let run := Choreo.jointRun
    (fun (_ : Unit) => fullRemaining (facts s) s (batches s) (ext s) (H.honestRoute s x w, x.1))
    () (H.commit s x w) ()
  ∃ obs ∈ support run, (R.read s x.1 obs.1 p).2 = (v, t') ∧
    ((R.read s x.1 obs.1 p).1 = t ∨ ∀ obs' ∈ support run, (R.read s x.1 obs'.1 p).1 ≠ t)

/-- **The view read from the run always continues.** Some outcome of the honest run reads `t`
at `p`, and its next view is honest. Otherwise any outcome gives one. The run has an outcome
(`Host.remaining_support_nonempty`). -/
theorem scheduledRunView_exists (s : Shape) (x : FullInput s) (w : Spec.Full.Epoch1.Witness s)
    (p : HostPosition) (t : H.Transcript s) :
    ∃ v t', scheduledRunView H σ facts batches ext hostFree extFree decode expose s x w p
      t v t' := by
  by_cases reached : ∃ obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => fullRemaining (facts s) s (batches s) (ext s) (H.honestRoute s x w, x.1))
      () (H.commit s x w) ()),
      ((scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
        expose).read s x.1 obs.1 p).1 = t
  · obtain ⟨obs, mem, eq⟩ := reached
    exact ⟨_, _, obs, mem, rfl, Or.inl eq⟩
  · obtain ⟨obs, mem⟩ := Host.remaining_support_nonempty
      (H.scheduled σ facts batches ext hostFree extFree) s (H.honestRoute s x w) x.1
      (H.commit s x w)
    exact ⟨_, _, obs, mem, rfl, Or.inr fun obs' mem' eq => reached ⟨obs', mem', eq⟩⟩

/-- **The scheduled host whose honest view is read from its run.** It is `Host.scheduled`, with
the honest view `scheduledRunView` in place of the view of `H`. So its honest view contains
every reading of an honest run (`scheduledWithRunView_honestViewProjects`). -/
def Host.scheduledWithRunView : Host :=
  { H.scheduled σ facts batches ext hostFree extFree with
    HonestView := scheduledRunView H σ facts batches ext hostFree extFree decode expose
    honestView_exists := fun s x w _ p t =>
      scheduledRunView_exists H σ facts batches ext hostFree extFree decode expose s x w p
        t }

/-- **The stage reading of the scheduled host whose view is read from its run.** It is
`scheduledReading` at the cuts `scheduledCut`. -/
def scheduledRunReading :
    HostReading
      (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose) :=
  let R := scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
    expose
  ⟨R.log, R.cut, R.decode, R.expose⟩

/-- **The honest view of the scheduled host read from its run projects.** The reading obeys its
laws when the decoder maps no stages to the start transcript (`scheduledCut_laws`). Every reading
of an honest run is an honest view by the definition of `scheduledRunView`. -/
theorem scheduledWithRunView_honestViewProjects (start : ∀ s i, decode s i [] = H.start s i) :
    HonestViewProjects (H.scheduledWithRunView σ facts batches ext hostFree extFree decode
      expose)
      (scheduledRunReading H σ facts batches ext hostFree extFree decode expose) where
  laws :=
    let l := scheduledCut_laws H σ facts batches ext hostFree extFree decode expose start
    ⟨l.log_injective, l.cut_le_length, l.start, l.cut_mono, l.chain⟩
  honest _ _ _ _ obs mem _ := ⟨obs, mem, rfl, Or.inl rfl⟩

end BinaryJoltQed.Piop.Composition.Full
