import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledView

/-!
# On an honest run, the run-view host's honest view is the run's reading

`Host.scheduledWithRunView` reads its honest view from the honest run of the full schedule
(`scheduledRunView`). The view has two cases. The first is the reading of an outcome of the run.
The second covers a transcript that no outcome of the run reads, and only keeps the view total
(`Host.honestView_exists`).

This file shows that the second case never arises along a run. At a transcript that some outcome
reads, the view holds of `v` and `t'` exactly when some outcome reads `t`, `v` and `t'` at that
position. In particular, at the transcript that an outcome reads before a step, the view holds
exactly of the readings of the honest run.

## Main results

* `scheduledRunView_iff_of_reached`: at a transcript some outcome reads, the view is a reading.
* `Host.scheduledWithRunView_honestView_iff`: at the transcript an outcome reads before a step,
  the host's honest view holds exactly of the run's readings there.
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
  (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)

/-- **At a transcript that the honest run reaches, the view read from the run is a reading.**
Take the input `x`, the witness `w` and the position `p`. Suppose some outcome of the honest run
reads `t` before the step at `p` (`reached`). Then the view goes from `t` through `v` to `t'`
exactly when some outcome reads `t`, `v` and `t'` at `p`.

The premise `reached` rules out the second case of `scheduledRunView`. That case asks that no
outcome reads `t`, which `reached` contradicts.

The reading is `scheduledReading` at the cuts `scheduledCut`. The run is the honest prover's run
of `fullRemaining` on the honest commitment.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduledRunView_iff_of_reached (s : Shape) (x : FullInput s)
    (w : Spec.Full.Epoch1.Witness s) (p : HostPosition) (t : H.Transcript s)
    (reached : ∃ obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => fullRemaining (facts s) s (batches s) (ext s) (H.honestRoute s x w, x.1))
      () (H.commit s x w) ()),
      ((scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
        expose).read s x.1 obs.1 p).1 = t)
    (v : H.Draws s p) (t' : H.Transcript s) :
    scheduledRunView H σ facts batches ext hostFree extFree decode expose s x w p t v t' ↔
      ∃ obs ∈ support (Choreo.jointRun
        (fun (_ : Unit) =>
          fullRemaining (facts s) s (batches s) (ext s) (H.honestRoute s x w, x.1))
        () (H.commit s x w) ()),
        (scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
          expose).read s x.1 obs.1 p = (t, v, t') := by
  constructor
  · rintro ⟨obs, mem, next, before | unreached⟩
    · exact ⟨obs, mem, Prod.ext before next⟩
    · obtain ⟨obs', mem', eq⟩ := reached
      exact absurd eq (unreached obs' mem')
  · rintro ⟨obs, mem, eq⟩
    exact ⟨obs, mem, by rw [eq], Or.inl (by rw [eq])⟩

/-- **Along an honest run, the run-view host's honest view is the run's reading.** Take an
outcome `obs` of the honest run of the run-view host, and a position `p`. Let `t` be the
transcript that `obs` reads before the step at `p`. Then the host's honest view goes from `t`
through `v` to `t'` exactly when some outcome of the run reads `t`, `v` and `t'` at `p`.

So the view's second case, for a transcript no outcome reads, never arises here: `obs` reads
`t`. The view relates `t` to the readings of every outcome through `t`, not only of `obs`.
Two outcomes may agree before the step and draw different challenges at it.

Read the run as the joint run of the host's verifier at its honest route, on its honest
commitment. The reading is `scheduledRunReading`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Host.scheduledWithRunView_honestView_iff (s : Shape) (x : FullInput s)
    (w : Spec.Full.Epoch1.Witness s) (p : HostPosition)
    (obs) (mem : obs ∈ support (Choreo.jointRun (fun (_ : Unit) =>
      (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).remaining
        s (H.honestRoute s x w) x.1) () (H.commit s x w) ()))
    (v : H.Draws s p) (t' : H.Transcript s) :
    (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).HonestView
        s x w p ((scheduledRunReading H σ facts batches ext hostFree extFree decode
          expose).read s x.1 obs.1 p).1 v t' ↔
      ∃ obs' ∈ support (Choreo.jointRun (fun (_ : Unit) =>
        (H.scheduledWithRunView σ facts batches ext hostFree extFree decode
          expose).remaining s (H.honestRoute s x w) x.1) () (H.commit s x w) ()),
        (scheduledRunReading H σ facts batches ext hostFree extFree decode expose).read s
          x.1 obs'.1 p =
          (((scheduledRunReading H σ facts batches ext hostFree extFree decode
            expose).read s x.1 obs.1 p).1, v, t') :=
  scheduledRunView_iff_of_reached H σ facts batches ext hostFree extFree decode expose s x
    w p _ ⟨obs, mem, rfl⟩ v t'

end BinaryJoltQed.Piop.Composition.Full
