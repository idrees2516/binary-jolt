import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledTransfer

/-!
# The stage reading and honest views of the run-view host

Every result about the full verifier uses one host, `Host.scheduledWithRunView`. This file gives
the stage reading of that host and its laws, at any cuts. These are the forms to use. The forms
over `Host.scheduled` in `TranscriptSplit.lean` and `ScheduledView.lean` remain for their
current users.

The run-view host has the wire, start transcript and verifier of `Host.scheduled`
(`Host.scheduledWithRunView_eq_scheduled`). So a reading of one is a reading of the other, and
its laws carry over unchanged.

The honest views differ. `Host.scheduled` keeps the honest view of `H`, so its views of an
honest run are a premise (`ScheduledViewsHonest`). The run-view host reads its honest view from
the run at the cuts `scheduledCut`. So at those cuts its views are honest with no premise
(`scheduledRunViewsHonest`). At other cuts they remain a premise (`ScheduledRunViewsHonest`).

## Main definitions

* `scheduledRunViewReading`: the stage reading of the run-view host, at given cuts.
* `ScheduledRunViewsHonest`: every reading of an honest run is an honest view of that host.

## Main results

* `scheduledRunViewReading_laws`: the reading obeys its laws when its cuts are ordered.
* `scheduledRunViewCut_laws`: the reading at `scheduledCut` obeys its laws.
* `scheduledRunViewsHonest`: at `scheduledCut`, the views of an honest run are honest.
* `scheduledRunView_honestViewProjects`: with lawful cuts and honest views, the honest view
  projects onto the reading.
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

/-- **The stage reading of the run-view host, at the cuts `cut`.** This is the form to use. It
is `scheduledReading` read as a reading of `Host.scheduledWithRunView`. The log of a transcript is
the moves of each stage of the body, then of the closing script. At `scheduledCut` it is
`scheduledRunReading` (`scheduledRunViewReading_scheduledCut`). -/
def scheduledRunViewReading (cut : HostPosition → ℕ × ℕ) :
    HostReading
      (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose) :=
  let R := scheduledReading H σ facts batches ext hostFree extFree cut decode expose
  ⟨R.log, R.cut, R.decode, R.expose⟩

/-- **At `scheduledCut` the reading is `scheduledRunReading`**, by definition. -/
theorem scheduledRunViewReading_scheduledCut :
    scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose
        scheduledCut =
      scheduledRunReading H σ facts batches ext hostFree extFree decode expose :=
  rfl

/-- **The stage reading of the run-view host obeys its laws.** This is the form to use of
`scheduledReading_laws`. The premises are the same.

* `cut_le`: every step ends inside the stage table, which has one entry per body stage and the
  closing script.
* `cut_mono`, `chain`: the steps are in order.
* `start`: the stages before the first step decode to the start transcript. -/
theorem scheduledRunViewReading_laws (cut : HostPosition → ℕ × ℕ)
    (cut_le : ∀ p, (cut p).2 ≤ Stage.body.length + 1)
    (cut_mono : ∀ p, (cut p).1 ≤ (cut p).2)
    (chain : ∀ p q, p.next? = some q → (cut p).2 ≤ (cut q).1)
    (start : ∀ s i (l : List StageMoves),
      l.map Sigma.fst =
          (stageWires (facts s) s (batches s) (ext s) ++ [(batches s).closeWire]).take
            (cut .beforeOuter).1 →
        decode s i l = H.start s i) :
    (scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose
      cut).Laws :=
  let l := scheduledReading_laws H σ facts batches ext hostFree extFree cut decode expose
    cut_le cut_mono chain start
  ⟨l.log_injective, l.cut_le_length, l.start, l.cut_mono, l.chain⟩

/-- **The stage reading of the run-view host at `scheduledCut` obeys its laws** when its
decoder maps no stages to the start transcript. This is the form to use of `scheduledCut_laws`.
`startingDecode` gives such a decoder. -/
theorem scheduledRunViewCut_laws (start : ∀ s i, decode s i [] = H.start s i) :
    (scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose
      scheduledCut).Laws :=
  let l := scheduledCut_laws H σ facts batches ext hostFree extFree decode expose start
  ⟨l.log_injective, l.cut_le_length, l.start, l.cut_mono, l.chain⟩

/-- **Every reading of an honest run is an honest view of the run-view host.** This is the form
to use of `ScheduledViewsHonest`. Take an honest input `x` with witness `w`. Run the honest
prover on its route with the full verifier `fullRemaining`, on the honest commitment. At every
outcome and position `p`, the reading at the cuts `cut` is an honest view of the run-view host.

`ScheduledViewsHonest` asks this of the view of `H`. Here the view is the run-view host's own,
`scheduledRunView`. At `scheduledCut` it holds outright (`scheduledRunViewsHonest`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def ScheduledRunViewsHonest (cut : HostPosition → ℕ × ℕ) : Prop :=
  let G := H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose
  let R := scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose cut
  ∀ s (x : G.Input s) (w : G.Witness s), G.HonestInput s x w →
    ∀ obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => fullRemaining (facts s) s (batches s) (ext s) (G.honestRoute s x w, x.1))
      () (G.commit s x w) ()),
    ∀ p, G.HonestView s x w p (R.read s x.1 obs.1 p).1 (R.read s x.1 obs.1 p).2.1
      (R.read s x.1 obs.1 p).2.2

/-- **At `scheduledCut` every reading of an honest run is an honest view of the run-view host.**
Its honest view is defined as those readings (`scheduledRunView`), so no premise remains. -/
theorem scheduledRunViewsHonest :
    ScheduledRunViewsHonest H σ facts batches ext hostFree extFree decode expose
      scheduledCut :=
  fun _ _ _ _ obs mem _ => ⟨obs, mem, rfl, Or.inl rfl⟩

/-- **The run-view host's honest view projects onto its stage reading.** This is the form to use
of `scheduled_honestViewProjects`. The reading obeys its laws (`laws`), and the views of the
honest run are honest (`views`). At `scheduledCut` both hold: see `scheduledRunViewCut_laws`
and `scheduledRunViewsHonest`, or `scheduledWithRunView_honestViewProjects`. -/
theorem scheduledRunView_honestViewProjects (cut : HostPosition → ℕ × ℕ)
    (laws : (scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose
      cut).Laws)
    (views : ScheduledRunViewsHonest H σ facts batches ext hostFree extFree decode expose
      cut) :
    HonestViewProjects
      (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose)
      (scheduledRunViewReading H σ facts batches ext hostFree extFree decode expose cut) :=
  ⟨laws, views⟩

end BinaryJoltQed.Piop.Composition.Full
