import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.Draw

/-!
# A bounded challenge exchange of one add-on

Most of an add-on's work runs inside the shared batches of the verifier. A few steps run on
their own, between two shared batches. Each such step is a short exchange: the prover sends
values, the verifier draws challenges and checks equations. Examples are the registration of a
binary product before `router.slots` and the record phases before `memory.bytecode`.

A `StageExchange` packages one such exchange. It reads the committed oracles, adds no new
oracle, and hands the committed oracles on to the rest of the verifier. A `BundleExchange` may
end with more oracles than it reads, such as a payload it commits. So it has the form that
a stage of the schedule takes. The protocol spec is an index of the type, so the add-on fixes it
before the exchange runs. The prover's private state is `Unit`. A route steers the honest
prover, and the law `public_eq` says that the route changes no public step. An add-on that is
off runs the empty exchange `StageExchange.skip`.

## Main definitions

* `BundleExchange`: the uniform draws and the steps of one exchange over a fixed protocol spec,
  from one oracle bundle to another.
* `StageExchange`: an exchange that ends with the oracles it reads.
* `StageExchange.skip`: the empty exchange with a fixed result.
* `StageExchange.Skips`: an exchange is the empty one.
* `StageExchange.SkipsAt`: an exchange is the empty one and returns the transcript it was given.
* `StageExchange.Completes`: on given committed data and route, the honest prover always passes,
  the committed data is unchanged, and the result satisfies a condition.
* `StageExchange.Reaches`: a result that some honest run of the exchange outputs.

## Main results

* `StageExchange.skip_completes`: the empty exchange completes exactly when its fixed result
  satisfies the condition.
* `StageExchange.Completes.post_of_reaches`: every result of a complete exchange satisfies the
  condition.
* `StageExchange.SkipsAt.reaches_eq`: an exchange that keeps the transcript outputs it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Choreo OracleComp

/-- **One exchange of an add-on between two shared batches, which may add oracles.** The
exchange reads the committed oracles `In`, runs over the fixed protocol spec `spec`, and returns
a value of type `Out` to the later parts of the same add-on. It ends with the oracles `OutB`,
which the rest of the verifier reads: the committed oracles, with the oracles the exchange sends
added, such as the auxiliary payload of the Xbigint front
(`crates/binary-jolt-verifier/src/bitz/front.rs:439`).

* `uniform` says that every challenge of `spec` is a uniform draw.
* `protocol r` gives the prover and verifier steps when the honest prover follows the route
  `r`. The prover's private state is `Unit`, as in every stage of the verifier.
* `public_eq` says that the route changes no challenge, check or result. Only the prover's
  messages differ.

The spec is a type index, not a field. Every value at one shape and position therefore has the
same challenge nodes, whatever the earlier draws were. That lets the ledger price the nodes.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
structure BundleExchange (In OutB : OracleBundle) (R Out : Type) (spec : OracleProtocolSpec) where
  /-- Every challenge of `spec` is a uniform draw. -/
  uniform : Choreo.HasUniformChallenges spec
  /-- The prover and verifier steps on a route. -/
  protocol : R → Choreo .oracle (.base In) OutB Unit Unit Out spec
  /-- The route changes no public step. -/
  public_eq : ∀ r r', (protocol r).toPublic = (protocol r').toPublic

/-- **One exchange of an add-on that hands the committed oracles on unchanged.** It reads the
committed oracles `O`, adds no oracle to them, and ends with `O`, so the rest of the verifier
still reads them. -/
abbrev StageExchange (O : OracleBundle) := BundleExchange O O

namespace StageExchange

variable {O : OracleBundle} {R Out : Type}

/-- **The empty exchange** with result `x`. It sends nothing, draws nothing and checks nothing. It
hands the committed oracles on unchanged. A disabled add-on runs it at every place. -/
def skip (x : Out) : StageExchange O R Out OracleProtocolSpec.done where
  uniform := inferInstance
  protocol _ := Choreo.done x (OracleMap.id O)
  public_eq _ _ := rfl

/-- The exchange `e` is the empty one, with some fixed result. The two types agree only when
`spec` is the empty spec, so the statement uses heterogeneous equality. -/
def Skips {spec : OracleProtocolSpec} (e : StageExchange O R Out spec) : Prop :=
  ∃ x : Out, HEq e (skip (O := O) (R := R) x)

theorem skip_skips (x : Out) : (skip x : StageExchange O R Out _).Skips :=
  ⟨x, HEq.rfl⟩

/-- **The exchange is the empty one and keeps the transcript `t`.** Its fixed result pairs some
value with `t` itself. A disabled add-on's exchange must skip this way. The next step then starts
from the transcript that the step before it produced.

The result type is a pair of a value and a transcript, as for every exchange of an add-on. -/
def SkipsAt {X T : Type} {spec : OracleProtocolSpec} (e : StageExchange O R (X × T) spec)
    (t : T) : Prop :=
  ∃ x : X, HEq e (skip (O := O) (R := R) (x, t))

theorem skip_skipsAt {X T : Type} (x : X) (t : T) :
    (skip (x, t) : StageExchange O R (X × T) _).SkipsAt t :=
  ⟨x, HEq.rfl⟩

/-- An exchange that keeps the transcript is in particular the empty one. -/
theorem SkipsAt.skips {X T : Type} {spec : OracleProtocolSpec} {e : StageExchange O R (X × T) spec}
    {t : T} (h : e.SkipsAt t) : e.Skips :=
  let ⟨x, hx⟩ := h
  ⟨(x, t), hx⟩

/-- **The exchange is complete on the data `d` and route `r` towards `post`.** Run the honest
prover on the route `r` and the verifier together on `d`. Every run ends with the verifier's
acceptance. The committed data at the end is still `d`, and the verifier's result satisfies
`post`. The next exchange reads the same committed data, so the data must not change.

Read `Choreo.PerfectlyComplete` as ArkLib's perfect completeness on the joint run. The input
statement and the prover's state are `Unit`. The condition `post` lets the add-on demand an
honest result. For example, a registered share must equal its true value. -/
def Completes {spec : OracleProtocolSpec} (e : StageExchange O R Out spec) (d : O.Data) (r : R)
    (post : Out → Prop) : Prop :=
  Choreo.PerfectlyComplete (fun (_ : Unit) => e.protocol r) {x | x.1.2 = d}
    {y | y.1.2 = d ∧ post y.1.1}

/-- **The empty exchange completes exactly when its result satisfies the condition.** It has no
check, so its only output is its fixed result. -/
theorem skip_completes (x : Out) (d : O.Data) (r : R) (post : Out → Prop) :
    (skip x : StageExchange O R Out _).Completes d r post ↔ post x := by
  dsimp only [Completes, skip]
  constructor
  · intro h
    have run := h ((), d) () rfl
    change ∀ obs ∈ support ((Choreo.finish (m := .oracle) (c := .base O)
      (OracleMap.id O) (.pure x)).jointRunAux () d true),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1.1.2 = d ∧ post obs.2.1.1.1 at run
    rw [jointRunAux_finish] at run
    exact (run _ ((mem_support_pure_iff _ _).2 rfl)).2.2
  · rintro hx ⟨⟨⟩, e⟩ ⟨⟩ he obs hobs
    change obs ∈ support ((Choreo.finish (m := .oracle) (c := .base O)
      (OracleMap.id O) (.pure x)).jointRunAux () e true) at hobs
    rw [jointRunAux_finish, mem_support_pure_iff] at hobs
    subst hobs
    exact ⟨rfl, he, hx⟩

/-- **The exchange can output `x` on the data `d` and route `r`.** Some run of the honest prover on
the route `r` and the verifier together on `d` ends with the verifier's result `x`. An honest run
of the whole verifier can only continue from such a result. -/
def Reaches {spec : OracleProtocolSpec} (e : StageExchange O R Out spec) (d : O.Data) (r : R)
    (x : Out) : Prop :=
  ∃ obs ∈ support (Choreo.jointRun (fun (_ : Unit) => e.protocol r) () d ()), obs.2.1.1.1 = x

/-- **A complete exchange gives the condition on every result it can output.** -/
theorem Completes.post_of_reaches {spec : OracleProtocolSpec} {e : StageExchange O R Out spec}
    {d : O.Data} {r : R} {post : Out → Prop} {x : Out} (h : e.Completes d r post)
    (hx : e.Reaches d r x) : post x := by
  obtain ⟨obs, hobs, rfl⟩ := hx
  exact (h ((), d) () rfl obs hobs).2.2

/-- **The empty exchange outputs only its fixed result.** -/
theorem reaches_skip {x y : Out} {d : O.Data} {r : R}
    (h : (skip x : StageExchange O R Out _).Reaches d r y) : y = x :=
  ((skip_completes x d r (· = x)).2 rfl).post_of_reaches h

/-- **An exchange that keeps the transcript outputs that transcript.** Its spec must be the empty
spec, as `EmptySlots` requires. -/
theorem SkipsAt.reaches_eq {X T : Type} {spec : OracleProtocolSpec}
    {e : StageExchange O R (X × T) spec} {t : T} (h : e.SkipsAt t) (hspec : spec = .done)
    {d : O.Data} {r : R} {y : X × T} (hy : e.Reaches d r y) : y.2 = t := by
  subst hspec
  obtain ⟨x, hx⟩ := h
  obtain rfl := eq_of_heq hx
  rw [reaches_skip hy]

end StageExchange

end BinaryJoltQed.Piop.Composition.Full
