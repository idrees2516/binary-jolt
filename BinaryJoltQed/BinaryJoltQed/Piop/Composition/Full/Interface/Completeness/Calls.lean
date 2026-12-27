import BinaryJoltQed.Piop.Composition.Full.Interface.Completeness.Steps
import BinaryJoltQed.Piop.Composition.Full.Interface.Proof

/-!
# Completeness of an add-on's call from its honest run

An add-on stage runs the add-ons' exchanges as calls (`AddonCall.step`). A call reads its inputs
from the value carried between stages: the add-on's transcript, its earlier results and the
host's draws (`SlotContents.callAt`). An add-on's proof says that its exchanges accept on the
slice of every honest assembled run that places it at each position where its exchange there
does not keep the transcript (`HonestAddonPasses`).

So a call completes with error zero where the carried value gives the call the inputs of such a
slice (`AddonSlice.ReadsAt`, `ReadsCall`): its exchange is then perfectly complete on the honest
data and route, every run of it accepts, and the result is one the exchange can output.

## Main definitions

* `AddonSlice.ReadsAt`: the carried value gives the call at a position the slice's inputs.
* `ReadsCall`: the carried value is read by an honest assembled run at a call.

## Main results

* `StageExchange.Completes.of_reaches`: a complete exchange completes towards every condition
  that its possible results satisfy.
* `Schedule.Step.ofScript_completesUpTo`: a script stage whose script is complete with error
  zero completes with error zero.
* `Schedule.AddonCall.completesUpTo`: a call whose exchange is complete completes with error zero.
* `ReadsCall.completes`: the call read by an honest run is complete, by the add-on's proof.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive Interaction OracleComp
open Spec.Full.Epoch1 (Shape)
open Schedule (AddonCall SlotAccess)

namespace StageExchange

variable {O : OracleBundle} {R Out : Type} {spec : OracleProtocolSpec}

/-- **A complete exchange completes towards every condition its possible results satisfy.** If
every run accepts and keeps the data, and each result the exchange can output satisfies `post`,
then the exchange completes towards `post`. -/
theorem Completes.of_reaches {e : StageExchange O R Out spec} {d : O.Data} {r : R}
    {post : Out → Prop} (h : e.Completes d r fun _ => True)
    (hpost : ∀ y, e.Reaches d r y → post y) : e.Completes d r post := by
  rintro ⟨⟨⟩, d'⟩ ⟨⟩ hd obs hobs
  obtain ⟨acc, hd', -⟩ := h ((), d') () hd obs hobs
  have same : d' = d := hd
  subst same
  exact ⟨acc, hd', hpost _ ⟨obs, hobs, rfl⟩⟩

end StageExchange

namespace Schedule

variable {I R J : Type} {B : OracleBundle} {σ Y : Type}

/-- **A script stage whose script is complete completes with error zero.** Suppose that from every
value before the stage that satisfies `pre`, the script at the instance and the value is complete
with error zero, under uniform draws, from the data `d` towards outputs that keep `d` and whose
merge satisfies `post`. Then the stage completes from `pre` to `post` with error zero: the rest
starts from a value that satisfies `post` on every run of the script. -/
theorem Step.ofScript_completesUpTo (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    {pre post : I → B.Data → σ → Prop}
    (h : ∀ i d x, pre i d x → (Choreo.oracleReduction fun (_ : Unit) => script i x).completeness
      (.ofStateless ⟨Choreo.uniformDraw p⟩) {z | z.1.2 = d}
      {z | z.1.2 = d ∧ post i d (merge x z.1.1)} 0) :
    (Step.ofScript p script merge).CompletesUpTo pre post 0 := by
  intro q hq k δ i d x hx hk
  rw [zero_add]
  have tail : (Choreo.oracleReduction fun y => k (merge x y)).completeness
      (.ofStateless ⟨Choreo.uniformDraw q⟩)
      {z | z.1.2 = d ∧ post i d (merge x z.1.1)} Set.univ δ := by
    refine (Integer.complete_iff_honestSuccess _ _ _ _ _).2 ?_
    rintro ⟨y, d'⟩ ⟨⟩ ⟨same, hy⟩
    subst same
    exact hk _ hy
  unfold restSuccess
  dsimp only [Step.ofScript, RawStep.ofScript]
  exact (Integer.complete_iff_honestSuccess _ _ _ _ _).1
    (Integer.perfect_bind_complete (h i d x hx) tail) ((), d) () rfl

/-- **A call whose exchange is complete completes with error zero.** Suppose that from every
value before the call that satisfies `pre`, the exchange at the call's inputs is complete on the
data and the route towards results whose merge satisfies `post`. Then the call completes from
`pre` to `post` with error zero: every run of the exchange accepts, and the rest starts from a
value that satisfies `post`. -/
theorem AddonCall.completesUpTo (c : AddonCall R J B σ)
    {pre post : R × J → B.Data → σ → Prop} (h : ∀ i d x, pre i d x →
      (c.exchange i.2 x).Completes d i.1 fun y => post i d (c.merge x y)) :
    c.step.CompletesUpTo pre post 0 :=
  Step.ofScript_completesUpTo (u := c.uniform) c.spec _ c.merge fun i d x hx =>
    (h i d x hx).completeness _

end Schedule

variable {H : Host} {ext : ExtensionSlots H.toHostObjects} {s : Shape} {x : H.Input s}
  {w : H.Witness s} {σ : Type}

/-- **The carried value gives the call at `p` the inputs of the slice `y`.** Read through the
access `acc`, the add-on's transcript in `v` is where the slice starts its exchange at `p`, the
earlier results in `v` are the slice's, and the host's draws in `v` are the view of the slice's
host step before `p`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def AddonSlice.ReadsAt (y : AddonSlice H ext s x w)
    (acc : SlotAccess H.toHostObjects ext.contents s σ) : ExchangePosition → σ → Prop
  | .beforeOuter, v => acc.transcript v = y.input .beforeOuter ∧
      acc.draws .beforeOuter v = (y.host .beforeOuter).view
  | .beforeSlots, v => (acc.get v).early = y.early.1 ∧
      acc.transcript v = y.input .beforeSlots ∧
      acc.draws .beforeSlots v = (y.host .beforeSlots).view
  | .afterCycles, v => (acc.get v).early = y.early.1 ∧ (acc.get v).registered = y.registered.1 ∧
      acc.transcript v = y.input .afterCycles ∧
      acc.draws .afterCycles v = (y.host .afterCycles).view
  | .beforeBytecode, v => (acc.get v).early = y.early.1 ∧
      (acc.get v).registered = y.registered.1 ∧ (acc.get v).certified = y.certified.1 ∧
      acc.transcript v = y.input .beforeBytecode ∧ acc.draws .bytecode v = (y.host .bytecode).view

/-- **The call read from an accepting slice is complete.** Where the carried value gives the call
at `p` the slice's inputs, the call runs the slice's exchange at `p`, which accepts and keeps the
honest data. -/
theorem AddonSlice.completes_of_readsAt {y : AddonSlice H ext s x w}
    {acc : SlotAccess H.toHostObjects ext.contents s σ} {p : ExchangePosition} {v : σ}
    (accepts : y.Accepts) (reads : y.ReadsAt acc p v) :
    ((ext.contents.callAt s acc p).exchange x.1 v).Completes (H.commit s x w)
      (H.honestRoute s x w) fun _ => True := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := accepts
  cases p
  · obtain ⟨t, dr⟩ := reads
    simp only [SlotContents.callAt]
    rw [t, dr]
    exact a₁
  · obtain ⟨e, t, dr⟩ := reads
    simp only [SlotContents.callAt]
    rw [e, t, dr]
    exact a₂
  · obtain ⟨e, r, t, dr⟩ := reads
    simp only [SlotContents.callAt]
    rw [e, r, t, dr]
    exact a₃
  · obtain ⟨e, r, c, t, dr⟩ := reads
    simp only [SlotContents.callAt]
    rw [e, r, c, t, dr]
    exact a₄

/-- **The carried value is read by an honest assembled run at a call.** At the instance `i` and
the data `d`, the value `v` before the call of the add-on `k` at `p`: some honest input `x` with
witness `w` has the honest route and the statement `i` and the commitment `d`, and some assembled
run of the add-ons `exts` in the order `order` on it has a slice of `k` that gives the call its
inputs (`AddonSlice.ReadsAt`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def ReadsCall (H : Host) (s : Shape) {ι : Type} (exts : ι → ExtensionSlots H.toHostObjects)
    (order : ExchangePosition → List ι) (k : ι)
    (acc : SlotAccess H.toHostObjects (exts k).contents s σ) (p : ExchangePosition)
    (i : H.Route s × H.Instance s) (d : (H.Bundle s).Data) (v : σ) : Prop :=
  ∃ (x : H.Input s) (w : H.Witness s), H.HonestInput s x w ∧ i = (H.honestRoute s x w, x.1) ∧
    d = H.commit s x w ∧ ∃ g : AssembledRun H exts order s x w, (g.slice k).ReadsAt acc p v

/-- **The call read by an honest run is complete, by the add-on's proof.** On every assembled run
in `order`, the add-on `k` is placed at each position or its exchange there keeps the
transcript, and `k` passes on every honest input (`HonestAddonPasses`). So on the slice of the
run that reads the carried value, its exchange at `p` accepts, and the call runs that
exchange. -/
theorem ReadsCall.completes {ι : Type} {exts : ι → ExtensionSlots H.toHostObjects}
    {order : ExchangePosition → List ι} {k : ι}
    {acc : SlotAccess H.toHostObjects (exts k).contents s σ} {p : ExchangePosition}
    {i : H.Route s × H.Instance s} {d : (H.Bundle s).Data} {v : σ}
    (honest : ∀ x w, H.HonestInput s x w → HonestAddonPasses H (exts k) s x w)
    (placed : ∀ {x w} (g : AssembledRun H exts order s x w) (q : ExchangePosition),
      k ∈ order q ∨ (g.slice k).KeepsAt q)
    (h : ReadsCall H s exts order k acc p i d v) :
    (((exts k).contents.callAt s acc p).exchange i.2 v).Completes d i.1 fun _ => True := by
  obtain ⟨x, w, hw, rfl, rfl, g, reads⟩ := h
  exact AddonSlice.completes_of_readsAt (((honest x w hw).2 exts order g k rfl (placed g)).1)
    reads

end BinaryJoltQed.Piop.Composition.Full
