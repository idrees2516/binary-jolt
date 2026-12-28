import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.AuxRoute
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.SpanCertificate

/-!
# Certificates of stages run beside an added oracle

After the BitZ front commits the auxiliary payload
(`crates/binary-jolt-verifier/src/bitz/front.rs:455`), the later stages run on the host's
committed oracles `B` with the payload `E` beside them. A stage that does not read the payload is
the lift of a stage at `B` (`Step.liftAux`). Its run at `(d, e)` evaluates as the stage's run at
`d`, so every certificate of the stage at `d` is a certificate of the lift at `(d, e)`, at the
same rows and between the same conditions on the value passed on. No stage is proved again.

## Main definitions

* `HostBatches.liftAux`, `Extensions.liftAux`: the host's stages and the extensions, each run
  beside the added oracle by a given lift; the closing script reads the left part.

## Main statements

* `Step.CheckedAt.liftAux`, `Step.SpanCheckedAt.liftAux`: a step certificate at `d` is one of
  any lift at `(d, e)`.
* `fullStep_auxLift`: the body of the lifted host and extensions is a lift of the body.
* `fullRemaining_liftAux_checked`, `fullRemaining_liftAux_spanChecked`: a certificate of the
  full verifier at `d`, at unit or span errors, is one of the lifted verifier at `(d, e)`, at the
  same rows.
* `HostBatches.RouteFree.liftAuxFree`, `fullRemaining_liftAuxFree_routeFree`: with route-free
  forms, the lifted host and the lifted verifier ignore the route.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

variable {I : Type} {B : OracleBundle} {σ : Type} {E : OracleBundle}

/-- A certificate depends on a rest only through its evaluation at the data it starts from. -/
private theorem checked_of_eval {O O' : OracleBundle} {p : OracleProtocolSpec}
    {_ : Choreo.HasUniformChallenges p} {s : Choreo .oracle (.base O) .empty Unit Unit Unit p}
    {s' : Choreo .oracle (.base O') .empty Unit Unit Unit p} {d : O.Data} {d' : O'.Data}
    {state : Prop} {fin : Unit → OracleBundle.empty.Data → Prop} {err : Router.Slots.Errors p}
    (h : ∀ tr, s'.eval d' tr = s.eval d tr) (cert : Checked s d state fin err) :
    Checked s' d' state fin err := by
  unfold Checked at cert ⊢
  simp only [h]
  exact cert

/-- **A step certificate transports to every lift.** If `t` is sound from `pre` to `post` at the
rows `rows`, at the instance `i` and the host's data `d`, then a lift `t'` of `t` is sound from
`pre` to `post` at the same rows, at `i` and `(d, e)`, for every payload data `e`. The rest of the
lifted step may read the payload; the step itself does not.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.CheckedAt.liftAux {t : Step I B σ} {t' : Step I (B.sum E) σ} (h : t.AuxLift t')
    {rows : List Ledger.Full.Event} {i : I} {d : B.Data} {pre post : σ → Prop}
    (cert : t.CheckedAt rows i d pre post) (e : E.Data) : t'.CheckedAt rows i (d, e) pre post := by
  obtain ⟨t'r, c'⟩ := t'
  obtain ⟨run', rfl, law⟩ := RawStep.AuxLift.normal h
  intro q hq rest k' fin x hk'
  have agree := fun y => restAgree_auxFix E e (k' y)
  exact checked_of_eval (law e i x q k' _ agree d) (cert q hq rest _ fin x fun y =>
    checked_of_eval (fun tr => (agree y d tr).symm) (hk' y))

/-- **A span certificate transports to every lift**, at the same rows and segments: a lift has
the stage's wire, and its run at `(d, e)` evaluates as the stage's run at `d`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem Step.SpanCheckedAt.liftAux {t : Step I B σ} {t' : Step I (B.sum E) σ} (h : t.AuxLift t')
    {rows : List Ledger.Full.Event} {segs : List (Σ p : OracleProtocolSpec, SpanMap p)} {i : I}
    {d : B.Data} {pre post : σ → Prop} (cert : t.SpanCheckedAt rows segs i d pre post)
    (e : E.Data) : t'.SpanCheckedAt rows segs i (d, e) pre post := by
  obtain ⟨t'r, c'⟩ := t'
  obtain ⟨run', rfl, law⟩ := RawStep.AuxLift.normal h
  refine ⟨cert.wire, fun q hq rest w k' fin x hk' w' hw' => ?_⟩
  have agree := fun y => restAgree_auxFix E e (k' y)
  exact checked_of_eval (law e i x q k' _ agree d) (cert.sound q hq rest w _ fin x (fun y =>
    checked_of_eval (fun tr => (agree y d tr).symm) (hk' y)) w' hw')

/-- **A step followed by a rest, transported to a lift.** Let the rests `k'` over `B.sum E` and
`k` over `B` agree at `e`. A certificate of `t` before `k` at `d` is one of the lift `t'` before
`k'` at `(d, e)`, at the same ledger rows. -/
theorem Step.AuxLift.checked_run {t : Step I B σ} {t' : Step I (B.sum E) σ} (h : t.AuxLift t')
    (e : E.Data) (i : I) (x : σ) {q : OracleProtocolSpec} (hq : Choreo.HasUniformChallenges q)
    {k' : σ → Rest (B.sum E) q} {k : σ → Rest B q} (hk : ∀ y, RestAgree E e (k' y) (k y))
    {d : B.Data} {state : Prop} {fin : Unit → OracleBundle.empty.Data → Prop}
    {rows : List Ledger.Full.Event}
    (cert : haveI := t.uniform q hq
      Checked (t.run i x q k) d state fin (ledgerError rows (t.wire q))) :
    haveI := t'.uniform q hq
    Checked (t'.run i x q k') (d, e) state fin (ledgerError rows (t'.wire q)) := by
  obtain ⟨t'r, c'⟩ := t'
  obtain ⟨run', rfl, law⟩ := RawStep.AuxLift.normal h
  exact checked_of_eval (law e i x q k' k hk d) cert

/-- **The host's stages run beside the added oracle.** Each stage is its image under `lift`, the
start value is the same, and the closing script reads the left part of the data. The stage
`memory.bytecode` becomes the image of its step: the lift keeps its certificate, not the port
batch's form. `lift` is `Step.liftAux` or, for a route-free host, `Step.liftAuxFree`. -/
def HostBatches.liftAux (lift : Step I B σ → Step I (B.sum E) σ) (host : HostBatches I B σ) :
    HostBatches I (B.sum E) σ where
  start := host.start
  bytecode := .plain (lift host.bytecode.toStep)
  step st := lift (host.step st)
  closeWire := host.closeWire
  closeUniform := host.closeUniform
  close i x := (host.close i x).mapBundle (c' := .base (B.sum E)) (OracleMap.fst B E)

/-- **The extensions run beside the added oracle**, each stage its image under `lift`. -/
def Extensions.liftAux (lift : Step I B σ → Step I (B.sum E) σ) (ext : Extensions I B σ) :
    Extensions I (B.sum E) σ :=
  fun st => lift (ext st)

variable (lift : Step I B σ → Step I (B.sum E) σ)

/-- Each host stage of the lifted host is the image of the host stage. -/
theorem HostBatches.hostStep_liftAux (host : HostBatches I B σ) (st : Stage) :
    (host.liftAux lift).hostStep st = lift (host.hostStep st) := by
  cases st <;> rfl

section Transport

variable (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ) (ext : Extensions I B σ)
  {lift} (hl : ∀ t : Step I B σ, t.AuxLift (lift t))
include hl

/-- **The body of the lifted verifier is a lift of the body** when `lift` gives a lift of every
stage. Each stage keeps its condition, and an extension stage stays an extension stage. -/
theorem fullStep_auxLift :
    (fullStep facts s host ext).AuxLift
      (fullStep facts s (host.liftAux lift) (ext.liftAux lift)) := by
  refine Step.AuxLift.chain _ _ ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun st _ => Step.AuxLift.when _ ?_
  unfold stageStep
  cases st.isExtension
  · simp only [Bool.false_eq_true, ↓reduceIte, HostBatches.hostStep_liftAux]
    exact hl _
  · simp only [↓reduceIte]
    exact hl _

/-- **A certificate of the full verifier transports beside the added oracle.** If the full
verifier on the host's bundle is sound at the data `d` from `state`, at the errors of the rows
`rows` on its wire, then the full verifier of the lifted host and extensions is sound at
`(d, e)` from `state`, at the errors of the same rows on its own wire. With
`fullRemaining_checked` at `B`, the stages' certificates at `B` give the lifted verifier's.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_liftAux_checked {i : I} {d : B.Data} {state : Prop}
    {fin : Unit → OracleBundle.empty.Data → Prop} {rows : List Ledger.Full.Event}
    (cert : Checked (fullRemaining facts s host ext i) d state fin
      (ledgerError rows (fullWire facts s host ext))) (e : E.Data) :
    Checked (fullRemaining facts s (host.liftAux lift) (ext.liftAux lift) i) (d, e) state fin
      (ledgerError rows (fullWire facts s (host.liftAux lift) (ext.liftAux lift))) :=
  Step.AuxLift.checked_run (fullStep_auxLift facts s host ext hl) e i (host.start i)
    host.closeUniform (fun y => restAgree_mapBundle E e (host.close i y)) cert

/-- **The lifted verifier is sound at a span map of its wire.** This is
`fullRemaining_spanChecked` beside the added oracle: the body's span certificate at `d` and the
closing script's certificate at `d` give the lifted verifier's at `(d, e)`, at the same rows and
span maps.

Premises:
* `body`: the body at `B` is certified at `rows` and the segments `segs`, from `pre` to `post`.
* `close`: the closing script at `B` is sound at `closeRows` at the span map `closeSpan`, from
  `post`.
* `span_eq`: the span map `w` of the lifted wire is the segments' span maps, then `closeSpan`.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_liftAux_spanChecked {rows closeRows : List Ledger.Full.Event}
    {segs : List (Σ p : OracleProtocolSpec, SpanMap p)} {i : I} {d : B.Data}
    {pre post : σ → Prop} {fin : Unit → OracleBundle.empty.Data → Prop}
    (body : (fullStep facts s host ext).SpanCheckedAt rows segs i d pre post)
    (closeSpan : SpanMap host.closeWire)
    (close : ∀ y, haveI := host.closeUniform
      Checked (host.close i y) d (post y) fin (spanLedgerError closeRows host.closeWire closeSpan))
    (e : E.Data) {w : SpanMap (fullWire facts s (host.liftAux lift) (ext.liftAux lift))}
    (span_eq : HEq w (appendAllSpan segs closeSpan)) :
    Checked (fullRemaining facts s (host.liftAux lift) (ext.liftAux lift) i) (d, e)
      (pre (host.start i)) fin
      (spanLedgerError (rows ++ closeRows)
        (fullWire facts s (host.liftAux lift) (ext.liftAux lift)) w) :=
  (body.liftAux (fullStep_auxLift facts s host ext hl) e).sound host.closeWire host.closeUniform
    closeRows closeSpan _ fin (host.start i)
    (fun y => checked_of_eval (fun tr => restAgree_mapBundle E e (host.close i y) d tr) (close y))
    w span_eq

end Transport

variable {R J : Type} (E)

/-- **The host's stages run beside the added oracle ignore the route** when the host's start
value and closing script do and every host stage has route-free forms. Each stage is the lift
along its route-free forms, and the closing script reads the left part, so it keeps its public
part moved to `B.sum E`. -/
theorem HostBatches.RouteFree.liftAuxFree {host : HostBatches (R × J) B σ} (hh : host.RouteFree)
    (forms : ∀ st, (host.hostStep st).FreeForms) :
    (host.liftAux (Step.liftAuxFree E)).RouteFree where
  start := hh.start
  step st := by
    rw [HostBatches.hostStep_liftAux]
    exact Step.routeFree_liftAuxFree E (forms st)
  close r r' j x := by
    change ((host.close (r, j) x).mapBundle (c' := .base (B.sum E)) (OracleMap.fst B E)).toPublic
      = ((host.close (r', j) x).mapBundle (c' := .base (B.sum E)) (OracleMap.fst B E)).toPublic
    rw [Choreo.toPublic_mapBundle, Choreo.toPublic_mapBundle, hh.close r r' j x]

/-- **The full verifier run beside the added oracle ignores the route** when the host's start
value and closing script do and every host stage and extension stage has route-free forms. At
two routes and one statement it has the same public part.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_liftAuxFree_routeFree (facts : DerivedFacts) (s : Shape)
    {host : HostBatches (R × J) B σ} {ext : Extensions (R × J) B σ} (hh : host.RouteFree)
    (forms : ∀ st, (host.hostStep st).FreeForms) (extForms : ∀ st, (ext st).FreeForms)
    (r r' : R) (j : J) :
    (fullRemaining facts s (host.liftAux (Step.liftAuxFree E))
        (ext.liftAux (Step.liftAuxFree E)) (r, j)).toPublic =
      (fullRemaining facts s (host.liftAux (Step.liftAuxFree E))
        (ext.liftAux (Step.liftAuxFree E)) (r', j)).toPublic :=
  fullRemaining_routeFree facts s (hh.liftAuxFree E forms)
    (fun st => Step.routeFree_liftAuxFree E (extForms st)) r r' j

end BinaryJoltQed.Piop.Composition.Full.Schedule
