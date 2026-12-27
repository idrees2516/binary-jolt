import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Transport.Integer
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouteCycles

/-!
# The reserved exchange at arbitrary pointers

First vary the M pointer at fixed crossings, then vary the crossings at the
second M pointer. On a successful last reply the five coordinates supply
both the last triple and the start of the common slot transcript.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingRegistration

open Interactive Interaction PFunctor Verifier Verifier.Transcript Integer.Bridge
open Straddle (Family)
open Router.Slots.Virtual (batchProtocol batchProtocolSpec configuredProtocolSpec)
open Commitment (closingReply closingSpec bothReplies)
open GroupedSlots (pull)
open private RouteCycles.bind_on RouteCycles.prefix_form from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RouteCycles
open private GroupedSlots.child_cases from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.Exchange
open private unprefix from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PairedInteger

namespace IntegerHost

open private enclosingMoves prefix_specs enclosing_follows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EnclosingInteger
open private concrete_aligned from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ConcreteInteger
open private change_pointer from
  BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Transport.Integer

namespace CoveredCycles

private abbrev Pointers := (ℕ → ℕ) × (Family → ℕ → ℕ)

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (cov : Coverage b)
    (cert : PointerCertificateView b) (access : FrontAccess front) (seed : B.Data)
    (u v : Pointers) (xs : Selections p.frame) (d : B.Data)

private abbrev slotSpec (u : Pointers) (xs : Selections p.frame) :=
  configuredProtocolSpec (families p.frame).exitShape (gathers front u.1 u.2 cov xs)

private abbrev batch (u : Pointers) (xs : Selections p.frame) :=
  withM front u.1 fit cert access (Placed.fixed p b.bytecode u.2) cov xs
    (parts front u.1 u.2 cov xs)

private theorem paired {w : OracleProtocolSpec}
    (wire : w = (enclosingMoves front 5).spec) :
    ∃ (hl : (batch front fit cov cert access u xs).Follows w)
      (hr : (batch front fit cov cert access v xs).Follows w),
      ∀ tr : OracleTranscript w,
        (((batch front fit cov cert access u xs).run w hl).eval d tr) =
          (((batch front fit cov cert access v xs).run w hr).eval d tr) := by
  subst w
  have runs (a : Pointers) : (batch front fit cov cert access a xs).Follows
      (enclosingMoves front 5).spec :=
    enclosing_follows front d fit a.1 cert access (Placed.fixed p b.bytecode a.2) cov xs
      (parts front a.1 a.2 cov xs)
  have first := change_pointer front fit cert access cov xs u.2 u.1 v.1 d
  have second := concrete_aligned front fit v.1 cert access cov xs u.2 v.2 d
  refine ⟨runs u, runs v, ?_⟩
  intro tr
  have mid := runs (v.1, u.2)
  exact (unprefix (prior := []) (prior' := []) rfl
    ((first (runs u) mid tr).trans (second mid (runs v) tr))).1

private theorem bound_pair {w : OracleProtocolSpec}
    (l : w = FreeM.append (slotSpec front cov u xs) (fun _ => (localTail front).spec))
    (r : w = FreeM.append (slotSpec front cov v xs) (fun _ => (localTail front).spec))
    (tr : OracleTranscript w) :
    let slots := fun a : Pointers => GroupedSlots.slots p b.bytecode (closing front a.1 a.2 cov) xs
    ((slots u).bind (run front fit u.1 u.2 cov cert access seed xs)).eval d (pull l tr) =
      ((slots v).bind (run front fit v.1 v.2 cov cert access seed xs)).eval d (pull r tr) := by
  intro slots
  have spec := (prefix_specs front u.1 (Placed.fixed p b.bytecode u.2) cov xs
    (parts front u.1 u.2 cov xs) (integer front fit u.1 u.2 cov xs).checked).1
  have wire : w = (enclosingMoves front 5).spec :=
    l.trans (congrArg (fun s => FreeM.append s fun _ => (localTail front).spec) spec)
  obtain ⟨hl, hr, eq⟩ := paired front fit cov cert access u v xs d wire
  have left := RouteCycles.bind_on (slots u) (PhaseMap.hosted .routerSlots 2)
    (batches front fit u.1 u.2 cov cert access xs)
    (follows front fit u.1 u.2 cov cert access seed xs) l hl d tr
  have right := RouteCycles.bind_on (slots v) (PhaseMap.hosted .routerSlots 2)
    (batches front fit v.1 v.2 cov cert access xs)
    (follows front fit v.1 v.2 cov cert access seed xs) r hr d tr
  exact left.symm.trans ((eq tr).trans right)

private abbrev next (a : Pointers) (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0) :=
  GroupedSlots.resume p b.bytecode (closing front a.1 a.2 cov) occ
    (run front fit a.1 a.2 cov cert access seed)

private theorem prefix_pair (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0)
    (tr : OracleTranscript (FreeM.append (batchProtocolSpec (families p.frame).exitShape)
      fun _ => (localTail front).spec)) :
    let call := fun a : Pointers => batchProtocol ⟨b.logT⟩ (routing p)
      (gathers front a.1 a.2 cov xs) (families p.frame).exitShape front.front.slots
    ((call u).bind (next front fit cov cert access seed u occ xs)).eval d tr =
      ((call v).bind (next front fit cov cert access seed v occ xs)).eval d tr := by
  intro call
  have form (a : Pointers) :=
    RouteCycles.prefix_form (routing p) (families p.frame).exitShape (gathers front a.1 a.2 cov xs)
      (registration front a.1 a.2 cov xs).1
      (GroupedSlots.result_eq p b.bytecode (closing front a.1 a.2 cov) occ xs)
      (run front fit a.1 a.2 cov cert access seed xs) front.front.slots d
  obtain ⟨l, left⟩ := form u
  obtain ⟨r, right⟩ := form v
  exact (left tr).trans ((bound_pair front fit cov cert access seed u v xs d l r tr).trans
    (right tr).symm)

private theorem closing_pair {f : Family} (history : FinalGather.History p.frame f)
    (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0)
    (tr : OracleTranscript (closingSpec p.frame f (localTail front).spec)) :
    let close := fun a : Pointers => closingReply p b.bytecode (closing front a.1 a.2 cov)
      history (Batches.discard B ()) (next front fit cov cert access seed a occ)
    (close u).eval d tr = (close v).eval d tr := by
  intro close
  let stop := Batches.discard B ()
  let k := fun a => next front fit cov cert access seed a occ
  obtain ⟨x, m, t⟩ := tr
  rcases GroupedSlots.child_cases (Commitment.closingChild (families p.frame).exitShape
    (localTail front).spec) (decode f m) t with ⟨bad, tail, rfl⟩ | ⟨sent, good, tail, rfl⟩
  · cases tail
    have reject (a : Pointers) :=
      (Commitment.closingReply_reject p b.bytecode (closing front a.1 a.2 cov) history stop
        (k a) x m bad d).1
    exact (reject u).trans (reject v).symm
  · obtain ⟨z, rest⟩ := tail
    have decoded (a : Pointers) :=
      let c := closing front a.1 a.2 cov
      let reply := Commitment.decodedReply p b.bytecode c history x m sent good
      let start := accept stop
        (fun last => (reply.slots last).bind (k a (history.extend last)))
        x m sent good (ActualGather.triple z) d ⟨ActualGather.lanes z, rest⟩
      (Commitment.closingReply_eval p b.bytecode c history stop (k a) x m sent good d
        ⟨z, rest⟩).trans start
    let chosen := history.extend ⟨x, m, sent, good, ActualGather.triple z⟩
    exact (decoded u).trans ((prefix_pair front fit cov cert access seed u v chosen d occ
      ⟨ActualGather.lanes z, rest⟩).trans (decoded v).symm)

private theorem both_pair (l : p.frame.ranks .load ≠ 0) (r : p.frame.ranks .store ≠ 0)
    (tr : OracleTranscript (oneSpec p.frame .load
      (closingSpec p.frame .store (localTail front).spec))) :
    let both := fun a : Pointers => bothReplies p b.bytecode (closing front a.1 a.2 cov)
      (Batches.discard B ()) (next front fit cov cert access seed a (.inl l)) l r
    (both u).eval d tr = (both v).eval d tr := by
  intro both
  let stop := Batches.discard B ()
  let k := fun a => next front fit cov cert access seed a (.inl l)
  obtain ⟨x, m, t⟩ := tr
  rcases GroupedSlots.child_cases (afterSpec (closingSpec p.frame .store (localTail front).spec))
      (decode .load m) t with ⟨bad, tail, rfl⟩ | ⟨sent, good, tail, rfl⟩
  · cases tail
    have reject (a : Pointers) := GroupedSlots.first_reject p b.bytecode
      (closing front a.1 a.2 cov) stop (k a) l r x m bad d
    exact (reject u).trans (reject v).symm
  · obtain ⟨coeff, rest⟩ := tail
    have accepted (a : Pointers) := GroupedSlots.first_accept p b.bytecode
      (closing front a.1 a.2 cov) stop (k a) l r x m sent good coeff d rest
    exact (accepted u).trans ((closing_pair front fit cov cert access seed u v d
      (.both l r ⟨x, m, sent, good, coeff⟩) (.inl l) rest).trans (accepted v).symm)

/-- The suffix after coverage evaluates the same under any two pointer and route choices.
Each reply branch of the grouped exchange depends only on the transcript and the datum. -/
theorem afterCoverage_eval_pointers (tr : OracleTranscript (moves front).spec) :
    (afterCoverage front fit u.1 u.2 cov cert access seed).eval d tr =
      (afterCoverage front fit v.1 v.2 cov cert access seed).eval d tr := by
  let c := fun a : Pointers => closing front a.1 a.2 cov
  have active (a : Pointers) := AdmittedShape.coverage_active front a.1 cov
  let stop := Batches.discard B ()
  let k := fun a : Pointers => run front fit a.1 a.2 cov cert access seed
  by_cases l : p.frame.ranks .load = 0
  · by_cases r : p.frame.ranks .store = 0
    · have bare (a : Pointers) :=
        GroupedSlots.run_eval_neither p b.bytecode (c a) (active a) stop (k a) l r d tr
      exact (bare u).trans ((bound_pair front fit cov cert access seed u v
        (GroupedSlots.absentSelections p.frame l r) d
        (GroupedSlots.wire_configured (q := (localTail front).spec) p b.bytecode (c u) (active u) l r)
        (GroupedSlots.wire_configured (q := (localTail front).spec) p b.bytecode (c v) (active v) l r)
        tr).trans (bare v).symm)
    · have store (a : Pointers) :=
        GroupedSlots.run_eval_store p b.bytecode (c a) (active a) stop (k a) l r d tr
      exact (store u).trans ((closing_pair front fit cov cert access seed u v d
        (.storeOnly l r) (.inr r)
        (pull (GroupedSlots.wire_store p.frame (localTail front).spec l r) tr)).trans (store v).symm)
  · by_cases r : p.frame.ranks .store = 0
    · have load (a : Pointers) :=
        GroupedSlots.run_eval_load p b.bytecode (c a) (active a) stop (k a) l r d tr
      exact (load u).trans ((closing_pair front fit cov cert access seed u v d
        (.loadOnly l r) (.inl l)
        (pull (GroupedSlots.wire_load p.frame (localTail front).spec l r) tr)).trans (load v).symm)
    · have both (a : Pointers) :=
        GroupedSlots.run_eval_both p b.bytecode (c a) (active a) stop (k a) l r d tr
      exact (both u).trans ((both_pair front fit cov cert access seed u v d l r
        (pull (GroupedSlots.wire_both p.frame (localTail front).spec l r) tr)).trans (both v).symm)

end CoveredCycles

end IntegerHost

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingRegistration
