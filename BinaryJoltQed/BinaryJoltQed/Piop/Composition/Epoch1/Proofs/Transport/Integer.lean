import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderTransport

/-!
# Changing the M pointer through the final opening

The linked statement determines the pending parts and the crossing coefficient.
Together with the reported cycle fields these determine the inputs to memory.
The two executions can then use their own preparation and opening results.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingRegistration

open Interactive Interaction PFunctor Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge Hosted
open Choreo (VerifierCheck)
open Straddle (Family)
open Reduce.Ports.Epoch1 (crossingShapes)
open private carried same_alpha same_selection erase_increment erase_sources same_fields
  key_data reportKeys claims_congr port_inputs_eq address_input_eq from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.TransportedMemory
open private joint_components openingsOf bytecode_read jointRead from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PortTransport
open private input_of_report CrossingRegistration.prepared_claims from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PreparedReads
open private after_preparation from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.HostedPointers
open private Aligned aligned_finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PairedInteger
open private two_binds from BinaryJoltQed.Piop.Composition.Proofs.Reduction.EnclosingInteger

namespace IntegerHost

open private join_steps from BinaryJoltQed.Piop.Composition.Proofs.Reduction.PairedInteger
open private finish_at_outputs from BinaryJoltQed.Piop.Composition.Proofs.Reduction.PointerFinish
open private enclosingMoves prefix_specs from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EnclosingInteger

namespace CoveredCycles

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

private theorem memory_inputs (front : IntegerLayout p) (fit : BridgeShape p)
    (cov : Coverage b) (xs : Selections p.frame) (ρ : Family → ℕ → ℕ) (π π' : ℕ → ℕ) :
    let m := joined front fit π ρ cov xs
    let n := joined front fit π' ρ cov xs
    let s := (integer front fit π ρ cov xs).checked
    let t := (integer front fit π' ρ cov xs).checked
    let mc := MemoryClaims (geometry := portGeometry p.frame) b.bytecode (committedTable b)
    ∀ (y : CycleResult m.toJoinHost s.links p) (z : CycleResult n.toJoinHost t.links p),
      continuationReport s y = continuationReport t z →
      y.fields = z.fields ∧
      increment (Crossings.fromRouter y.after) = increment (Crossings.fromRouter z.after) ∧
      ∃ hz : (Crossings.fromRouter y.after).sources s.records =
          (Crossings.fromRouter z.after).sources t.records,
        ∀ c : mc ((Crossings.fromRouter y.after).sources s.records),
          let c' := cast (congrArg mc hz) c
          y.ports s.records (native := b.bytecode) c =
            z.ports t.records (native := b.bytecode) c' ∧
          s.bytecode y c = t.bytecode z c' := by
  intro m n s t mc y z report
  obtain ⟨out, keep⟩ := ProviderTransport.slot_views front cov xs (Placed.fixed p b.bytecode ρ) π π'
  have linked := congrArg (fun q : ContinuationReport b.admitted => q.batch.linked) report
  have input := carried (φ := (families p.frame).phase) out
    y.after.output.linked z.after.output.linked linked
  have views := keep y.after.output.linked.statement
  let right := n.toJoinHost
  have pre := views.prefix_eq.trans (congrArg (fun x : right.Statement =>
    Join.prefixOf right.registered.gathers (right.slots x)) input)
  have claims := views.parts.trans (congrArg (fun x : right.Statement =>
    (right.joined x).map Prod.snd) input)
  have alpha := same_alpha (h := m.toJoinHost) (g := right)
    y.after.output.linked.statement z.after.output.linked.statement rfl claims
  have entries := same_selection s t y z report rfl alpha
  have delta := (erase_increment (Crossings.fromRouter y.after)).symm.trans
    ((congrArg increment entries).trans (erase_increment (Crossings.fromRouter z.after)))
  have hz : (Crossings.fromRouter y.after).sources s.records =
      (Crossings.fromRouter z.after).sources t.records :=
    (erase_sources (Crossings.fromRouter y.after) s.records).symm.trans
      ((congrArg (fun cs : Crossings B => cs.sources s.records) entries).trans
        (erase_sources (Crossings.fromRouter z.after) t.records))
  refine ⟨same_fields y z (heq_of_eq pre), delta, hz, ?_⟩
  intro c c'
  have batch := congrArg (fun q : ContinuationReport b.admitted => q.batch) report
  have keys := (key_data s y).trans ((congrArg reportKeys batch).trans (key_data t z).symm)
  have paired := claims_congr p b.bytecode (adv := (families p.frame).advice)
    (s.keyOpenings y) (t.keyOpenings z) (Crossings.fromRouter y.after)
    (Crossings.fromRouter z.after) (continuationReport s y).batch (continuationReport t z).batch
    keys entries batch hz c
  exact ⟨(port_inputs_eq s y c).trans (paired.1.trans (port_inputs_eq t z c').symm),
    (address_input_eq s y c).trans (paired.2.trans (address_input_eq t z c').symm)⟩

-- Keep the sources abstract while splitting the four batches. In particular,
-- a reported contribution need not pass the advice coverage check.
private theorem suffix (m n : MJoin b) (i : IntegerSource m p) (j : IntegerSource n p)
    (front : IntegerLayout p) (access : FrontAccess front) (certificate : PointerCertificateView b)
    (y : CycleResult m.toJoinHost i.checked.links p)
    (z : CycleResult n.toJoinHost j.checked.links p)
    (prior prior' : List VerifierCheck) (d d' : B.Data)
    (ordered : prior = prior') (common : d = d') (weights : m.weights = n.weights)
    (report : continuationReport i.checked y = continuationReport j.checked z)
    (reads : y.reads b.bytecode = z.reads b.bytecode) (fields : y.fields = z.fields)
    (delta : increment (Crossings.fromRouter y.after) = increment (Crossings.fromRouter z.after))
    (hz : (Crossings.fromRouter y.after).sources i.checked.records =
      (Crossings.fromRouter z.after).sources j.checked.records) :
    let s := i.checked
    let t := j.checked
    let mc := MemoryClaims (geometry := portGeometry p.frame) b.bytecode (committedTable b)
    (∀ c : mc ((Crossings.fromRouter y.after).sources s.records),
      let c' := cast (congrArg mc hz) c
      y.ports s.records (native := b.bytecode) c = z.ports t.records (native := b.bytecode) c' ∧
        s.bytecode y c = t.bytecode z c') →
    Aligned (remaining front).spec prior prior' d d'
      (withInteger m i certificate front access y) (withInteger n j certificate front access z) := by
  intro s t mc inputs
  obtain ⟨bit, point, arg⟩ := input_of_report m n i j y z report
  have scripts := congrArg₂ (fun (pt : Fin b.logT → F128)
      (a : RecordPreparationInput b.sourceCount (Integer.Bridge.readPlan b).length) =>
    Ledger.prepareSharedRecords b certificate pt (Integer.Bridge.readPlan b).length a) point arg
  refine join_steps m n i j front access y z certificate prior prior' d d' ?_
  intro tr trRead trValue trJoint a a' prepared prepared' replay
  clear_value replay
  intro mem mem' x x' checks checks'
  have evaluated : a = a' := by
    dsimp only [a, a']
    rw [scripts, common]
  have same : prepared = prepared' := congrArg (fun r => r.2.1.2) evaluated
  have claims := CrossingRegistration.prepared_claims m n y.after z.after certificate
    prepared prepared' weights bit point arg same
  let before := [integerRecord m y.after prepared]
  have records := congrArg (fun member => [member]) claims.1
  have joint := after_preparation m n i j y z certificate prepared prepared'
    (congrArg₂ List.append ordered (congrArg Prod.fst evaluated))
    (congrArg (fun r => r.2.2) evaluated) reads fields hz records claims.2.2.1
    (front.front.endpoints.advice.map (front.physical.adviceClaim (committedTable b)))
    replay trJoint (claims.2.2.2.2 (crossingShapes (.ofPlaced p.frame))) (by
      intro c data
      let c' := cast (congrArg mc hz) c
      exact joint_components (openingsOf s before) (openingsOf t before) _ _
        ((bytecode_read s y c before data trJoint).trans
          ((congrArg₂ (fun addr ports => jointRead p b.bytecode before s.trace addr ports data trJoint)
            (inputs c).2 (inputs c).1).trans (bytecode_read t z c' before data trJoint).symm)))
  have finish := finish_at_outputs m n i j front access y z report delta certificate prepared
    prepared' hz mem mem' x x' checks checks' (fun c => (inputs c).1) joint
  exact aligned_finish finish.2.2.2.2.2.2.2.2.2.2.2.2

private theorem change_pointer (front : IntegerLayout p) (fit : BridgeShape p)
    (certificate : PointerCertificateView b) (access : FrontAccess front)
    (cov : Coverage b) (xs : Selections p.frame) (ρ : Family → ℕ → ℕ)
    (π π' : ℕ → ℕ) (d : B.Data) :
    let src := Placed.fixed p b.bytecode ρ
    Aligned (enclosingMoves front 5).spec [] [] d d
      (withM front π fit certificate access src cov xs (parts front π ρ cov xs))
      (withM front π' fit certificate access src cov xs (parts front π' ρ cov xs)) := by
  intro src
  let m := joined front fit π ρ cov xs
  let n := joined front fit π' ρ cov xs
  let i := integer front fit π ρ cov xs
  let j := integer front fit π' ρ cov xs
  have left := prefix_specs front π src cov xs (parts front π ρ cov xs) i.checked
  have right := prefix_specs front π' src cov xs (parts front π' ρ cov xs) j.checked
  obtain ⟨_, _, pair⟩ := ProviderTransport.cycles front fit cov xs ρ π π'
  refine two_binds (B := B) (u := (remaining front).spec) left.1 right.1 left.2 right.2
    (GroupedSlots.slots p b.bytecode (closing front π ρ cov) xs)
    (GroupedSlots.slots p b.bytecode (closing front π' ρ cov) xs)
    i.checked.run j.checked.run (PhaseMap.hosted .routerSlots 2) (PhaseMap.hosted .routerSlots 2)
    i.checked.checkedPhases j.checked.checkedPhases (withInteger m i certificate front access)
    (withInteger n j certificate front access) d ?_
  intro ts tc q q' u w
  obtain ⟨slots, _, _, _, _, cycles⟩ := pair front.front.slots d ts
  obtain ⟨checks, data, report, _, reads⟩ := cycles tc
  obtain ⟨fields, delta, hz, inputs⟩ :=
    memory_inputs front fit cov xs ρ π π' u.2.1 w.2.1 report
  exact suffix m n i j front access certificate u.2.1 w.2.1 (q.1 ++ u.1) (q'.1 ++ w.1)
    u.2.2 w.2.2 (congrArg₂ List.append slots checks) data rfl report (reads b.bytecode)
    fields delta hz inputs

end CoveredCycles

end IntegerHost

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingRegistration
