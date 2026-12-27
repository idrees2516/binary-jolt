import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.MaskedEndpoints
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-!
# The RAM read and value batches on the reserved wire

After the cycle batch, the reserved wire reads RAM and checks the read values. The bytecode
batch after them supplies the member equations of the cycle return. On valid cycle pointers
and in-range base words, these equations fix the read endpoints. The read then tests its own
input claims, and any consequence of those claims and the bytecode identity.

## Main results

* `read_step`: the two memory batches test any statement that the read claims and the bytecode
  identity imply.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryRead

open Interactive Interaction PFunctor FreeM Hosted Verifier Verifier.Transcript
open Integer.Bridge CrossingRegistration ReservedExtraction
open Router.Slots (Checked)
open Reduce.Ports (occupiedFamilies)
open Ledger
open PathBudget (atNode)
open private CrossingRegistration.occupied_read from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation
open private CrossingRegistration.NativeSlotReturn.nil_values from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    {m : MJoin v} (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)
    (d : B.Data)

/-- **The read claims of the cycle return hold.** Take the configured read input of the returned
reads and slot target. It lies in the input language of the RAM read on the committed trace.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
def ReadTruth : Prop :=
  let g := portGeometry p.frame
  let ports := (Epoch1.readPlan g).toPortPlan
  let src := (Crossings.fromRouter y.after).sources s.checked.records
  let c := readConfig v.bytecode
  (EpochReadChecked.configuredClaims c (y.reads v.bytecode).toInput (slotTarget g y.fields)
    ports, d) ∈ Memory.Read.configuredInputLanguage c B s.checked.trace ports
      (readHooks (geometry := g) v.bytecode src)

/-- **The read hooks miss every gated store increment.** The record shares of the cycle return
vanish at each cycle whose native store changes the word.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
def Separated : Prop :=
  Memory.Read.PortReadsDisjoint (readConfig v.bytecode)
    (readHooks (geometry := portGeometry p.frame) v.bytecode
      ((Crossings.fromRouter y.after).sources s.checked.records)) (s.checked.trace d) d

/-- **The canonical claims of some bytecode return hold on the trace.** Some address works.
The canonical claims built from `claims` at that address hold on the field table of the trace. The
definition does not require an actual transcript that returns these claims.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def Retained (claims : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
    (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records)) : Prop :=
  ∃ address, Reduce.Cycles.CanonicalClaimsHold (s.checked.nativeInput y claims address)
    (fieldTable (s.checked.trace d))

/-- **The value batch tests the read values and endpoints.** Let the bytecode tail test its
input claims, the canonical claims and a pending statement. On valid cycle pointers and
in-range base words, the value batch then tests the true read values, the read endpoints and
the pending statement. -/
private theorem value_return (valid : BadCycle.Valid p d)
    (good : ∀ address, BasePoint p.frame (p.bit d) address) (pending : Prop)
    {q : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    (next : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
      (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records) → Batches B)
    (runs : ∀ cl, (next cl).Follows q) (vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (vprice : BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      ((CheckedPorts.BeforeCoefficients s.checked y cl d ∧ Retained s y d cl) ∧ pending)
      (fun _ _ => True) (atNode uq.uniform ns))
    (tr : OracleTranscript (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT)) :
    let g := portGeometry p.frame
    let plan := (Epoch1.readPlan g).toPortPlan
    let sources := (Crossings.fromRouter y.after).sources s.checked.records
    let reads := y.reads v.bytecode
    let target := slotTarget g y.fields
    let c := readConfig v.bytecode
    let hooks := readHooks (geometry := g) v.bytecode sources
    let rd := (Memory.Read.Epoch1.readProtocol c B s.checked.trace (Epoch1.readPlan g) hooks
      (reads.toInput, target)).eval d tr
    let r := Memory.Read.ConfiguredOutput.native plan rd.2.1
    let report := Composition.MemoryClaims.portReport (config := c) plan rd.2.1
    let view := valueView (geometry := g) v.bytecode (committedTable v) sources reads
    let claim := fun z : Memory.Read.ReadOutput c × Memory.Value.ValueClaims
        (valueTables (geometry := g) v.bytecode (committedTable v) sources) =>
      (⟨reads, target, slotTarget_present g y.fields, rd.2.1, z.2⟩ :
        MemoryClaims (geometry := g) v.bytecode (committedTable v) sources)
    let rest := Batches.step (Memory.Value.recordProtocol _ view r)
      (PhaseMap.hosted .memoryValue 2) (fun z => next (claim z))
    let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount plan)) fun _ => q
    ∀ h : rest.Follows mid, Checked (rest.run mid h) rd.2.2
      (r.values = Memory.Read.portTrueValues c hooks (s.checked.trace d) d reads.toInput.p
          r.γp r.aRam r.r₄ ∧
        report.endpoints = Memory.Read.portEndpoints c hooks d reads.toInput.p report.draws
          r.aRam r.r₄ ∧ pending)
      (fun _ _ => True) (atNode (inferInstance : Choreo.HasUniformChallenges mid).uniform
        (vs.map Prod.snd ++ ns)) := by
  intro g plan sources reads target c hooks rd r report view claim rest mid h
  have kept : rd.2.2 = d := EpochReadChecked.read_stable c B s.checked.trace
    (Epoch1.readPlan g) hooks reads.toInput target d tr
  have point : r.p = reads.toInput.p := readProtocol_point c B s.checked.trace
    (Epoch1.readPlan g) hooks (reads.toInput, target) d tr
  let ends := report.endpoints = Memory.Read.portEndpoints c hooks d r.p report.draws r.aRam r.r₄
  have first := RecordValueChecked.checked_return s.checked y d tr (ends ∧ pending)
    (committed_cells_binary v rd.2.2)
  rw [← vprice] at first
  refine Checked.weaken (checked_split_at_batch (b := q) (Memory.Value.recordProtocol _ view r)
    (PhaseMap.hosted .memoryValue 2) (fun z => next (claim z)) (fun z => runs (claim z)) h
    rd.2.2 _ ns (fun w => PathBudget.atNode_prepend_binary uq.uniform w vdraws ns) first ?_)
    ?_ (fun _ _ ok => ok)
  · intro t vals _
    have same : vals.2.2 = d := (Memory.Value.record_evaluation_keeps_record _ _ view r rd.2.2
      t).2.2.1.trans kept
    rw [same]
    refine (later (claim vals.2.1)).weaken ?_ (fun _ _ ok => ok)
    rintro ⟨⟨before, retained⟩, fixed⟩
    have parts := (CheckedPorts.before_iff s.checked y (claim vals.2.1) d).mp before
    have found := MaskedEndpoints.endpoints_of_members s.checked y d (claim vals.2.1) valid good
      parts.2
    have stable : ((Memory.Read.Epoch1.readProtocol (readConfig s.checked.native)
        (cycleOracles v).bundle s.checked.trace (Epoch1.readPlan g)
        (readHooks (geometry := g) s.checked.native sources)
        ((y.reads s.checked.native).toInput, target)).eval d tr).2.2 = d := kept
    rw [stable]
    exact ⟨⟨parts.1.2.1.1, retained, found.1⟩, found.2.1, fixed⟩
  · rintro ⟨values, vector, fixed⟩
    change r.values = Memory.Read.portTrueValues c hooks (s.checked.trace rd.2.2) rd.2.2
      r.p r.γp r.aRam r.r₄ at values
    rw [kept, point] at values
    unfold ends at vector
    rw [point] at vector
    exact ⟨values, vector, fixed⟩

/-- **The memory batches test a consequence of the read claims.** Let `goal` be any statement. The
read and value batches test `goal` if the read claims and the bytecode input claims imply it. If
`goal` fails, the verifier accepts with at most the round errors of the listed rounds.

The premises are as follows. `later` says the bytecode tail tests its input claims and the
canonical claims (`Retained`). `valid` says the cycle pointers are valid. `good` says every
base point holds: the carry, mirror and padding tests. `separated` says that, on an occupied
plan, the read hooks miss the store increments. `recover` derives `goal` from the input claims
before the coefficients and the full read truth.

The read and value draw schedules (`rdraws`, `vdraws`) list the rounds of the two batches.
`rprice` and `vprice` equate their prices with the read and value round errors. These are
premises, as in `memory_batches_router_facts`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem read_step (valid : BadCycle.Valid p d)
    (good : ∀ address, BasePoint p.frame (p.bit d) address)
    (separated : occupiedFamilies (portGeometry p.frame) ≠ [] → Separated s y d) (goal : Prop)
    (recover : ∀ cl, CheckedPorts.BeforeCoefficients s.checked y cl d →
      ReadTruth s y d → goal)
    {q wire : OracleProtocolSpec} [uq : Choreo.HasUniformChallenges q]
    [u : Choreo.HasUniformChallenges wire]
    (next : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
      (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records) → Batches B)
    (runs : ∀ cl, (next cl).Follows q)
    (h : (s.checked.withMemory y (fun cl _ => next cl)).Follows wire)
    (rs vs : List PublicRows.Row) (ns : List Ledger.Epoch1.Node)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (rprice : BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        v.admitted.logKRam v.admitted.logT)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    (vprice : BinaryDraws.price (s := Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs =
      Memory.Value.valueEvaluationRoundError v.admitted.logT
        (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan))
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (CheckedPorts.BeforeCoefficients s.checked y cl d ∧ Retained s y d cl)
      (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((s.checked.withMemory y (fun cl _ => next cl)).run wire h) d goal
      (fun _ _ => True) (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  let g := portGeometry p.frame
  let rp := Epoch1.readPlan g
  let plan := rp.toPortPlan
  let sources := (Crossings.fromRouter y.after).sources s.checked.records
  let reads := y.reads v.bytecode
  let target := slotTarget g y.fields
  let c := readConfig v.bytecode
  let hooks := readHooks (geometry := g) v.bytecode sources
  let read := Memory.Read.Epoch1.readProtocol c B s.checked.trace rp hooks (reads.toInput, target)
  let view := valueView (geometry := g) v.bytecode (committedTable v) sources reads
  let claim := fun (r : Memory.Read.ConfiguredOutput c plan)
      (z : Memory.Read.ReadOutput c × Memory.Value.ValueClaims
        (valueTables (geometry := g) v.bytecode (committedTable v) sources)) =>
    (⟨reads, target, slotTarget_present g y.fields, r, z.2⟩ :
      MemoryClaims (geometry := g) v.bytecode (committedTable v) sources)
  let rest := fun r => Batches.step (Memory.Value.recordProtocol _ view
    (Memory.Read.ConfiguredOutput.native plan r)) (PhaseMap.hosted .memoryValue 2)
    (fun z => next (claim r z))
  let mid := FreeM.append (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
    (Memory.Read.writerCount plan)) fun _ => q
  have follows : ∀ r, (rest r).Follows mid := fun r => ⟨q, rfl, fun z => runs (claim r z)⟩
  let um : Choreo.HasUniformChallenges mid := inferInstance
  let pending := ReadTruth s y d → goal
  have carry : Memory.Read.CarriesThroughRounds (fun _ => True) :=
    ⟨fun _ _ _ => trivial, fun _ bad => (bad trivial).elim⟩
  have tail : ∀ cl, Checked ((next cl).run q (runs cl)) d
      ((CheckedPorts.BeforeCoefficients s.checked y cl d ∧ Retained s y d cl) ∧ pending)
      (fun _ _ => True) (atNode uq.uniform ns) := fun cl =>
    (later cl).weaken (fun both => ⟨both, recover cl both.1⟩) (fun _ _ ok => ok)
  have prices : ∀ w : Choreo.UniformChallenges (FreeM.append
      (Memory.Read.configuredProtocolSpec plan v.admitted.logKRam v.admitted.logT) fun _ => mid),
      atNode w (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns)) =
        Memory.Bytecode.HostComposition.errors
          (Memory.Read.configuredRoundError plan c.logKRam c.logT)
          (atNode um.uniform (vs.map Prod.snd ++ ns)) :=
    fun w => (rdraws.prepend um.uniform w _).2.trans (by rw [rprice]; rfl)
  by_cases occ : occupiedFamilies g ≠ []
  · have present : rp ≠ [] := by
      intro empty
      exact occ (List.map_eq_nil_iff.mp empty)
    have first := CrossingRegistration.carry_checked (CrossingRegistration.occupied_read c B
      s.checked.trace rp hooks reads.toInput target d carry present (separated occ)) pending
    refine Checked.weaken (checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3)
      rest follows h d _ (vs.map Prod.snd ++ ns) prices first ?_) ?_ (fun _ _ ok => ok)
    · intro tr rd _
      have kept : rd.2.2 = d := EpochReadChecked.read_stable c B s.checked.trace rp hooks
        reads.toInput target d tr
      refine Checked.weaken (value_return s y d valid good pending next runs vs ns vdraws vprice
        tail tr (follows rd.2.1)) ?_ (fun _ _ ok => ok)
      rintro ⟨values, vector, fixed⟩
      exact ⟨⟨kept, values, vector, trivial⟩, fixed⟩
    · rintro ⟨⟨input, _⟩, lift⟩
      exact lift input
  · have nil : plan = [] := by
      change (Epoch1.readPlan g).toPortPlan = []
      rw [Epoch1.readPlan, not_not.mp occ, List.map_nil]
      rfl
    have first := CrossingRegistration.carry_checked (EpochReadChecked.checked_read c B
      s.checked.trace rp hooks reads.toInput target d carry) pending
    refine Checked.weaken (checked_split_at_batch (b := mid) read (PhaseMap.hosted .memoryRead 3)
      rest follows h d _ (vs.map Prod.snd ++ ns) prices first ?_) ?_ (fun _ _ ok => ok)
    · intro tr rd _
      have kept : rd.2.2 = d := EpochReadChecked.read_stable c B s.checked.trace rp hooks
        reads.toInput target d tr
      have point : (Memory.Read.ConfiguredOutput.native plan rd.2.1).p = reads.toInput.p :=
        readProtocol_point c B s.checked.trace rp hooks (reads.toInput, target) d tr
      refine Checked.weaken (value_return s y d valid good pending next runs vs ns vdraws vprice
        tail tr (follows rd.2.1)) ?_ (fun _ _ ok => ok)
      rintro ⟨values, _, fixed⟩
      refine ⟨⟨kept, CrossingRegistration.NativeSlotReturn.nil_values c B s.checked.trace plan
        nil hooks rd.2.1 d ?_, trivial⟩, fixed⟩
      rw [point]
      exact values
    · rintro ⟨⟨input, _⟩, lift⟩
      exact lift input

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryRead
