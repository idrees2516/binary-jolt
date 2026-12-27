import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Batches
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Memory

/-!
# The router facts through the reserved memory suffix

After the cycle batch, the reserved suffix prepares the M records, reads RAM, checks the
values and runs bytecode and the final opening. Together these batches test three facts at
the sampled points. The router mirrors vanish, the public halt check passes and the entry
residual is zero. Record preparation and the value batch keep the facts. The read rounds
carry the mirrors to the RAM read point. The bytecode batch and the final opening test them
there.

## Main results

* `memory_suffix_router_facts`: the suffix after the cycle batch tests `RouterFacts` at the
  price of `memory_suffix_checked`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly

open Interactive Interaction PFunctor FreeM Hosted Verifier Verifier.Transcript
open Integer.Bridge CrossingRegistration
open Router.Slots (Checked)
open Reduce.Ports.Epoch1 (Geometry crossingShapes portProtocolSpec)
open Verifier.Stages.Reduce.Cycles (degree)
open Memory.Bytecode (configuredHaltCheck entryResidualAt)
open Ledger
open PathBudget (atNode)

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (m : MJoin v) (s : IntegerSource m p) (y : CycleResult m.toJoinHost s.checked.links p)

/-- **The router facts at the sampled points.** The mirror residuals vanish at the slot point,
the cycle point and the fixed RAM coordinates `points`. The public halt check passes, and the
entry residual vanishes at the low slot coordinates.

These are the premises of `NativeObligations.chunk_entry_polynomial`. The trace is sheet zero of
the committed table.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
def RouterFacts (d : B.Data) (points : List F128) : Prop :=
  Configured.MirrorCarry (s.checked.trace d) (s.checked.slotPoint y)
      (m.toJoinHost.cyclePoint y.after.output) points ∧
    configuredHaltCheck v.admitted s.checked.native = true ∧
    entryResidualAt v.admitted (s.checked.trace d)
      (s.checked.slotPoint y ∘ Router.Slots.bitSlot) = 0

/-- **The read point of the RAM read batch**, address coordinates first. -/
abbrev readPoints (r : Memory.Read.ConfiguredOutput (readConfig v.bytecode)
    (Epoch1.readPlan (portGeometry p.frame)).toPortPlan) : List F128 :=
  let n := Memory.Read.ConfiguredOutput.native (Epoch1.readPlan (portGeometry p.frame)).toPortPlan r
  List.ofFn (Fin.append n.aRam n.r₄)

/-- **Bytecode and the final opening test the router facts.** The configured bytecode identity
holds at the actual host return. It gives the halt check, the entry residual and the bytecode
mirrors.
The canonical claims of the final opening give the RAM and position mirrors.

The price is that of `bytecode_preparation_checked`.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
theorem bytecode_router_facts {c : PointerCertificateView v}
    (claims : MemoryClaims (geometry := portGeometry p.frame) v.bytecode
      (committedTable v) ((Crossings.fromRouter y.after).sources s.checked.records))
    (prepared : RecordPreparation v c (Integer.Bridge.readPlan v).length)
    (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire] :
    let g := Geometry.ofPlaced p.frame
    let view := committedTable v
    let r := integerRecord m y.after prepared
    let rest := fun out : s.checked.BytecodeResult [r] =>
      let pointer := integerTensors m y.after prepared (shapes := crossingShapes g) out.hosted
      let advice := front.front.endpoints.advice.map (front.physical.adviceClaim view)
      s.checked.finish y claims out.address (fun _ =>
        ⟨integerColumn m y.after prepared, pointer ++ advice⟩)
        out.ports.draws out.ports.point out.ports.fields access.opening
    let tail := s.checked.withBytecode y claims [r] rest
    let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
    let rows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape v.admitted) (r.shape :: crossingShapes g))
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    ∀ runs : tail.Follows wire, Checked (tail.run wire runs) d
      (RouterFacts m s y d (readPoints claims.read)) (fun _ _ => True)
      (atNode u.uniform (rows.map Prod.snd ++ last)) := by
  intro g view r rest tail width rows ns last runs
  refine (bytecode_preparation_checked m s y claims prepared front access d
    (wire := wire) runs).weaken ?_ (fun _ _ h => h)
  rintro ⟨⟨_, _, before, _, out, _, canonical, _⟩, _⟩
  exact ⟨NativeObligations.sampled_router_mirrors s.checked y d claims
      (committed_cells_binary v d) before out.address canonical,
    Configured.BaseResiduals.bytecode (x := s.checked.bytecode y claims)
      (b := s.checked.trace d) before.1⟩

/-- **The memory batches carry the router facts to the read point.** The read rounds restrict
the mirrors to the read point. They start from the empty coordinate list. The halt and entry facts
are fixed, and the value batch keeps all three.

The read price is given as a premise, because it depends on the ledger rows of the read
batch.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memory_batches_router_facts {q wire : OracleProtocolSpec}
    [uq : Choreo.HasUniformChallenges q] [u : Choreo.HasUniformChallenges wire] (d : B.Data)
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
    (later : ∀ cl, Checked ((next cl).run q (runs cl)) d
      (RouterFacts m s y d (readPoints cl.read)) (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((s.checked.withMemory y (fun cl _ => next cl)).run wire h) d
      (RouterFacts m s y d []) (fun _ _ => True)
      (atNode u.uniform (rs.map Prod.snd ++ (vs.map Prod.snd ++ ns))) := by
  let g := portGeometry p.frame
  let fixed := configuredHaltCheck v.admitted s.checked.native = true ∧
    entryResidualAt v.admitted (s.checked.trace d)
      (s.checked.slotPoint y ∘ Router.Slots.bitSlot) = 0
  have first := EpochReadChecked.checked_restriction (readConfig v.bytecode) B
    s.checked.trace (Epoch1.readPlan g)
    (readHooks (geometry := g) v.bytecode
      ((Crossings.fromRouter y.after).sources s.checked.records))
    (y.reads v.bytecode).toInput (slotTarget g y.fields) d
    ((Configured.mirror_carry (s.checked.trace d) (s.checked.slotPoint y)
      (m.toJoinHost.cyclePoint y.after.output)).and (.const fixed))
  exact memory_batches_checked m s y d (after := fun r => RouterFacts m s y d (readPoints r))
    next runs h rs vs ns rdraws vdraws rprice
    (first.weaken (fun facts => ⟨facts.1, facts.2⟩) (fun _ _ h => h)) later

/-- **The suffix after the cycle batch tests the router facts.** Record preparation keeps the
facts. The memory batches carry them to the read point, where bytecode and the final opening
test them.

The price is that of `memory_suffix_checked`. The read price is a premise, as in
`memory_batches_router_facts`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memory_suffix_router_facts (c : PointerCertificateView v)
    (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    (rs vs : List PublicRows.Row)
    (rdraws : MemoryBudget.Draws (Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs)
    (rprice : BinaryDraws.price (s := Memory.Read.configuredProtocolSpec
      (Epoch1.readPlan (portGeometry p.frame)).toPortPlan v.admitted.logKRam v.admitted.logT) rs =
      Memory.Read.configuredRoundError (Epoch1.readPlan (portGeometry p.frame)).toPortPlan
        v.admitted.logKRam v.admitted.logT)
    (vdraws : BinaryDraws (Memory.Value.valueEvaluationProtocolSpec v.admitted.logT
      (Memory.Read.writerCount (Epoch1.readPlan (portGeometry p.frame)).toPortPlan)) vs)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (runs : (withInteger m s c front access y).Follows wire) :
    let g := Geometry.ofPlaced p.frame
    let view := committedTable v
    let width := 17 + Memory.Bytecode.addedDraws v.bytecode (bytecodeOccupancy p.frame)
    let rows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape v.admitted) (recordShape v c :: crossingShapes g))
    let ns := (OpeningRows.window view view.grows).map Prod.snd
    let last := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction v.admitted.logT (degree v.admitted) ++ ns)
    Checked ((withInteger m s c front access y).run wire runs) d
      (RouterFacts m s y d []) (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        (rs.map Prod.snd ++ (vs.map Prod.snd ++ (rows.map Prod.snd ++ last))))) := by
  intro g view width rows ns last
  let _ : Choreo.HasUniformChallenges (integerJointMoves m s c front access).spec :=
    ⟨(integerJointMoves m s c front access).uniform⟩
  let _ : Choreo.HasUniformChallenges (integerMemoryMoves m s c front access).spec :=
    ⟨(integerMemoryMoves m s c front access).uniform⟩
  let facts := RouterFacts m s y d []
  let reads := Integer.Bridge.readPlan v
  have first : Checked (prepareSharedRecords v c (m.toJoinHost.cyclePoint y.after.output)
      reads.length (m.mInput y.after.output y.after.outcome)) d facts
      (fun _ _ => facts) (sharedRecordRbrError v c reads.length) :=
    ⟨HostProofs.staticTree fun _ accepted => accepted.2⟩
  refine memory_suffix_split m s y c front access d runs _ first ?_
  intro prep
  refine memory_batches_router_facts m s y (q := (integerJointMoves m s c front access).spec) d
    (integerAfterMemory m s y c front access prep)
    (integerAfterMemory_follows m s y c front access prep)
    (integer_memory_follows m s y c front access prep) rs vs (rows.map Prod.snd ++ last)
    rdraws rprice vdraws ?_
  intro cl
  exact bytecode_router_facts m s y cl prep front access d
    (wire := (integerJointMoves m s c front access).spec)
    (integerAfterMemory_follows m s y c front access prep cl)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly
