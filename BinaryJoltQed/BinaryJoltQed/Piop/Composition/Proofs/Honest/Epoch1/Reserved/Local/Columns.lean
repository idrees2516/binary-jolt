import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.HostFinish

/-!
# The columns and tensors at the reserved finish

The increment and address surround the possible bridge column. The store
tensor uses its earlier sampled point, independently of the late parameters.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalColumns

open Interactive Interaction Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Reduce.Cycles Reduce.Ports.Epoch1
open Reduce.Ports (PortClaimsHold)
open PacketClaims (Canonical Added Blocks Delta reductionInput columnAt)
open CrossingRegistration
open private cycleUpstream column_sum reduction_complete from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Reduction
open private increment_columns from BinaryJoltQed.Piop.Composition.Proofs.Honest.Columns

open private HostFinish.transport from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.HostFinish
open Protocol
open EvalContext (mleAt slice)

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle}
    {p : Placement v} {host : JoinHost a o} (s : CycleSource host p)
    (y : CycleResult host s.links p)
    (claims : MemoryClaims (geometry := portGeometry p.frame) s.native v
      ((Crossings.fromRouter y.after).sources s.records))
    {pre : List (Reduce.Ports.HostedClaim o.bundle)}

/-- Shared code and relative address are evaluated at the router points. -/
private theorem shared (d : o.bundle.Data) (out : host.Output) :
    let r := host.cyclePoint out
    let x := slice (host.native.batch.outputSlotPoint (host.nativeOut out)) 0 6
    let bits := fieldTable (s.trace d)
    (s.links.openingAt out.linked out.point d).cells = fun _ =>
      ⟨Straddle.tableValue (Tables.fetch a.widths bits (Memory.Bytecode.straddleRowTable s.native)) r,
        Straddle.tableValue (fun j => addressValue a.widths x (s.trace d j)) r⟩ := by
  intro r x bits
  have code : s.links.shared out.linked d .code =
      Tables.fetch a.widths bits (Memory.Bytecode.straddleRowTable s.native) := by
    funext j
    rfl
  have address : s.links.shared out.linked d .address =
      fun j => addressValue a.widths x (s.trace d j) := by
    unfold x
    rw [(s.output_points out).1]
    funext j
    rfl
  have point : r = out.point := (s.output_points out).2.1
  dsimp only [KeyLinks.openingAt, StraddleLinks.openingAt, KeyLinks.toStraddleLinks]
  rw [code, address, point]

/-- The key opening supplies both shared cells, while the native opening supplies Inc. -/
private theorem router (d : o.bundle.Data)
    (keys : ((keyBatch host s.links).crossing y.result).cells =
      (s.links.openingAt y.after.output.linked y.after.output.point d).cells)
    (inc : (host.cells y.after.output).increment =
      fun _ => Router.Cycles.tableAt a (Tables.incTable (fieldTable (s.trace d)))
        (slice (s.slotPoint y) 0 6) (host.cyclePoint y.after.output)) :
    let bit := slice (s.slotPoint y) 0 6
    let cycle := host.cyclePoint y.after.output
    (∀ load, (s.keyOpenings y).values.increment load =
      Router.Cycles.tableAt a (Tables.incTable (fieldTable (s.trace d))) bit cycle) ∧
    (∀ on, ((s.keyOpenings y).cells.cells on).address =
      mleAt cycle (fun j => addressValue a.widths bit (s.trace d j))) ∧
    (∀ on, ((s.keyOpenings y).cells.cells on).code =
      mleAt cycle (Tables.fetch a.widths (fieldTable (s.trace d))
        (Memory.Bytecode.straddleRowTable s.native))) := by
  let k := keyBatch host s.links
  let out := k.joinOutput y.result
  let fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) y.families
  have both := keys.trans (shared s d y.after.output)
  simp only [Straddle.tableValue, Router.Cycles.eval_table_eq_mleAt] at both
  have increment := (congrArg (fun w => (host.cells w).increment) y.same.symm).trans inc
  exact HostFinish.transport fit.load fit.store (host.cells out) (k.crossing y.result)
    _ _ _ increment both

/-- The bridge contributes exactly its listed column between the two optional claims. -/
private theorem added (bridge : Option (AddedColumnClaim 256)) (d : o.bundle.Data)
    (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (reported :
      let bit := Protocol.EvalContext.slice (s.slotPoint y) 0 6
      let cycle := host.cyclePoint y.after.output
      (∀ load, (s.keyOpenings y).values.increment load =
        Router.Cycles.tableAt a (Protocol.Tables.incTable (fieldTable (s.trace d))) bit cycle) ∧
      (∀ on, ((s.keyOpenings y).cells.cells on).address =
        Protocol.EvalContext.mleAt cycle (fun j => addressValue a.widths bit (s.trace d j))))
    (prepared : Added v bridge.toList d (host.cyclePoint y.after.output)) :
    Added v (s.addedColumns y fun _ => bridge) d (host.cyclePoint y.after.output) := by
  have rows : (fun j => sheetZero (v.traceRow d j)) =
      fieldTable (s.trace d) :=
    RecordValueChecked.same_trace s y d binary
  have row (j : Fin (2 ^ a.logT)) :
      sheetZero (v.traceRow d j) = fieldTable (s.trace d) j :=
    congrFun rows j
  let bit := Protocol.EvalContext.slice (s.slotPoint y) 0 6
  intro col mem
  dsimp only [CycleSource.addedColumns] at mem
  change col.value = ∑ j, Protocol.eq (host.cyclePoint y.after.output) (Protocol.bits j) *
    ∑ k, col.columnWeight k * sheetZero (v.traceRow d j) k
  rcases List.mem_append.mp mem with earlier | address
  · rcases List.mem_append.mp earlier with load | integer
    · split at load
      next present =>
        obtain rfl := List.mem_singleton.mp load
        refine (reported.1 present).trans ?_
        rw [Router.Cycles.tableAt, Protocol.EvalContext.mleAt]
        refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
        rw [row j]
        exact increment_columns (fieldTable (s.trace d)) j bit
      next => contradiction
    · split at integer
      next => exact prepared col integer
      next => contradiction
  · split at address
    next present =>
      obtain rfl := List.mem_singleton.mp address
      refine (reported.2 present).trans ?_
      unfold Protocol.EvalContext.mleAt
      refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
      rw [row j]
      change addressValue a.widths bit (s.trace d j) =
        ∑ k, addressValue p.frame.widths bit (fun i => i == k) * fieldTable (s.trace d) j k
      rw [p.widths]
      exact address_linear a.widths bit (s.trace d j)
    next => contradiction

open BinaryJoltQed.Records.PublicTiles (cubeWeight)

/-- Recover the earlier increment from the checked store message. The
registration can use any fixed pointer source. Only the message is evaluated
on the sheets, and its tensor covers every allocated rank.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
private theorem delta_of_reply (out : s.BytecodeResult pre) (d : o.bundle.Data)
    (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (sel : Selection p.frame .store) (src : Sources o.bundle)
    (registered : host.registered.store = sel.entry src)
    (reply : ∀ x, sel.sample = some x →
      x.message = Commitment.liveMessage p s.native .store x.point d) :
    Delta (s.packet y claims out.ports.draws out.ports.point out.ports.fields)
      (placedRows p.frame (p.bit d)) := by
  intro inc sent
  change increment (Crossings.fromRouter y.after) = some inc at sent
  cases found : Crossings.fromRouter y.after .store with
  | none => simp [increment, found] at sent
  | some entry =>
    obtain ⟨mem, kind⟩ := registered_of_selected (host := host) (after := y.after) found
    change entry.crossing ∈ host.registered.load.toList ++ host.registered.store.toList at mem
    have store : entry.crossing ∈ (sel.entry src).toList := by
      rcases List.mem_append.mp mem with load | store
      · have wrong := (host.registered.load_kind _ (Option.mem_toList.mp load)).symm.trans kind
        cases wrong
      · rw [registered] at store
        exact store
    have hit : sel.entry src = some entry.crossing := Option.mem_def.mp (Option.mem_toList.mp store)
    unfold Selection.entry at hit
    obtain ⟨x, picked, same⟩ := Option.map_eq_some_iff.mp hit
    have info := reported_increment p s.native d x binary
    obtain ⟨target, fourth⟩ : ∃ t, x.sent.delta = some t :=
      ⟨x.sent.delta.getD 0, info.1⟩
    let actual : Increment := ⟨cubeWeight (records x.point), theta x.point, target⟩
    have selected : increment (Crossings.fromRouter y.after) = some actual := by
      have identified : entry = { entry with crossing := x.gather src } :=
        congrArg (fun g => { entry with crossing := g }) same.symm
      rw [identified] at found
      simp [increment, found, Sample.gather, fourth, actual]
      rfl
    have equal := Option.some.inj (sent.symm.trans selected)
    subst inc
    have evaluated := sub_eq_zero.mp (info.2.2.1 (reply x picked))
    have target_eq : target = x.sent.delta.getD 0 := by rw [fourth, Option.getD_some]
    refine Eq.trans ?_ (tensor_eval p (Packet.deltaClaim (.ofPlaced p.frame) actual) d
      binary)
    exact target_eq.trans evaluated.symm


/-- The last reduction consumes the actual prefix and packet on the same datum. -/
private theorem finish (out : s.BytecodeResult pre) (d : o.bundle.Data)
    (single : v.logTraceSheets = 0) (binary : ∀ i j, v.cells d i j = 0 ∨ v.cells d i j = 1)
    (integer : IntegerClaims v) (opening : LastOpening v) (agrees : opening.Holds d)
    (native : Canonical v (s.nativeInput y claims out.address) d)
    (columns : Added v (s.addedColumns y fun _ => integer.bridge) d (host.cyclePoint y.after.output))
    (tensors : PortClaimsHold v d integer.tensors)
    (blocks : Blocks (s.packet y claims out.ports.draws out.ports.point out.ports.fields)
      (placedRows p.frame (p.bit d)))
    (delta : Delta (s.packet y claims out.ports.draws out.ports.point out.ports.fields)
      (placedRows p.frame (p.bit d))) :
    (s.finish y claims out.address (fun _ => integer) out.ports.draws out.ports.point
      out.ports.fields opening).CompleteAt d := by
  unfold CycleSource.finish
  extract_lets packet added first families shape input
  refine reduction_complete input opening d ?_ agrees
  let base := s.nativeInput y claims out.address
  refine FinishSupport.list_holds v base added families d single native ?_ ?_
  · have cycle : pointOf base.r₃ = host.cyclePoint y.after.output := by
      funext j
      change (Vector.ofFn (host.cyclePoint y.after.output))[j] = _
      simp
    rw [cycle]
    exact columns
  · intro claim mem
    rcases List.mem_append.mp mem with early | late
    · unfold first at early
      split at early
      · exact tensors claim early
      · contradiction
    · exact FinishSupport.packet_holds p packet d binary blocks delta claim late

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalColumns
