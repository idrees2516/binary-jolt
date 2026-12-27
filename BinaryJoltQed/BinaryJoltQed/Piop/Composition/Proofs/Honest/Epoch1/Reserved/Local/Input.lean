import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Bridge
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Records

/-!
# The selected arithmetic stage on the first message

The package chosen before the first message may use different indices for the
same table. Transport the original encoding along the public equalities once.
The integer checks and every subsequent registration then use the same records.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalInput

open Interactive Integer Integer.Bridge Rv64i
open Integer.Records (SparseChecksHold)
open CrossingRegistration.IntegerHost
open Spec.Epoch1 (Shape Instance PlacedHeader)
open Commitment (Bundle Committed reader)
open Constraints.Run (ValidInstance HonestEncoding NativeAgree MRecord)
open Protocol.Tables (PublicRows logKRam logKBytecode)
open private LocalBridge.placement LocalBridge.reads from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Bridge
open private LocalPacking.decoded from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Packing
open private LocalRecords.checks LocalRecords.bridge from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Records
open private LocalMachine.replay from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- Project sheet zero through the selected dimension equalities. -/
private theorem zero_sheet {l t : ℕ}
    (w : Fin (2 ^ l) → Fin (2 ^ t) → Fin 256 → Bool)
    (hl : l = s.placement.logSheets) (ht : t = s.logT) (same : HEq w d.2) :
    HEq (w ⟨0, Nat.two_pow_pos _⟩) (d.2 ⟨0, Nat.two_pow_pos _⟩) := by
  subst l t
  rw [eq_of_heq same]

/-- The native agreement, valid program and execution all use the same row indexing. -/
private theorem reindex {t : ℕ} {cfg : Bytecode.Configuration} {widths : Protocol.Layout.ChunkWidths}
    {p : PublicRows (logKRam widths) (logKBytecode widths)}
    {sheet : Fin (2 ^ t) → Fin 256 → Bool}
    (ht : t = s.logT) (hc : cfg = s.configuration) (hw : widths = i.frame.widths)
    (hp : HEq p (rows i)) (hs : HEq sheet (d.2 ⟨0, Nat.two_pow_pos _⟩))
    {tab : Fin (2 ^ s.logT) → Fin 256 → Bool} {rs : List StraddleRecord} {ms : List MRecord}
    (execution : HonestExecution i)
    (enc : HonestEncoding s.configuration encodeIntegerFields i.frame.widths (rows i) i.source
      (window i) (Run.initialState (rows i)) (2 ^ s.logT) tab rs ms)
    (native : NativeAgree i.frame.widths (d.2 ⟨0, Nat.two_pow_pos _⟩) tab) :
    ∃ (win : Window (2 ^ logKRam widths)) (final : State (2 ^ logKRam widths))
      (table : Fin (2 ^ t) → Fin 256 → Bool),
      ValidInstance cfg t widths p win.lowestAddress i.source ∧
      HonestEncoding cfg encodeIntegerFields widths p i.source win (Run.initialState p)
        (2 ^ t) table rs ms ∧
      run i.source win (2 ^ t) (Run.initialState p) = some final ∧ NativeAgree widths sheet table := by
  subst t cfg widths
  obtain ⟨σ, prem⟩ := execution.finalState
  rw [eq_of_heq hp, eq_of_heq hs]
  exact ⟨window i, σ, tab, execution.valid, enc, prem.runs, native⟩

/-- Changing the name of the placed header preserves the whole record writer. -/
private theorem transport_cells {f : PlacedHeader} (frame : f = i.frame)
    {tab : Fin (2 ^ s.logT) → Fin 256 → Bool} {rs : List StraddleRecord} {ms : List MRecord}
    (written : d.2 = i.frame.placeRecords tab rs ms) :
    ∃ table, HEq d.2 (f.placeRecords table rs ms) := by
  subst f
  exact ⟨tab, heq_of_eq written⟩

variable (k : PackedInput.Input i)

/-- The arithmetic projection satisfies its equations, and its live record reads
agree with every bridge that uses the original pointers and tiles. -/
private theorem projection (committed : Committed i d) :
    let plan := packedPlan k.u.packing
    let w := k.read d.2
    IntegerEquationsHold plan.system (plan.witnessBits w) ∧
    (∀ op j, j < plan.layout.counts op → SparseChecksHold op (plan.recordsOf w op j)) ∧
    ∀ {B : OracleBundle} (view : BridgeView B) (read : B.Data → k.u.packing.placement.Witness)
      (data : B.Data), read data = w →
      k.u.packing.placement.SameCommitment read view →
      k.u.packing.placement.ReadsDigits read view →
      plan.placedBridge w view data ∧ view.pointer.OneHot view.live data ∧
      plan.BridgeHolds w view data ∧ BytecodeSelected view data := by
  intro plan w
  obtain ⟨tab, rs, ms, enc, written, fits, rep, proj, _⟩ := committed.encoding
  obtain ⟨table, placed⟩ := transport_cells i d k.frame written
  have same : HEq w (k.u.frame.placeRecords table rs ms) := (k.original d.2).trans placed
  have ht : plan.logT = s.logT := k.u.time.trans (congrArg PlacedHeader.logT k.frame)
  have hw : plan.widths = i.frame.widths := k.u.widths.trans (congrArg PlacedHeader.widths k.frame)
  have hc : plan.configuration = s.configuration :=
    k.u.configuration.trans (congrArg (fun f : PlacedHeader => f.registration.configuration) k.frame)
  have hs : HEq (plan.native w) (d.2 ⟨0, Nat.two_pow_pos _⟩) :=
    zero_sheet d w (k.u.sheets.trans (congrArg (fun f : PlacedHeader => f.placement.logSheets)
      k.frame)) ht (k.original d.2)
  obtain ⟨pub, _⟩ := Constraints.Run.Epoch1.selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have hp : HEq plan.pub (rows i) := k.pub.trans ((reader i).pub.trans pub.symm)
  obtain ⟨win, final, t, valid, encoded, runs, native⟩ :=
    reindex i d ht hc hw hp hs committed.execution enc.toHonestEncoding proj.native
  have lengths : ∀ op, (ms.filter fun r => r.op = op).length = k.u.layout.layout.counts op :=
    fun op => (fits.1 op).trans (congrFun k.counts op).symm
  have bounded : ∀ x ∈ ms, x.cycle < 2 ^ k.u.layout.logT := by
    change ∀ x ∈ ms, x.cycle < 2 ^ plan.logT
    rw [ht]
    exact rep.2
  have decoded := LocalPacking.decoded k.u table rs ms same k.v lengths bounded
  obtain ⟨equations, checks⟩ := LocalRecords.checks (plan := plan) (w := w)
    valid encoded runs native decoded lengths
  refine ⟨equations, checks, ?_⟩
  intro B view read data original commitment digits
  have result := LocalBridge.placement k.u k.v table rs ms lengths bounded commitment digits data
    ((heq_of_eq original).trans same)
  rw [original] at result
  exact ⟨result.1, result.2, LocalRecords.bridge (plan := plan) (w := w)
    valid encoded runs native decoded lengths view data result.1⟩

/-- The first message passes the selected stage, including each sparse class check. -/
private theorem stage_input (committed : Committed i d) :
    let stage := (k.u.front k.v k.a).stage
    ((), k.read d.2) ∈ stage.inputLanguage ∧
      ∀ op j, j < stage.plan.layout.counts op →
        SparseChecksHold op (stage.plan.recordsOf (k.read d.2) op j) := by
  obtain ⟨equations, checks, _⟩ := projection i d k committed
  exact ⟨⟨Set.mem_univ _, equations⟩, checks⟩

/-- Equality of the first sheet carries the position selectors to the extended bundle. -/
private theorem position {a : Verifier.Admitted} {trace : BitTable a}
    (committed : Committed i d) (ht : a.logT = s.logT)
    (same : HEq trace (d.2 ⟨0, Nat.two_pow_pos _⟩)) :
    Protocol.PositionSelected (fieldTable trace) := by
  have move {t : ℕ} (bits : Fin (2 ^ t) → Fin 256 → Bool)
      (time : t = s.logT) (eq : HEq bits (d.2 ⟨0, Nat.two_pow_pos _⟩)) :
      Protocol.PositionSelected (MachineRows.fields bits) := by
    subst t
    rw [eq_of_heq eq]
    exact (LocalMachine.replay i d committed).2.2.2.position
  exact move trace ht same

/-- The bridge and the one-hot check use the rebound endpoint order, with no
change in the pointer columns or the public program. -/
private theorem registered (committed : Committed i d)
    (x : (SparseReport.selected k.u k.v k.a).bundle.Data)
    (original : (SparseReport.selected k.u k.v k.a).queries.original.f x = k.read d.2)
    {claims : MEndpoints} {plan : CyclePlan k.host.bridge} (order : EndpointOrder plan claims) :
    let stage := (k.u.front k.v k.a).stage
    let w := k.read d.2
    let view := order.registeredView
    stage.plan.placedBridge w view x ∧ HEq (view.trace x) (stage.plan.native w) ∧
      stage.plan.BridgeHolds w view x ∧ view.pointer.OneHot view.live x ∧
      Protocol.PositionSelected (fieldTable (view.trace x)) ∧ BytecodeSelected view x := by
  intro stage w view
  let read := (SparseReport.selected k.u k.v k.a).queries.original.f
  have same := k.host.commitment
  have rebound : k.u.packing.placement.SameCommitment read view :=
    ⟨same.traceLength, same.counts, same.ranks, same.configuration, same.widths, same.publicRows,
      same.trace, same.indicators⟩
  have digits : k.u.packing.placement.ReadsDigits read view :=
    LocalBridge.reads k.u k.v k.host k.selected
  obtain ⟨placed, hot, bridge, selected⟩ :=
    (projection i d k committed).2.2 view read x original rebound digits
  have trace : HEq (view.trace x) (stage.plan.native w) := by
    have eq := rebound.trace x
    rw [show read x = w from original] at eq
    exact eq
  have time : stage.plan.logT = s.logT := k.u.time.trans (congrArg PlacedHeader.logT k.frame)
  have sheet : HEq (stage.plan.native w) (d.2 ⟨0, Nat.two_pow_pos _⟩) :=
    zero_sheet d w (k.u.sheets.trans (congrArg (fun f : PlacedHeader => f.placement.logSheets)
      k.frame)) time (k.original d.2)
  exact ⟨placed, trace, bridge, hot,
    position i d committed (bridge.traceLength.trans time) (trace.trans sheet), selected⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalInput
