import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Rows

/-!
# Public RAM checks on the selected trace

The reconstructed list is a permutation of the committed parts of the
execution records. Protection therefore applies to the very updates used
by the verifier. The constraint equations give the masked final output.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalIO

open Interactive Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration CrossingRegistration.IntegerHost
open Protocol.Layout (ChunkWidths)
open Protocol.Tables (PublicRows logKRam logKBytecode)
open Constraints.Run.Epoch1 (selectedRowsOfFrame records CrossingRow ProtectionHolds OutputsAgree)
open private LocalMachine.rebuild LocalMachine.honestEncoding_committed LocalMachine.reorder from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine
open private LocalRows.projected LocalRows.transported from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Rows

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- Committed updates and native stores both leave protected words unchanged. -/
private theorem protected_rows (committed : Committed i d) :
    let sheet := d.2 ⟨0, Nat.two_pow_pos _⟩
    ProtectionHolds i.frame.widths (MachineRows.fields sheet) (MachineRows.history i d)
      (rows i) i.base.protectedWords := by
  intro sheet
  obtain ⟨tab, rs, ms, enc, _, _, _, proj, bundle, _⟩ := committed.encoding
  obtain ⟨σ, prem⟩ := committed.execution.finalState
  have agree : Constraints.Run.NativeAgree i.frame.widths sheet tab := proj.native
  obtain ⟨valid, _, updates, rebuilt⟩ := LocalMachine.rebuild i d prem enc agree bundle.2
  have honest := LocalMachine.reorder
    (LocalMachine.honestEncoding_committed enc.toHonestEncoding) rebuilt
  have normal := MachineProof.noExpansion (cfg := s.configuration) i.scope
  have protection : Constraints.Run.ProtectionHolds i.frame.widths (MachineRows.fields tab)
      (records sheet i.frame.widths (rows i) (MachineRows.history i d)) (rows i)
      i.base.protectedWords := by
    cases enabled : s.configuration.zicclsm with
    | true =>
      exact Machine.Run.Replay.protection ⟨enabled, normal⟩ prem honest F128 _
        committed.execution.keeps
    | false =>
      exact Machine.Run.AlignedEncoding.protection
        ⟨⟨enabled, normal⟩, committed.execution.valid.programAligned⟩ prem honest F128 _
          committed.execution.keeps
  apply (Constraints.Run.Epoch1.protectionHolds_iff sheet i.frame.widths (rows i)
    (MachineRows.history i d) valid updates (MachineRows.fields sheet) i.base.protectedWords).mpr
  have reads := agree.reads F128
  refine ⟨?_, protection.2⟩
  unfold Protocol.ProtectedStoresKeep Protocol.Tables.store
  rw [reads.ramEq, reads.incEq, reads.fetchEq]
  exact protection.1

/-- Reindex protection at the public reader's RAM and cycle dimensions. -/
private theorem protected_reader (committed : Committed i d) :
    let r := reader i
    ProtectionHolds r.admitted.widths (MachineRows.bits i d) (MachineRows.history i d)
      r.program.pub r.admitted.protectedWords := by
  intro r
  obtain ⟨pub, _⟩ := selectedRowsOfFrame i.frame i.base i.source i.sourceProgram
    rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  have move (t : ℕ) (w : ChunkWidths) (p : PublicRows (logKRam w) (logKBytecode w))
      (ht : t = s.logT) (hw : w = i.frame.widths) (hp : HEq p (rows i)) :
      let tab := fun j => d.2 ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j)
      ProtectionHolds w (MachineRows.fields tab) (MachineRows.history i d) p
        i.base.protectedWords := by
    subst t w
    obtain rfl := eq_of_heq hp
    exact protected_rows i d committed
  have trace : MachineRows.nativeTrace i d =
      (Original.oracles i.frame r.admitted r.time).trace d.2 := (r.physical d.2).2.2.2.1
  change ProtectionHolds r.admitted.widths (MachineRows.fields (MachineRows.nativeTrace i d))
    (MachineRows.history i d) r.program.pub r.admitted.protectedWords
  rw [r.protection, trace]
  exact move _ _ r.program.pub r.time.symm r.widths.symm (r.pub.trans pub.symm)

/-- Transport both public checks together to any reader with these projections. -/
private theorem checks (committed : Committed i d)
    {a : Admitted} (n : Memory.Bytecode.NativeConfiguration a) (sheet : BitTable a)
    (history : List CrossingRow) (admitted : a = (reader i).admitted)
    (program : HEq n (reader i).program) (trace : HEq sheet (MachineRows.nativeTrace i d))
    (rowsEq : history = MachineRows.history i d) :
    ProtectionHolds a.widths (fieldTable sheet) history n.pub a.protectedWords ∧
    OutputsAgree a.widths (fieldTable sheet) history n.pub := by
  obtain ⟨valid, _, deltas, eqs⟩ := LocalRows.transported i d committed n sheet history
    admitted program trace rowsEq
  refine ⟨?_, (Constraints.Run.Epoch1.outputsAgree_iff sheet a.widths n.pub history
    valid deltas (fieldTable sheet)).mpr eqs.outputs⟩
  subst a history
  rw [eq_of_heq program, eq_of_heq trace]
  exact protected_reader i d committed

/-- The joint host uses the same rows as the machine replay. -/
private theorem at_host (k : PackedInput.Input i)
    (x : (SparseReport.selected k.u k.v k.a).bundle.Data)
    (committed : Committed i d) (joint : PublicVerifier.JointAt k x d.2) :
    let b := k.host.bridge
    let bits := fieldTable (Placed.trace k.host.placed x)
    let history := Placed.rows k.host.placed x
    ProtectionHolds b.admitted.widths bits history b.bytecode.pub b.admitted.protectedWords ∧
    OutputsAgree b.admitted.widths bits history b.bytecode.pub := by
  obtain ⟨trace, scan⟩ := LocalRows.projected i d k x joint
  exact checks i d committed k.host.bridge.bytecode _ _ k.selected.admitted
    k.selected.bytecode trace scan

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalIO
