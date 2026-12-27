import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.BytecodeRows
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Record

/-!
# The shared address host with a leading record member

The record opens its own suffix at index zero. The first member of each occupied port
therefore sends its block one position later. All of the port terminals use this shifted
block, including members with no outputs of their own.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.RecordHost

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Hosted
open Verifier (Admitted)
open Verifier.Transcript (F128)
open Router.Slots (Checked Errors)
open Router.Cycles (ConfiguredOracles)
open Integer.Bridge (JoinHost)
open Reduce.Ports (StraddleFamily HostedClaim claimShapes claimMembers occupiedFamilies)
open Reduce.Ports.Epoch1
open Memory.Bytecode (configuredInputClaim configuredRowSum configuredOutputLanguage
  bytecode_native_terms_agree BytecodeMirrorsVanish BytecodeMirrorsVanishAt)
open Memory.Bytecode.HostComposition (errors)
open private SharedHost.attached_at SharedHost.sending_index SharedHost.honest_lookup
  SharedHost.blocks_ext SharedHost.cast_input from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.SharedHost
open private Reduce.Ports.HostPorts.pack from BinaryJoltQed.Piop.Reduce.Ports.Proofs.HostPorts
open private Memory.Bytecode.row_sum_eq_cube from BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Hosted
open private CheckedPorts.checked_host CheckedPorts.checked_guard CheckedPorts.coefficient_bound from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedPorts
open private Ledger.nodeError_one from BinaryJoltQed.Piop.Ledger.Proofs.Statements

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

section Blocks

variable {O : OracleBundle} {shape : NativeShape}
    (g : Geometry) (view : O.Data → Tables g) (input : Reduce.Ports.Epoch1.Input g)
    (z : Draws g) (r : HostedClaim O)

/-- The leading record displaces the first link claim by one slot in each family. -/
private theorem first_claim (f : StraddleFamily) (hf : g.ports.occupied f = true) :
    let e : CrossingMember g := ⟨f, .linkWeights,
      MemberKind.linkWeights.member g f input (parameters g z f),
      MemberKind.linkWeights.target g f input (parameters g z f)⟩
    ∃ he : e ∈ crossingMembers g input z,
      (hostClaims g view input z [r])[firstMember g 1 f]? =
        some (crossingClaim (O := O) g view input z 1 ⟨e, he⟩) := by
  intro e
  rw [hostClaims, firstMember, Nat.one_add, List.cons_append, List.getElem?_cons_succ]
  refine SharedHost.attached_at (crossingMembers g input z)
    (crossingClaim (O := O) g view input z 1) (x := e) ?_
  simp only [crossingMembers, occupiedFamilies, List.filter_cons, List.filter_nil]
  cases f with
  | load =>
    change g.ports.occupied StraddleFamily.load = true at hf
    cases g.ports.occupied StraddleFamily.store <;> rw [hf] <;> rfl
  | store =>
    change g.ports.occupied StraddleFamily.store = true at hf
    cases g.ports.occupied StraddleFamily.load <;> rw [hf] <;> rfl

/-- At the shifted position the honest packet still opens the family suffix. -/
private theorem honest_block (d : O.Data)
    (point : Fin (hostRounds shape (r.shape :: crossingShapes g)) → F128)
    (f : StraddleFamily) (hf : g.ports.occupied f = true) :
    let members := hostMembers g view input z [r]
    (List.ofFn fun j => List.ofFn (honestMemberOutputs shape members d point j)).getD
      (firstMember g 1 f) [] =
        List.ofFn (fieldOutputs input.shared (parameters g z f) (view d f)
          (tailPoint (g.recordBits f + 1) point)) := by
  obtain ⟨_, hit⟩ := first_claim g view input z r f hf
  exact SharedHost.honest_lookup (shape := shape) (hostClaims g view input z [r])
    (hostClaims_shapes g view input z [r]) d point hit

/-- The opening of the record and the occupied field blocks cover every nonempty
entry of the dependent output vector. -/
private theorem honest_reports (d : O.Data) (u : HostOutput shape (r.shape :: crossingShapes g))
    (record : u.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
      r.member.outputs d (tailPoint r.shape.windowLength u.1))
    (fields : ∀ f, g.ports.occupied f = true →
      (portOutput (shape := shape) g z [r] u).fields f =
        fieldOutputs input.shared (parameters g z f) (view d f)
          (tailPoint (g.recordBits f + 1) u.1)) :
    ∀ j, u.2.2.2.1 j = honestMemberOutputs shape (hostMembers g view input z [r]) d u.1 j := by
  refine SharedHost.blocks_ext (ss := r.shape :: crossingShapes g) u.2.2.2.1
    (honestMemberOutputs shape (hostMembers g view input z [r]) d u.1) ?_
  rintro ⟨_ | j, hj⟩ sends
  · have first := SharedHost.honest_lookup (shape := shape) (hostClaims g view input z [r])
      (hostClaims_shapes g view input z [r]) d u.1 (i := 0) (c := r) rfl
    refine Eq.trans ?_ first.symm
    simp [List.getD_eq_getElem?_getD]
    exact congrArg List.ofFn record
  · have bound : j < (crossingShapes g).length := Nat.lt_of_succ_lt_succ hj
    have hit : (crossingShapes g)[j]? = some ((crossingShapes g).get ⟨j, bound⟩) :=
      List.getElem?_eq_getElem bound
    obtain ⟨f, hf, eq⟩ := SharedHost.sending_index g hit sends
    have shift : j + 1 = firstMember g [r].length f := by
      rw [eq, firstMember, firstMember, Nat.zero_add, List.length_singleton, Nat.one_add]
    have packet := portOutput_fields (shape := shape) g z [r] u f hf
    have honest := honest_block (shape := shape) g view input z r d u.1 f hf
    change (List.ofFn fun i => List.ofFn (u.2.2.2.1 i)).getD (j + 1) [] =
      (List.ofFn fun i => List.ofFn
        (honestMemberOutputs shape (hostMembers g view input z [r]) d u.1 i)).getD (j + 1) []
    rw [shift]
    exact packet.symm.trans ((congrArg List.ofFn (fields f hf)).trans honest.symm)

/-- Specialize each member's terminal to its own honest values before moving it
through the equality of the listed and scheduled shapes. -/
private theorem packed {ss : List MemberShape} (cs : List (HostedClaim O))
    (same : claimShapes cs = ss) (d : O.Data) (point : Fin (hostRounds shape ss) → F128)
    (values : Fin shape.valueCount → F128)
    (outputs : (j : Fin ss.length) → Fin (ss.get j).outputCount → F128)
    (correct : ∀ c ∈ cs, let x := tailPoint c.shape.windowLength point
      c.member.expectedFinalClaim ⟨x, c.member.outputs d x, List.ofFn point,
        List.ofFn values, List.ofFn fun j => List.ofFn (outputs j)⟩ =
        MvPolynomial.eval x (c.member.summand d)) :
    let members : HostedMembers O ss := same ▸ claimMembers cs
    outputs = honestMemberOutputs shape members d point →
    ∀ j, (members j).expectedFinalClaim (hostView shape ss point values outputs j) =
      MvPolynomial.eval (tailPoint (ss.get j).windowLength point) ((members j).summand d) := by
  subst ss
  intro members eq j
  have hj : j.val < cs.length := by simpa [claimShapes] using j.isLt
  have h := correct _ (List.getElem_mem hj)
  rw [← Reduce.Ports.HostPorts.pack cs j] at h
  subst outputs
  exact h

/-- In the joint batch the record uses only its own outputs. A port member uses
the single field block of its family, at the offset following the record. -/
private theorem terms (native : NativePart O shape)
    (unused : ∀ d family, PastCapacityUnused g family (view d family))
    (terminal : ∀ d (h : HostView r.shape.windowLength r.shape.outputCount),
      h.ownOutputs = r.member.outputs d h.windowPoint →
      r.member.expectedFinalClaim h = MvPolynomial.eval h.windowPoint (r.member.summand d)) :
    MemberTermsAgree native (hostMembers g view input z [r]) := by
  intro j _ d point
  let members := hostMembers g view input z [r]
  let values := native.values d (tailPoint shape.rounds point)
  let outputs := honestMemberOutputs shape members d point
  let u : HostOutput shape (claimShapes [r] ++ crossingShapes g) := (point, 0, values, outputs, none)
  let packet := portOutput (shape := shape) g z [r] u
  have fields (f : StraddleFamily) (hf : g.ports.occupied f = true) :
      packet.fields f = fieldOutputs input.shared (parameters g z f) (view d f)
        (tailPoint (g.recordBits f + 1) u.1) := by
    apply List.ofFn_injective
    unfold packet
    rw [portOutput_fields (shape := shape) g z [r] u f hf]
    exact honest_block (shape := shape) g view input z r d point f hf
  refine packed (shape := shape) (hostClaims g view input z [r])
    (hostClaims_shapes g view input z [r]) d point values outputs ?_ rfl j
  intro c hc
  simp only [hostClaims, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨⟨e, he⟩, _, rfl⟩
  · exact terminal d _ rfl
  have listed := he
  simp only [crossingMembers, List.mem_flatMap, List.mem_map] at listed
  obtain ⟨family, hf, kind, hk, rfl⟩ := listed
  have occupied : g.ports.occupied family = true := (List.mem_filter.mp hf).2
  have block : blockField (firstMember g [r].length family)
      (List.ofFn fun i => List.ofFn (outputs i)) =
      fieldValues input.shared (parameters g z family) (view d family) (packet.point family) := by
    have eq := portOutput_fields (shape := shape) g z [r] u family occupied
    rw [fields family occupied] at eq
    funext i
    unfold blockField
    rw [← eq]
    unfold packet
    rw [portOutput_point]
    by_cases hi : i < (fieldPlan g family).length <;> simp [fieldValues, List.getD, hi]
  have valid := terminal_honest g family input (parameters g z family) (view d)
    (packet.point family) kind hk (unused d family)
  unfold packet at valid
  rw [portOutput_window (shape := shape) g z [r] u family occupied kind] at valid
  dsimp only [crossingClaim, familyClaim, MemberKind.shape]
  erw [portOutput_lane (shape := shape) g z [r] u family occupied, block]
  exact valid

/-- The native, record and crossing targets occupy disjoint positions. -/
private theorem targets (native : NativePart O shape)
    (ts : Fin shape.claimCount → F128) (d : O.Data)
    (h : (hostTargets (shape := shape) g view input z [r] ts, d) ∈
      hostInputLanguage native (hostMembers g view input z [r])) :
    (∀ j, ts j = cubeSum (native.summand j d)) ∧
      r.target = cubeSum (r.member.summand d) ∧ EqAt input (view d) z := by
  obtain ⟨base, rest⟩ := (SharedHost.cast_input (hostClaims g view input z [r])
    (hostClaims_shapes g view input z [r]) native ts d).mp h
  refine ⟨base, rest r List.mem_cons_self, ?_⟩
  intro f hf k hk
  let e : CrossingMember g := ⟨f, k, k.member g f input (parameters g z f),
    k.target g f input (parameters g z f)⟩
  have he : e ∈ crossingMembers g input z :=
    List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
  exact (rest (crossingClaim g view input z 1 ⟨e, he⟩)
    (List.mem_append_right [r] (List.mem_map.mpr ⟨⟨e, he⟩, by simp, rfl⟩))).symm

end Blocks

section Address

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}
    (s : CycleSource host p) (y : CycleResult host s.links p)
    (claims : MemoryClaims (geometry := portGeometry p.frame) s.native v
      ((Crossings.fromRouter y.after).sources s.records))
    (r : HostedClaim o.bundle)
    (immediate : r.shape.defers = false)
    (terminal : ∀ d (h : HostView r.shape.windowLength r.shape.outputCount),
      h.ownOutputs = r.member.outputs d h.windowPoint →
      r.member.expectedFinalClaim h = MvPolynomial.eval h.windowPoint (r.member.summand d))

/-- Every receiver of the host and the optional port vector is priced in order. -/
private theorem port_price (g : Geometry) (a : Admitted) (m : MemberShape) :
    let ss := m :: crossingShapes g
    let rows := BytecodeRows.lateRows g ++ BytecodeRows.hostRows (addressShape a) ss
    BinaryDraws (portProtocolSpec g (addressShape a) [m]) rows ∧
      BinaryDraws.price (s := portProtocolSpec g (addressShape a) [m]) rows =
        errors (parameterErrors g) (errors (q := OracleProtocolSpec.done)
          (hostRbrError (addressShape a) ss) (fun _ => 0)) := by
  intro ss rows
  have draws := BytecodeRows.host_draws (addressShape a) ss Nat.one_pos
  have host := draws.append BinaryDraws.done
  rw [List.append_nil] at host
  refine ⟨(BytecodeRows.late_draws g).append host, ?_⟩
  have paid := draws.price_done
  rw [BytecodeRows.host_price] at paid
  have combined := (BytecodeRows.late_draws g).price_append
    (FreeM.append (hostProtocolSpec (addressShape a) ss) fun _ => OracleProtocolSpec.done)
    (BytecodeRows.hostRows (addressShape a) ss)
  rw [BytecodeRows.late_price, paid] at combined
  exact combined

include immediate terminal in
/-- The late draw checks the port relations with the native and M targets held fixed.
The returned host point authenticates all three parts of the joint output. -/
private theorem checked_ports (coeff : s.AddressCoefficients) (d : o.bundle.Data) :
    let g := Geometry.ofPlaced p.frame
    let view := fun x : o.bundle.Data => placedRows p.frame (p.bit x)
    let input := y.ports s.records claims
    let native := s.addressPart y claims coeff
    let ts := fun _ : Fin (addressShape a).claimCount =>
      configuredInputClaim a s.native (bytecodeOccupancy p.frame) (s.bytecode y claims) coeff
    let ss := r.shape :: crossingShapes g
    let rows := BytecodeRows.lateRows g ++ BytecodeRows.hostRows (addressShape a) ss
    Checked (portProtocol (O := o.bundle) g view native [r] ts input) d
      (CheckedPorts.AtCoefficients s y claims coeff d ∧ r.target = cubeSum (r.member.summand d))
      (fun pair e =>
        let out := s.bytecodeResult y claims [r] coeff pair
        (out.address, s.trace e) ∈ configuredOutputLanguage a s.native (bytecodeOccupancy p.frame) ∧
        out.hosted.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
          r.member.outputs e (tailPoint r.shape.windowLength out.hosted.1) ∧
        ∀ f, g.ports.occupied f = true →
          out.ports.fields f = fieldOutputs input.shared (parameters g out.ports.draws f)
            (view e f) (out.ports.point f))
      (BinaryDraws.price rows) := by
  intro g view input native ts ss rows
  let record := s.bytecode y claims
  let occ := bytecodeOccupancy p.frame
  let keep := (configuredInputClaim a s.native occ record coeff =
      configuredRowSum s.native occ record (s.trace d) coeff ∧
    BytecodeMirrorsVanish a (s.trace d) record.base.points.r₃) ∧
    r.target = cubeSum (r.member.summand d)
  let members := fun z : Draws g => hostMembers g view input z [r]
  let targetsAt := fun z : Draws g => hostTargets (shape := addressShape a) g view input z [r] ts
  let mid := fun (z : Draws g) (e : o.bundle.Data) =>
    (targetsAt z, e) ∈ hostInputLanguage native (members z) ∧
    BytecodeMirrorsVanish a (s.trace e) record.base.points.r₃
  have draw := LateParameters.checked_with (O := o.bundle) (d := d) input (view d) keep mid
    (by
      intro z h
      obtain ⟨base, sum, eqs⟩ := targets g view input z r native ts d h.1
      refine ⟨⟨⟨?_, h.2⟩, sum⟩, eqs⟩
      rw [Memory.Bytecode.row_sum_eq_cube (bundle := o.bundle) s.trace s.native occ record d coeff]
      exact base (0 : Fin 1))
  erw [(port_price g a r.shape).2]
  refine Checked.weaken (state := keep ∧ ∀ z, EqAt input (view d) z) ?_
    (fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun _ _ h => h)
  unfold portProtocol
  refine Checked.bind (p := portDrawSpec g)
    (q := FreeM.append (hostProtocolSpec (addressShape a) ss) fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done)
      (hostRbrError (addressShape a) ss) (fun _ => 0)) draw ?_
  intro z e
  have sound := host_round_by_round_sound native (members z)
    ⟨bytecode_native_terms_agree a o.bundle s.trace s.native occ record.base.points coeff,
      terms g view input z r native (fun data => placedRows_unused p.frame (p.bit data)) terminal⟩
  have joint := CheckedPorts.checked_host (a := a) native (members z) (targetsAt z) s.trace
    record.base.points.r₃ e sound
  refine Checked.bind (p := hostProtocolSpec (addressShape a) ss)
    (q := OracleProtocolSpec.done) (cost := fun _ => 0) joint ?_
  intro u data
  refine ⟨.done fun bad accepted => bad ?_⟩
  have passed : decide (u.2.2.2.2.isNone = true) = true :=
    accepted.1 ⟨"port terminal has no deferred claim", decide (u.2.2.2.2.isNone = true)⟩
      List.mem_cons_self
  let packet := portOutput (shape := addressShape a) g z [r] u
  let out := s.bytecodeResult y claims [r] coeff (packet, u)
  have facts : (out.address, s.trace data) ∈ configuredOutputLanguage a s.native occ ∧
      u.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
        r.member.outputs data (tailPoint r.shape.windowLength u.1) ∧
      ∀ f, g.ports.occupied f = true →
        packet.fields f = fieldOutputs input.shared (parameters g z f) (view data f)
          (packet.point f) := accepted.2
  refine ⟨⟨?_, honest_reports (shape := addressShape a) g view input z r data u facts.2.1 ?_,
    ?_⟩, facts.1.2⟩
  · funext i
    rw [Fin.eq_zero i]
    exact facts.1.1
  · intro f hf
    have fields := facts.2.2 f hf
    unfold packet at fields
    erw [portOutput_point] at fields
    exact fields
  · have none : deferredMember ss = none := by
      apply List.find?_eq_none.mpr
      intro j _
      have impossible (t : MemberShape) (ht : t ∈ ss) : t.defers ≠ true := by
        rcases List.mem_cons.mp ht with h | h
        · rw [h, immediate]
          exact Bool.false_ne_true
        simp only [crossingShapes, List.mem_flatMap, List.mem_map] at h
        obtain ⟨_, _, _, _, rfl⟩ := h
        exact Bool.false_ne_true
      exact impossible _ (List.get_mem ss j)
    erw [none, Option.map_none]
    exact Option.isNone_iff_eq_none.mp (of_decide_eq_true passed)

include immediate terminal in
/-- The record target is fixed at the address coefficient draw. A false target
remains false for every coefficient and the host then checks it at its own degree. -/
theorem record_bytecode_checked (d : o.bundle.Data) :
    let g := Geometry.ofPlaced p.frame
    let width := 17 + Memory.Bytecode.addedDraws s.native (bytecodeOccupancy p.frame)
    let rows := BytecodeRows.front width :: (BytecodeRows.lateRows g ++
      BytecodeRows.hostRows (addressShape a) (r.shape :: crossingShapes g))
    let q := OracleProtocolSpec.challenge s.AddressCoefficients
      (FreeM.append (portProtocolSpec g (addressShape a) [r.shape]) fun _ => OracleProtocolSpec.done)
    BinaryDraws q rows ∧
      Checked (s.bytecodeProtocol y claims [r] ()) d
        (CheckedPorts.BeforeCoefficients s y claims d ∧ r.target = cubeSum (r.member.summand d))
        (fun out e =>
          (out.address, s.trace e) ∈ configuredOutputLanguage a s.native (bytecodeOccupancy p.frame) ∧
          out.hosted.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
            r.member.outputs e (tailPoint r.shape.windowLength out.hosted.1) ∧
          ∀ f, g.ports.occupied f = true →
            out.ports.fields f = fieldOutputs (y.ports s.records claims).shared
              (parameters g out.ports.draws f) (placedRows p.frame (p.bit e) f) (out.ports.point f))
        (BinaryDraws.price rows) := by
  intro g width rows q
  let first := OracleProtocolSpec.challenge s.AddressCoefficients OracleProtocolSpec.done
  have one : BinaryDraws first [BytecodeRows.front width] :=
    .vector (Nat.add_pos_left (by decide : 0 < 17) _) .done
  have start : BinaryDraws.price (s := first) [BytecodeRows.front width] =
      fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
    one.price_singleton.trans (funext fun _ => Ledger.nodeError_one)
  have ports := (port_price g a r.shape).1
  have full := ports.append BinaryDraws.done
  rw [List.append_nil] at full
  refine ⟨one.append full, ?_⟩
  have tail := ports.price_done
  have joined := one.price_append
    (FreeM.append (portProtocolSpec g (addressShape a) [r.shape]) fun _ => OracleProtocolSpec.done)
    (BytecodeRows.lateRows g ++ BytecodeRows.hostRows (addressShape a) (r.shape :: crossingShapes g))
  rw [start, tail] at joined
  erw [joined]
  unfold CycleSource.bytecodeProtocol
  refine CheckedPorts.checked_guard ?_
  intro passed
  refine Checked.draw (fun c => CheckedPorts.AtCoefficients s y claims c d ∧
    r.target = cubeSum (r.member.summand d)) ?_ ?_
  · intro bad
    by_cases valid : r.target = cubeSum (r.member.summand d)
    · exact le_trans (prEvent_mono _ _ _ (fun _ h => h.1))
        (CheckedPorts.coefficient_bound s y claims d (of_decide_eq_true passed)
          (fun h => bad ⟨h, valid⟩))
    · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ (fun _ h => valid h.2)) zero_le
  · intro coeff
    refine Checked.bind (p := portProtocolSpec g (addressShape a) [r.shape])
      (q := OracleProtocolSpec.done) (cost := fun _ => 0)
      (checked_ports s y claims r immediate terminal coeff d) ?_
    exact fun _ _ => ⟨.done fun bad accepted => bad accepted.2⟩

end Address

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.RecordHost
