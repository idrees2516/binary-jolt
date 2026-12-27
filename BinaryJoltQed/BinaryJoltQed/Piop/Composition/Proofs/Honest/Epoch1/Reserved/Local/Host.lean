import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Hosted
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements

/-!
# Honest execution of the bytecode host with a prepared record

The native draw and the crossing parameters share a single host with the
record. The continuation receives the address, the packet blocks and the
pointer outputs on the original oracle data.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalHost

open Interactive Interaction OracleComp PFunctor Hosted
open Verifier (Admitted)
open Verifier.Transcript (F128)
open Router.Cycles (ConfiguredOracles)
open Integer.Bridge (JoinHost)
open Reduce.Ports (HostedClaim occupiedFamilies)
open Reduce.Ports.Epoch1
open Memory.Bytecode (configuredInputClaim configuredRowSum configuredHaltCheck
  BytecodeMirrorsVanish bytecode_native_terms_agree)
open Memory.Bytecode.HostComposition (HonestAt honest_bind perfect_of_complete)

open private LocalHosted.terms LocalHosted.targets LocalHosted.first LocalHosted.blocks from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Hosted
open private Memory.Bytecode.row_sum_eq_cube from BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Hosted
open private JointHostSupport.deferrals from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.JointHostSupport

/-- The record and every crossing are immediate. -/
private theorem immediate (g : Geometry) (r : MemberShape) (off : r.defers = false) :
    deferredMember (r :: crossingShapes g) = none := by
  have clear (s : MemberShape) (hs : s ∈ r :: crossingShapes g) : s.defers ≠ true := by
    rcases List.mem_cons.mp hs with rfl | h
    · simp [off]
    simp only [crossingShapes, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact Bool.false_ne_true
  exact List.find?_eq_none.mpr fun j _ => clear _ (List.get_mem _ j)

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}
    (s : CycleSource host p) (y : CycleResult host s.links p)
    (claims : MemoryClaims (geometry := portGeometry p.frame) s.native v
      ((Crossings.fromRouter y.after).sources s.records))
    (d : o.bundle.Data)
    (recClaim : HostedClaim o.bundle) (off : recClaim.shape.defers = false)
    (prepared : recClaim.target = cubeSum (recClaim.member.summand d))
    (own : ∀ e (h : HostView recClaim.shape.windowLength recClaim.shape.outputCount),
      h.ownOutputs = recClaim.member.outputs e h.windowPoint →
      recClaim.member.expectedFinalClaim h =
        MvPolynomial.eval h.windowPoint (recClaim.member.summand e))

variable (c : s.AddressCoefficients) (z : Draws (.ofPlaced p.frame))

include off prepared own in
/-- The three kinds of target hold at every draw. -/
private theorem host_honest
    (address : configuredInputClaim a s.native (bytecodeOccupancy p.frame)
      (s.bytecode y claims) c = configuredRowSum s.native (bytecodeOccupancy p.frame)
        (s.bytecode y claims) (s.trace d) c)
    (members : EqAt (y.ports s.records claims) (placedRows p.frame (p.bit d)) z) :
    let g := Geometry.ofPlaced p.frame
    let view := fun x : o.bundle.Data => placedRows p.frame (p.bit x)
    let input := y.ports s.records claims
    let native := s.addressPart y claims c
    let parts := hostMembers (O := o.bundle) g view input z [recClaim]
    let targets := hostTargets (O := o.bundle) (shape := addressShape a) g view input z [recClaim]
      (fun _ => configuredInputClaim a s.native (bytecodeOccupancy p.frame) (s.bytecode y claims) c)
    HonestAt (hostProtocol native parts targets) d fun u e =>
      e = d ∧ (u, d) ∈ hostOutputLanguage native parts := by
  intro g view input native parts targets
  have valid : (targets, d) ∈ hostInputLanguage native parts := by
    refine LocalHosted.targets g view input z recClaim native _ d ?_ prepared members
    intro j
    rw [Memory.Bytecode.row_sum_eq_cube (bundle := o.bundle) s.trace s.native
      (bytecodeOccupancy p.frame) (s.bytecode y claims) d c] at address
    exact address
  have bound : deferralCount (recClaim.shape :: crossingShapes g) ≤ 1 := by
    simpa only [deferralCount, List.filter_cons, off, Bool.false_eq_true, ↓reduceIte] using
      JointHostSupport.deferrals g
  have perfect := perfect_of_complete (host_complete native parts
    ⟨bytecode_native_terms_agree a o.bundle s.trace s.native (bytecodeOccupancy p.frame)
      (s.bytecode y claims).base.points c,
     LocalHosted.terms p.frame p.bit native input z recClaim own⟩
    bound)
  intro obs hobs
  obtain ⟨accepted, output⟩ := perfect (targets, d) () valid obs hobs
  have kept : obs.2.1.1.2 = d := by
    rw [Choreo.jointRunAux_claim_eq_evalClaim (hostProtocol native parts targets) () d true obs hobs]
    exact Memory.Bytecode.host_data native parts targets d obs.1
  change (obs.2.1.1.1, obs.2.1.1.2) ∈ hostOutputLanguage native parts at output
  rw [kept] at output
  exact ⟨accepted, kept, output⟩

variable (rest : s.BytecodeResult [recClaim] → Batches o.bundle)
    (next : ∀ out : s.BytecodeResult [recClaim],
      out.address.points = (s.bytecode y claims).base.points →
      (out.address, s.trace d) ∈ Memory.Bytecode.configuredOutputLanguage a s.native
        (bytecodeOccupancy p.frame) →
      PacketClaims.Blocks (s.packet y claims out.ports.draws out.ports.point out.ports.fields)
        (placedRows p.frame (p.bit d)) →
      out.hosted.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
        recClaim.member.outputs d (tailPoint recClaim.shape.windowLength out.hosted.1) →
      (rest out).CompleteAt d)

include off prepared own next in
/-- Every supported host output passes the immediate check and reaches the continuation. -/
private theorem ports_honest (valid : CheckedPorts.AtCoefficients s y claims c d) :
    let g := Geometry.ofPlaced p.frame
    let view := fun x : o.bundle.Data => placedRows p.frame (p.bit x)
    let input := y.ports s.records claims
    let native := s.addressPart y claims c
    let targets := fun _ : Fin (addressShape a).claimCount =>
      configuredInputClaim a s.native (bytecodeOccupancy p.frame) (s.bytecode y claims) c
    HonestAt (portProtocol (O := o.bundle) g view native [recClaim] targets input) d
      (fun r e => e = d ∧ (rest (s.bytecodeResult y claims [recClaim] c r)).CompleteAt d) := by
  intro g view input native targets
  unfold portProtocol
  refine honest_bind (p := portDrawSpec g)
    (q := FreeM.append (hostProtocolSpec (addressShape a) (recClaim.shape :: crossingShapes g))
      fun _ => OracleProtocolSpec.done) (JointHostSupport.draw_honest (O := o.bundle) g d) ?_
  rintro draws e ⟨sameDraw, undrawn⟩
  subst e
  refine honest_bind (p := hostProtocolSpec (addressShape a) (recClaim.shape :: crossingShapes g))
    (q := OracleProtocolSpec.done)
    (host_honest s y claims d recClaim off prepared own c draws valid.1.1 (valid.2 draws)) ?_
  rintro u data ⟨same, truth⟩
  subst data
  have closed : u.2.2.2.2.isNone = true := by
    rw [truth.2.2]
    change ((deferredMember (recClaim.shape :: crossingShapes g)).map _).isNone = true
    rw [immediate g recClaim.shape off]
    rfl
  intro obs hobs
  simp only [closed, decide_true, Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst obs
  have mirrors : Memory.Bytecode.BytecodeMirrorsVanishAt a (s.trace d)
      (s.bytecode y claims).base.points.r₃ (tailPoint a.logKBytecode u.1) := by
    intro k covered
    rw [← Memory.Bytecode.eval_mirror, valid.1.2 k covered, _root_.map_zero]
  refine ⟨rfl, rfl, next (s.bytecodeResult y claims [recClaim] c
    (portOutput (shape := addressShape a) g draws [recClaim] u, u))
    rfl ⟨congrFun truth.1 (0 : Fin 1), mirrors⟩ ?_ ?_⟩
  · intro f active
    have block := LocalHosted.blocks (shape := addressShape a) g view input draws recClaim d u
      truth.2.1 f active
    exact block.trans (congrArg (fieldOutputs input.shared (parameters g draws f) (view d f))
      (portOutput_point (shape := addressShape a) g draws [recClaim] u f).symm)
  · exact (truth.2.1 ⟨0, Nat.zero_lt_succ _⟩).trans
      (LocalHosted.first (shape := addressShape a) g view input draws recClaim d u.1)

include off prepared own next in
/-- The halt guard and native draw retain the prepared member. -/
private theorem bytecode_honest (valid : CheckedPorts.BeforeCoefficients s y claims d) :
    ∀ obs ∈ support ((s.bytecodeProtocol y claims [recClaim] ()).jointRunAux () d true),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1.1.2 = d ∧
      obs.2.1.1.1.address.coefficients = obs.1.1 ∧ (rest obs.2.1.1.1).CompleteAt d := by
  intro obs hobs
  have halt : configuredHaltCheck a s.native = true := valid.1.1
  simp only [CycleSource.bytecodeProtocol, Choreo.jointRunAux_check, halt, decide_true,
    Bool.and_true, Choreo.jointRunAux_challenge, mem_support_bind_iff,
    Choreo.support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
  obtain ⟨coeff, _, tail, ht, rfl⟩ := hobs
  have atDraw : CheckedPorts.AtCoefficients s y claims coeff d :=
    ⟨⟨valid.1.2.1 coeff, valid.1.2.2⟩, valid.2⟩
  have result := ports_honest s y claims d recClaim off prepared own coeff rest next atDraw
  have finished := honest_bind (q := OracleProtocolSpec.done)
    (t := fun pair => Choreo.finish (OracleMap.id o.bundle)
      (pure (s.bytecodeResult y claims [recClaim] coeff pair)))
    (post := fun out e => e = d ∧ out.address.coefficients = coeff ∧ (rest out).CompleteAt d)
    result (by
      rintro pair e ⟨same, reports⟩ last hl
      simp only [Choreo.jointRunAux_finish, mem_support_pure_iff] at hl
      subst last
      exact ⟨rfl, same, rfl, reports⟩)
  exact finished tail ht

include off prepared own next in
/-- Honest execution of the joint batch suffices for any complete suffix. -/
private theorem complete (valid : CheckedPorts.BeforeCoefficients s y claims d) :
    (s.withBytecode y claims [recClaim] rest).CompleteAt d := by
  unfold CycleSource.withBytecode Batches.applyBatch
  refine Batches.complete_step fun obs hobs => ?_
  obtain ⟨accepted, kept, _, reports⟩ := bytecode_honest s y claims d recClaim off prepared own
    rest next valid obs hobs
  refine ⟨accepted, ?_⟩
  rw [kept]
  exact reports

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalHost
