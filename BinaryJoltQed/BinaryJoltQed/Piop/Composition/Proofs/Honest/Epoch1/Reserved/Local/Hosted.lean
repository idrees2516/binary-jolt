import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.JointHostSupport
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Record

/-!
# A record followed by the crossing blocks

The M record reports its own reads at index zero. The first crossing of
each family sends the fields for the entire family, one position later
than in the host without a record.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalHosted

open Interactive Interaction Hosted
open Verifier (Admitted)
open Verifier.Transcript (F128)
open Spec.Epoch1 (PlacedHeader)
open Reduce.Ports (StraddleFamily HostedClaim claimShapes claimMembers batchTargets
  occupiedFamilies)
open Reduce.Ports.Epoch1
open private CrossingRegistration.blockCorrect from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.AddressIdentities
open private SharedHost.attached_at SharedHost.honest_lookup SharedHost.cast_input from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.SharedHost
open private Reduce.Ports.HostPorts.pack from BinaryJoltQed.Piop.Reduce.Ports.Proofs.HostPorts

variable {O : OracleBundle} {shape : NativeShape}
    (g : Geometry) (view : O.Data → Tables g) (input : Reduce.Ports.Epoch1.Input g)
    (z : Draws g) (record : HostedClaim O)

/-- The shifted index selects the family's weight member. -/
private theorem first_claim (f : StraddleFamily) (hf : g.ports.occupied f = true) :
    let e : CrossingMember g := ⟨f, .linkWeights,
      MemberKind.linkWeights.member g f input (parameters g z f),
      MemberKind.linkWeights.target g f input (parameters g z f)⟩
    ∃ he : e ∈ crossingMembers g input z,
      (hostClaims (O := O) g view input z [record])[firstMember g 1 f]? =
        some (crossingClaim (O := O) g view input z 1 ⟨e, he⟩) := by
  intro e
  have offset : firstMember g 1 f = (firstMember g 0 f).succ := by
    simp only [firstMember, Nat.zero_add, Nat.one_add]
  rw [offset]
  simp only [hostClaims, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  refine SharedHost.attached_at (crossingMembers g input z) (crossingClaim (O := O) g view input z 1)
    (i := firstMember g 0 f) (x := e) ?_
  simp only [firstMember, crossingMembers, occupiedFamilies, List.filter_cons, List.filter_nil]
  cases f with
  | load =>
    change g.ports.occupied StraddleFamily.load = true at hf
    cases g.ports.occupied StraddleFamily.store <;> rw [hf] <;> rfl
  | store =>
    change g.ports.occupied StraddleFamily.store = true at hf
    cases g.ports.occupied StraddleFamily.load <;> rw [hf] <;> rfl

/-- Each occupied packet reads a truthful block from the shared host. -/
private theorem blocks (d : O.Data)
    (u : HostOutput shape (record.shape :: crossingShapes g))
    (reports : ∀ j, u.2.2.2.1 j =
      honestMemberOutputs shape (hostMembers (O := O) g view input z [record]) d u.1 j)
    (f : StraddleFamily) (hf : g.ports.occupied f = true) :
    (portOutput (shape := shape) g z [record] u).fields f =
      fieldOutputs input.shared (parameters g z f) (view d f)
        (tailPoint (g.recordBits f + 1) u.1) := by
  apply List.ofFn_injective
  rw [portOutput_fields (shape := shape) g z [record] u f hf, funext reports]
  obtain ⟨_, hit⟩ := first_claim g view input z record f hf
  exact SharedHost.honest_lookup (shape := shape) (hostClaims (O := O) g view input z [record])
    (hostClaims_shapes (O := O) g view input z [record]) d u.1 hit

/-- The first window retains the record's own outputs across the shape cast. -/
private theorem first (d : O.Data) (point : Fin (hostRounds shape
    (record.shape :: crossingShapes g)) → F128) :
    honestMemberOutputs shape (hostMembers (O := O) g view input z [record]) d point
      ⟨0, Nat.zero_lt_succ _⟩ =
      record.member.outputs d (tailPoint record.shape.windowLength point) := by
  have hit : (hostClaims (O := O) g view input z [record])[0]? = some record := rfl
  have lookup := SharedHost.honest_lookup (shape := shape) (hostClaims (O := O) g view input z [record])
    (hostClaims_shapes (O := O) g view input z [record]) d point hit
  apply List.ofFn_injective
  let ss := record.shape :: crossingShapes g
  have zero (xs : Fin ss.length → List F128) :
      (List.ofFn xs).getD 0 [] = xs ⟨0, Nat.zero_lt_succ _⟩ := by
    simp [List.getD_eq_getElem?_getD, ss]
  exact (zero (fun j => List.ofFn (honestMemberOutputs shape
    (hostMembers (O := O) g view input z [record]) d point j))).symm.trans lookup

/-- Transport a terminal equality from a list entry to its hosted index. -/
private theorem packed (claims : List (HostedClaim O)) {ss : List MemberShape}
    (same : claimShapes claims = ss) (native : NativePart O shape) (d : O.Data)
    (point : Fin (hostRounds shape ss) → F128) :
    let members : HostedMembers O ss := same ▸ claimMembers claims
    let values := native.values d (tailPoint shape.rounds point)
    let outputs := honestMemberOutputs shape members d point
    (∀ c ∈ claims,
      let w := tailPoint c.shape.windowLength point
      c.member.expectedFinalClaim ⟨w, c.member.outputs d w, List.ofFn point, List.ofFn values,
        List.ofFn fun j => List.ofFn (outputs j)⟩ = MvPolynomial.eval w (c.member.summand d)) →
    ∀ j, (members j).expectedFinalClaim (hostView shape ss point values outputs j) =
      MvPolynomial.eval (tailPoint (ss.get j).windowLength point) ((members j).summand d) := by
  subst ss
  intro members values outputs correct j
  have hj : j.val < claims.length := by simpa [claimShapes] using j.isLt
  have h := correct _ (List.getElem_mem hj)
  rw [← Reduce.Ports.HostPorts.pack claims j] at h
  exact h

/-- A crossing terminal uses the shared family fields after any preceding members. -/
private theorem crossing_terms (g : Geometry) (view : O.Data → Tables g)
    (input : Reduce.Ports.Epoch1.Input g) (draws : Draws g) (data : O.Data)
    (unused : ∀ family, PastCapacityUnused g family (view data family))
    (pre : List (HostedClaim O)) (out : HostOutput shape (claimShapes pre ++ crossingShapes g))
    (fields : ∀ family, g.ports.occupied family = true →
      (portOutput (shape := shape) g draws pre out).fields family =
        fieldOutputs input.shared (parameters g draws family) (view data family)
          (tailPoint (g.recordBits family + 1) out.1)) :
    ∀ c ∈ (crossingMembers g input draws).attach.map
        (crossingClaim (O := O) g view input draws pre.length),
      CrossingRegistration.blockCorrect data out.1 (List.ofFn out.2.2.1)
        (List.ofFn fun j => List.ofFn (out.2.2.2.1 j)) c := by
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨⟨e, he⟩, _, rfl⟩ := hc
  have listed := he
  simp only [crossingMembers, List.mem_flatMap, List.mem_map] at listed
  obtain ⟨family, hf, kind, hk, rfl⟩ := listed
  have occupied : g.ports.occupied family = true := (List.mem_filter.mp hf).2
  let packet := portOutput (shape := shape) g draws pre out
  have block : blockField (firstMember g pre.length family)
      (List.ofFn fun j => List.ofFn (out.2.2.2.1 j)) =
      fieldValues input.shared (parameters g draws family) (view data family)
        (packet.point family) := by
    have eq := portOutput_fields (shape := shape) g draws pre out family occupied
    rw [fields family occupied] at eq
    funext j
    unfold blockField
    rw [← eq]
    unfold packet
    rw [portOutput_point]
    by_cases hj : j < (fieldPlan g family).length <;>
      simp [fieldValues, List.getD, hj]
  refine ⟨rfl, ?_⟩
  intro own
  have terminal := terminal_honest g family input (parameters g draws family) (view data)
    (packet.point family) kind hk (unused family)
  unfold packet at terminal
  rw [portOutput_window (shape := shape) g draws pre out family occupied kind] at terminal
  dsimp only [crossingClaim, familyClaim, MemberKind.shape]
  rw [portOutput_lane (shape := shape) g draws pre out family occupied, block]
  exact terminal

/-- The record reads its own block and every other terminal reads the shifted
family block. This also covers families with zero live ranks. -/
private theorem terms (frame : PlacedHeader) (bits : O.Data → PlacedBits frame)
    (native : NativePart O shape) (I : Reduce.Ports.Epoch1.Input (.ofPlaced frame))
    (draws : Draws (.ofPlaced frame)) (recClaim : HostedClaim O)
    (own : ∀ d (h : HostView recClaim.shape.windowLength recClaim.shape.outputCount),
      h.ownOutputs = recClaim.member.outputs d h.windowPoint →
      recClaim.member.expectedFinalClaim h =
        MvPolynomial.eval h.windowPoint (recClaim.member.summand d)) :
    MemberTermsAgree native (hostMembers (O := O) (.ofPlaced frame)
      (fun d => placedRows frame (bits d)) I draws [recClaim]) := by
  intro j _ data point
  let G := Geometry.ofPlaced frame
  let rows := fun d : O.Data => placedRows frame (bits d)
  let pre := [recClaim]
  let members := hostMembers (O := O) G rows I draws pre
  let values := native.values data (tailPoint shape.rounds point)
  let outputs := honestMemberOutputs shape members data point
  let out : HostOutput shape (recClaim.shape :: crossingShapes G) := (point, 0, values, outputs, none)
  have fields := blocks G rows I draws recClaim data out (fun _ => rfl)
  refine packed (hostClaims (O := O) G rows I draws pre)
    (hostClaims_shapes (O := O) G rows I draws pre) native data point ?_ j
  intro c hc
  simp only [hostClaims, pre, List.cons_append, List.nil_append] at hc
  rcases List.mem_cons.mp hc with rfl | tail
  · exact own data _ rfl
  exact (crossing_terms (O := O) (shape := shape) G rows I draws data
    (placedRows_unused frame (bits data)) pre out fields c tail).2 _

/-- The initial record contributes its own target before the crossing equations. -/
private theorem targets (native : NativePart O shape) (ts : Fin shape.claimCount → F128)
    (d : O.Data) (address : ∀ j, ts j = cubeSum (native.summand j d))
    (prepared : record.target = cubeSum (record.member.summand d))
    (members : EqAt input (view d) z) :
    (hostTargets (O := O) (shape := shape) g view input z [record] ts, d) ∈
      hostInputLanguage native (hostMembers (O := O) g view input z [record]) := by
  refine (SharedHost.cast_input (hostClaims (O := O) g view input z [record])
    (hostClaims_shapes (O := O) g view input z [record]) native ts d).mpr ⟨address, ?_⟩
  simp only [hostClaims, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.forall_mem_map]
  refine ⟨prepared, ?_⟩
  rintro ⟨e, he⟩ _
  simp only [crossingMembers, List.mem_flatMap, List.mem_map] at he
  obtain ⟨f, hf, k, hk, rfl⟩ := he
  exact (members f hf k hk).symm

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalHosted
