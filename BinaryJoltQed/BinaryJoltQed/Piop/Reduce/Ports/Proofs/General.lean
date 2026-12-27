import BinaryJoltQed.Piop.Reduce.Ports.Defs.General
import BinaryJoltQed.Piop.Hosted.Proofs.Host
import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Host.Composition
import BinaryJoltQed.Piop.Reduce.Cycles.Proofs.HostOutput
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Security of the port reduction over named port families

The port reduction runs a parameter draw, one host and a final check. The host is complete and
round-by-round sound for any members whose terms agree (`Hosted.hostSecure`). So the batch over
any list of port families inherits both properties. Soundness takes a certificate for the
parameter draw as a premise. `LawfulDraws` derives that certificate from the families' degrees.

## Main statements

* `portProtocol_checked`: soundness, from a certificate for the parameter draw.
* `portProtocol_honest`, `portProtocol_complete`: completeness when no port member defers.
* `firstMember_shape`, `portOutput_fields`, `portOutput_point`: the packet reads the first
  member's block at the family's point.
* `drawOffset_of_split`, `firstMember_of_split`: distinct families take consecutive slices and
  blocks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open Interactive Interaction OracleComp PFunctor FreeM Verifier.Transcript
open scoped ENNReal
open BinaryJoltQed.Piop.Ports (PortId)
open Router.Slots (Checked Errors)
open Memory.Bytecode.HostComposition (errors HonestAt honest_bind)

variable {O : OracleBundle} {S : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId)

/-- **The error of the parameter draw**: the ledger loss of the listed families over the field
size, at its single challenge.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::parameter_groups` -/
def drawErrors : Errors (drawSpec contracts ids) :=
  fun _ => Ledger.nodeError (drawLoss contracts ids)

/-- Without a deferring shape the host counts no deferral. -/
private theorem no_deferrals (shapes : List Hosted.MemberShape)
    (undeferred : ∀ s ∈ shapes, s.defers = false) : Hosted.deferralCount shapes = 0 := by
  unfold Hosted.deferralCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s hs
  simp [undeferred s hs]

/-- Without a deferring shape the host has no deferred member. -/
private theorem no_deferred_member (shapes : List Hosted.MemberShape)
    (undeferred : ∀ s ∈ shapes, s.defers = false) : Hosted.deferredMember shapes = none := by
  unfold Hosted.deferredMember
  rw [List.find?_eq_none]
  intro member _
  simpa using undeferred _ (List.getElem_mem member.isLt)

/-- Honest acceptance is unchanged by the equality that selects the draw specification. -/
private theorem honest_cast {X : Type} {p q : OracleProtocolSpec} (same : p = q)
    {s : Choreo.OracleScript Unit O X O q Unit Unit} {d : O.Data} {post : X → O.Data → Prop}
    (honest : HonestAt (s ()) d post) :
    HonestAt ((Eq.mpr (congrArg (fun r => Choreo.OracleScript Unit O X O r Unit Unit) same) s) ())
      d post := by
  subst q
  exact honest

/-- The honest parameter draw accepts and keeps the oracle data. -/
private theorem draw_honest (data : O.Data) :
    HonestAt (drawProtocol contracts ids ()) data fun _ e => e = data := by
  unfold drawProtocol
  split
  · rename_i empty
    apply honest_cast (p := drawSpec contracts ids) (q := OracleProtocolSpec.done)
      (by simp [drawSpec, empty])
    intro obs hobs
    exact (mem_support_pure_iff _ _).mp hobs ▸ ⟨rfl, rfl⟩
  · rename_i occupied
    apply honest_cast (p := drawSpec contracts ids)
      (q := OracleProtocolSpec.challenge (Draws contracts ids) OracleProtocolSpec.done)
      (by simp [drawSpec, occupied])
    intro obs hobs
    simp only [Choreo.jointRunAux, mem_support_bind_iff,
      Choreo.support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
    obtain ⟨_, _, _, rfl, rfl⟩ := hobs
    exact ⟨rfl, rfl⟩

/-- The first member of a listed family sits after the shapes of the families before it. -/
private theorem shapes_at (id : PortId) {first : Hosted.MemberShape}
    {rest : List Hosted.MemberShape} (first_eq : (contracts id).shapes = first :: rest) :
    ∀ ids : List PortId, id ∈ ids →
      (portShapes contracts ids)[((ids.takeWhile (· != id)).map fun earlier =>
        (contracts earlier).shapes.length).sum]? = some first
  | [], listed => absurd listed List.not_mem_nil
  | a :: ids, listed => by
    by_cases same : a = id
    · subst same
      simp [portShapes, first_eq]
    · have ne : (a != id) = true := bne_iff_ne.mpr same
      have ih := shapes_at id first_eq ids ((List.mem_cons.mp listed).resolve_left (Ne.symm same))
      simp only [portShapes, List.takeWhile_cons, ne, ↓reduceIte, List.map_cons, List.sum_cons,
        List.flatMap_cons] at ih ⊢
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih

/-- A block of the host output has the output count of its shape. -/
private theorem block_size {shapes : List Hosted.MemberShape}
    (values : (i : Fin shapes.length) → Fin (shapes.get i).outputCount → F128)
    {j : ℕ} {s : Hosted.MemberShape} (h : shapes[j]? = some s) :
    ((List.ofFn fun i => List.ofFn (values i)).getD j []).length = s.outputCount := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp [List.getD_eq_getElem?_getD, hj]

/-- Reading a list at every index of its length gives the list back. -/
private theorem ofFn_getD (xs : List F128) (n : ℕ) (h : xs.length = n) :
    (List.ofFn fun i : Fin n => xs.getD i 0) = xs := by
  subst n
  simp only [List.getD_eq_get, List.ofFn_get]

/-- The host point survives the round trip through a list. -/
private theorem point_roundtrip {n m : ℕ} (p : Fin n → F128) :
    Hosted.tailPoint m (Hosted.pointOfChallenges (List.ofFn p).length (List.ofFn p)) =
      Hosted.tailPoint m p := by
  rw [List.length_ofFn]
  suffices Hosted.pointOfChallenges n (List.ofFn p) = p by rw [this]
  funext i
  unfold Hosted.pointOfChallenges
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

section Security

variable {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- The members of the host at the draws `draws`. -/
abbrev membersAt (statement : S) (draws : Draws contracts ids) :
    Hosted.HostedMembers O (claimShapes preceding ++ portShapes contracts ids) :=
  hostMembers contracts ids statement (drawOf contracts ids draws) preceding

/-- The host targets at the draws `draws`. -/
abbrev targetsAt (statement : S) (draws : Draws contracts ids) :
    Fin (shape.claimCount + (claimShapes preceding ++ portShapes contracts ids).length) → F128 :=
  hostTargets (shape := shape) contracts ids statement (drawOf contracts ids draws) preceding
    nativeTargets

/-- **Soundness of the port reduction at one input.** Suppose the parameter draw is sound: if
`state` fails, the drawn host claims are false except with error `drawError`. Then the whole
batch is sound with that error, the host's error, and nothing for the final check.

Read `Checked s d state post err` as: if `state` fails at oracle data `d`, the verifier accepts
`s` with output satisfying `post` with error at most `err` at each challenge. The premise
`agree` is the host's condition that the native and member terms agree. The premise `finish`
says an accepted, undeferred output satisfying `post` is a true host output.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_checked (statement : S) (data : O.Data) {state : Prop}
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    {drawError : Errors (drawSpec contracts ids)}
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (draw : Checked (drawProtocol contracts ids ()) data state
      (fun draws e => (targetsAt contracts ids preceding nativeTargets statement draws, e) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      drawError)
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data state post
      (errors drawError (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ portShapes contracts ids))
        (fun _ => 0))) := by
  unfold portProtocol
  refine Checked.bind (p := drawSpec contracts ids)
    (q := FreeM.append (Hosted.hostProtocolSpec shape (claimShapes preceding ++
      portShapes contracts ids)) fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done)
      (Hosted.hostRbrError shape (claimShapes preceding ++ portShapes contracts ids))
      (fun _ => 0)) draw ?_
  intro draws e
  have host := Checked.of_sound
    (s := Hosted.hostProtocol native (membersAt contracts ids preceding statement draws))
    (a := targetsAt contracts ids preceding nativeTargets statement draws) (d := e)
    (post := fun u e' => (u, e') ∈
      Hosted.hostOutputLanguage native (membersAt contracts ids preceding statement draws))
    (Hosted.hostSecure native _ (agree draws)).sound id (fun _ h => h)
  refine Checked.bind (p := Hosted.hostProtocolSpec shape (claimShapes preceding ++
      portShapes contracts ids)) (q := OracleProtocolSpec.done) (cost := fun _ => 0) host ?_
  intro result e'
  refine ⟨.done fun bad accepted => bad ?_⟩
  have passed : decide (result.2.2.2.2.isNone = true) = true :=
    accepted.1 ⟨"port terminal has no deferred claim", decide (result.2.2.2.2.isNone = true)⟩
      List.mem_cons_self
  exact finish draws result e' (of_decide_eq_true passed) accepted.2

/-- **Completeness of the port reduction at one input.** If no member defers and every draw
gives true host claims, the honest run accepts. It keeps the oracle data, and its host output
is true for the drawn members.

Read `HonestAt s d post` as: every honest run of `s` at data `d` accepts with output
satisfying `post`. The premise `undeferred` makes the final check pass. The premise `valid` is
the input relation: the host claims hold at every value of the late draws.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_honest (statement : S) (data : O.Data)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (undeferred : ∀ s ∈ claimShapes preceding ++ portShapes contracts ids, s.defers = false)
    (valid : ∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
      Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws)) :
    HonestAt (portProtocol contracts ids native preceding nativeTargets statement) data
      fun out e => e = data ∧ (out.2, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement out.1.draws) := by
  have none := no_deferred_member (claimShapes preceding ++ portShapes contracts ids) undeferred
  unfold portProtocol
  refine honest_bind (mid := fun _ e => e = data) (draw_honest contracts ids data) ?_
  intro draws e same
  subst e
  refine honest_bind (mid := fun result e => e = data ∧ (result, e) ∈
    Hosted.hostOutputLanguage native (membersAt contracts ids preceding statement draws)) ?_ ?_
  · intro obs hobs
    have complete := (Hosted.hostSecure native _ (agree draws)).complete
      (by rw [no_deferrals _ undeferred]; omega)
    obtain ⟨accepted, output⟩ := complete _ () (valid draws) obs hobs
    have same := Choreo.jointRunAux_claim_eq_evalClaim
      (Hosted.hostProtocol native (membersAt contracts ids preceding statement draws)
        (targetsAt contracts ids preceding nativeTargets statement draws)) () data true obs hobs
    exact ⟨accepted, (congrArg Prod.snd same).trans (Reduce.Cycles.host_data native _ _ data obs.1),
      output⟩
  · rintro result e ⟨same, output⟩ obs hobs
    subst e
    have passed : result.2.2.2.2.isNone = true := by rw [output.2.2, none]; rfl
    simp only [Choreo.jointRunAux_finish, passed, decide_true, mem_support_pure_iff] at hobs
    subst hobs
    exact ⟨rfl, rfl, output⟩

/-- **Perfect completeness of the port reduction** at a fixed statement, in ArkLib's form.

The input relation fixes the statement and requires true host claims at every draw. The output
relation says the host output is true for the members at the reported draws.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_complete (statement : S)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (undeferred : ∀ s ∈ claimShapes preceding ++ portShapes contracts ids, s.defers = false) :
    Choreo.PerfectlyComplete (portProtocol contracts ids native preceding nativeTargets)
      {x | x.1.1 = statement ∧ ∀ draws,
        (targetsAt contracts ids preceding nativeTargets statement draws, x.1.2) ∈
          Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws)}
      {y | (y.1.1.2, y.1.2) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement y.1.1.1.draws)} := by
  rintro ⟨s, d⟩ ⟨⟩ ⟨same, valid⟩ obs hobs
  subst same
  obtain ⟨accepted, -, output⟩ :=
    portProtocol_honest contracts ids native preceding nativeTargets s d agree undeferred valid obs
      hobs
  exact ⟨accepted, output⟩

end Security

section Packet

/-- The families before the first occurrence of `id`, when the list is split at it. -/
private theorem takeWhile_split {before after : List PortId} {id : PortId} (fresh : id ∉ before) :
    (before ++ id :: after).takeWhile (· != id) = before := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro a mem
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact fresh mem

/-- **With distinct families, a family's draws follow the earlier families' draws.** Read
`ids = before ++ id :: after`, with `id` not among the earlier families. The family's slice
starts after the draws of `before`, so the slices of distinct families never overlap.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem drawOffset_of_split {before after : List PortId} {id : PortId}
    (split : ids = before ++ id :: after) (fresh : id ∉ before) :
    drawOffset contracts ids id =
      (before.map fun earlier => (contracts earlier).drawCount).sum := by
  subst split
  unfold drawOffset
  rw [takeWhile_split fresh]

/-- **With distinct families, a family's first member follows the earlier families' members.**

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem firstMember_of_split {before after : List PortId} {id : PortId} (preceding : ℕ)
    (split : ids = before ++ id :: after) (fresh : id ∉ before) :
    firstMember contracts ids preceding id =
      preceding + (before.map fun earlier => (contracts earlier).shapes.length).sum := by
  subst split
  unfold firstMember
  rw [takeWhile_split fresh]

/-- **A family's first member has its first shape.** The batch places the first member of a
listed family at `firstMember`.

Read `ids.takeWhile` up to the first occurrence of `id`. A repeated family reads its first
occurrence. -/
theorem firstMember_shape (preceding : List Hosted.MemberShape) (id : PortId)
    {first : Hosted.MemberShape} {rest : List Hosted.MemberShape}
    (listed : id ∈ ids) (first_eq : (contracts id).shapes = first :: rest) :
    (preceding ++ portShapes contracts ids)[firstMember contracts ids preceding.length id]? =
      some first := by
  rw [List.getElem?_append_right (by unfold firstMember; omega)]
  unfold firstMember
  rw [Nat.add_sub_cancel_left]
  exact shapes_at contracts id first_eq ids listed

/-- **The packet holds the whole block of the first member**, with no truncation or padding. -/
theorem portOutput_fields {shape : Hosted.NativeShape} (draws : Draws contracts ids)
    (preceding : List (HostedClaim O))
    (out : Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (id : PortId) {first : Hosted.MemberShape} {rest : List Hosted.MemberShape}
    (listed : id ∈ ids) (first_eq : (contracts id).shapes = first :: rest) :
    List.ofFn ((portOutput contracts ids draws preceding out).fields id) =
      (List.ofFn fun i => List.ofFn (out.2.2.2.1 i)).getD
        (firstMember contracts ids preceding.length id) [] := by
  have at_first := firstMember_shape contracts ids (claimShapes preceding) id listed first_eq
  rw [show (claimShapes preceding).length = preceding.length by simp [claimShapes]] at at_first
  have len := block_size out.2.2.2.1 at_first
  have count : (contracts id).fieldCount = first.outputCount := by
    unfold PortFamilyContract.fieldCount
    rw [first_eq]
  rw [← count] at len
  simp only [portOutput, listed, ↓reduceIte]
  exact ofFn_getD _ _ len

/-- **The packet point is the family's suffix of the host point.** -/
theorem portOutput_point {shape : Hosted.NativeShape} (draws : Draws contracts ids)
    (preceding : List (HostedClaim O))
    (out : Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (id : PortId) :
    (portOutput contracts ids draws preceding out).point id =
      Hosted.tailPoint (contracts id).pointBits out.1 := by
  exact point_roundtrip out.1

end Packet

end BinaryJoltQed.Piop.Reduce.Ports.General
