import BinaryJoltQed.Piop.Integer.Records.Proofs.DrawTests
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.General
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.HostPorts

/-!
# Soundness of the parameter draw for lawful port families

The parameter phase draws one uniform vector and nothing else. A false host claim survives it only
if a nonzero polynomial in the vector vanishes at the draw. So the draw is sound when each family's
claim gaps are polynomials of low degree in the draws.

A family is *lawful* when this holds for any affine reading of its slice. Its degree is then at most
the ledger charge of its own groups. That charge is at most the loss of the whole phase, so the
Schwartz–Zippel bound gives the ledger's node error.

## Main statements

* `PortFamilyContract.Lawful`, `BatchLawful`: the law of one family and of the whole batch.
* `batchLawful_of_lawful`: lawful families make a lawful batch.
* `drawProtocol_checked`: draw-phase soundness from a polynomial certificate.
* `hostDraw_checked`: the draw certificate of the port reduction for a lawful batch.
* `portProtocol_checked_lawful`, `portProtocol_checked_of_lawful`: soundness of the whole port
  reduction with no draw premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open Interactive Interaction OracleComp Verifier.Transcript MvPolynomial
open scoped ENNReal
open BinaryJoltQed.Piop.Ports (PortId)
open Router.Slots (Checked Errors)
open Integer.Records.DrawProof (Low Test)
open Memory.Bytecode.HostComposition (errors)
open private Reduce.Ports.HostPorts.input_iff from BinaryJoltQed.Piop.Reduce.Ports.Proofs.HostPorts

variable {O : OracleBundle} {S : Type}

/-- **The gap of a hosted claim**: its cube sum minus its target. The claim is true exactly when
the gap is zero. -/
def claimGap (data : O.Data) (claim : HostedClaim O) : F128 :=
  Hosted.cubeSum (claim.member.summand data) - claim.target

/-- **The ledger charge of one family**: the sum of the losses of its nonempty groups.

The ledger gives each family its own relation, so this is the loss the family alone charges.

`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def familyCharge (groups : List Ledger.GroupKind) : ℕ :=
  ((groups.flatMap fun kind => Ledger.group kind 0).map fun group => group.kind.loss).sum

/-- **A lawful port family.** Read the family's slice affinely from any vector of draws. Then every
claim gap is a polynomial of degree at most the family's ledger charge.

Read `slice x index` as the family's draw at `index` when the vector is `x`. The premise asks each
draw to be affine in `x`, as a coordinate read is. The conclusion indexes the gaps by claim
position, with zero past the end. -/
def PortFamilyContract.Lawful (contract : PortFamilyContract O S) : Prop :=
  ∀ (statement : S) (first : ℕ) (data : O.Data) {n : ℕ}
    (slice : (Fin n → F128) → Fin contract.drawCount → F128),
    (∀ index, Low 1 fun x => slice x index) →
    ∀ index, Low (familyCharge contract.parameterGroups) fun x =>
      ((contract.claims statement (slice x) first).map (claimGap data)).getD index 0

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)

/-- The claim gaps of one family at a draw vector of the batch. -/
def familyGaps (statement : S) (preceding : ℕ) (data : O.Data) (id : PortId)
    (draws : Draws contracts ids) : List F128 :=
  ((contracts id).claims statement (familyDraws contracts ids (drawOf contracts ids draws) id)
    (firstMember contracts ids preceding id)).map (claimGap data)

/-- **A lawful batch.** Every claim gap of every listed family is a polynomial in the batch draws of
degree at most the loss of the parameter phase.

Read `preceding` as the number of earlier hosted members. It fixes the member indices that the
claims read. -/
def BatchLawful (statement : S) (preceding : ℕ) (data : O.Data) : Prop :=
  ∀ id ∈ ids, ∀ index, Low (drawLoss contracts ids) fun draws : Draws contracts ids =>
    (familyGaps contracts ids statement preceding data id draws).getD index 0

section Charge

open Ledger (ChallengeGroup GroupKind relationBit phaseLoss)

/-- A right fold by maximum bounds every entry of the list. -/
private theorem le_fold_max {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left ..
    · exact le_trans (ih h) (le_max_right ..)

/-- The phase loss bounds the charge of any relation that some group enters. -/
private theorem charged_le {groups : List ChallengeGroup} {g : ChallengeGroup} (mem : g ∈ groups)
    {r : ℕ} (hr : r ∈ g.relations) :
    ((groups.filter fun g => relationBit r ∈ g.relations.map relationBit).map
      (·.kind.loss)).sum ≤ phaseLoss groups := by
  let bits := (groups.flatMap fun g => g.relations.map relationBit).dedup
  have hb : relationBit r ∈ bits :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g, mem, List.mem_map_of_mem hr⟩)
  have hn : bits.isEmpty ≠ true := by
    intro he
    have : bits = [] := List.isEmpty_iff.mp he
    simp [this] at hb
  unfold phaseLoss
  rw [ite_eq_right hn]
  exact le_fold_max (List.mem_map.mpr ⟨_, hb, rfl⟩)

/-- Every group of one family enters only the family's relation. -/
private theorem family_relations {kinds : List GroupKind} {r : ℕ} {g : ChallengeGroup}
    (mem : g ∈ kinds.flatMap (Ledger.group · r)) : g.relations = [r] := by
  obtain ⟨k, _, hg⟩ := List.mem_flatMap.mp mem
  unfold Ledger.group at hg
  split at hg
  · simp at hg
  · rw [List.mem_singleton.mp hg]

/-- The losses of a family's groups do not depend on its relation tag. -/
private theorem loss_sum (kinds : List GroupKind) (r : ℕ) :
    ((kinds.flatMap (Ledger.group · r)).map (·.kind.loss)).sum = familyCharge kinds := by
  induction kinds with
  | nil => rfl
  | cons k ks ih =>
    unfold familyCharge at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
    by_cases h : k.len = 0 <;> simp [Ledger.group, h]

/-- A family's own relation charges exactly the family's charge. -/
private theorem family_charge (kinds : List GroupKind) (r : ℕ) :
    (((kinds.flatMap (Ledger.group · r)).filter fun g =>
      relationBit r ∈ g.relations.map relationBit).map (·.kind.loss)).sum = familyCharge kinds := by
  rw [List.filter_eq_self.mpr fun g mem => by simp [family_relations mem], loss_sum]

/-- **A family's charge is at most the phase loss.** The ledger gives the family its own relation,
and the phase loss is the largest charge of any relation.

`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem familyCharge_le_drawLoss {id : PortId} (listed : id ∈ ids) :
    familyCharge (contracts id).parameterGroups ≤ drawLoss contracts ids := by
  have nonempty : ids.isEmpty = false := by
    cases ids with
    | nil => simp at listed
    | cons => rfl
  unfold drawLoss
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp listed
  have mem : ((contracts ids[i]).parameterGroups, i) ∈
      (ids.map fun id => (contracts id).parameterGroups).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp mem
  by_cases zero : familyCharge (contracts ids[i]).parameterGroups = 0
  · omega
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil
    ((contracts ids[i]).parameterGroups.flatMap (Ledger.group · i)) fun none => by
      apply zero
      rw [← loss_sum _ i, none]
      rfl
  have total := family_charge (contracts ids[i]).parameterGroups i
  have gmem : g ∈ Ledger.parameterGroups (ids.map fun id => (contracts id).parameterGroups) := by
    unfold Ledger.parameterGroups
    rw [split]
    simp only [List.flatMap_append, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inl hg)
  refine le_trans ?_ (charged_le gmem (r := i) (by simp [family_relations hg]))
  unfold Ledger.parameterGroups
  rw [split]
  simp only [List.flatMap_append, List.flatMap_cons, List.filter_append, List.map_append,
    List.sum_append]
  omega

end Charge

/-- **Lawful families make a lawful batch.** Each family reads its slice by coordinate reads, which
are affine. -/
theorem batchLawful_of_lawful (lawful : ∀ id ∈ ids, (contracts id).Lawful) (statement : S)
    (preceding : ℕ) (data : O.Data) : BatchLawful contracts ids statement preceding data := by
  intro id listed index
  exact (lawful id listed statement (firstMember contracts ids preceding id) data
    (fun draws => familyDraws contracts ids (drawOf contracts ids draws) id)
    (fun index => Low.draw (drawOffset contracts ids id + index.val)) index).mono
    (familyCharge_le_drawLoss contracts ids listed)

/-- Transport the script and the sampler through the same branch of the spec. -/
private theorem checkedCast {X : Type} {d : O.Data} {p q : OracleProtocolSpec}
    (hp : p = q) {s : Choreo.OracleScript Unit O X O q Unit Unit}
    {u : Choreo.HasUniformChallenges q} {state : Prop} {post : X → O.Data → Prop}
    {error : ℝ≥0∞} (v : Choreo.HasUniformChallenges p)
    (heq : v = Eq.mpr (congrArg Choreo.HasUniformChallenges hp) u)
    (hs : @Checked O O X q u (s ()) d state post (fun _ => error)) :
    @Checked O O X p v
      ((Eq.mpr (congrArg (fun r => Choreo.OracleScript Unit O X O r Unit Unit) hp) s) ())
      d state post (fun _ => error) := by
  subst q
  subst v
  exact hs

/-- **Draw-phase soundness from a polynomial certificate.** Suppose `keep` holds and some draw
fails `Q`. Suppose also a nonzero polynomial of degree at most the phase loss vanishes wherever `Q`
holds. Then the draw passes with error at most the node error of the phase.

Read `Checked s d state post err` as: if `state` fails, the verifier accepts with `post` with error
at most `err`. `keep` is any obligation that the draw leaves unchanged. The premise `finish` says
the output condition gives `keep` and `Q` at the drawn vector.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem drawProtocol_checked (data : O.Data) (keep : Prop) (Q : Draws contracts ids → Prop)
    (post : Draws contracts ids → O.Data → Prop)
    (low : ¬ (∀ draws, Q draws) → ∃ p : MvPolynomial (Fin (drawCount contracts ids)) F128,
      p ≠ 0 ∧ p.totalDegree ≤ drawLoss contracts ids ∧ ∀ draws, Q draws → eval draws p = 0)
    (finish : ∀ draws, post draws data → keep ∧ Q draws) :
    Checked (drawProtocol contracts ids ()) data (keep ∧ ∀ draws, Q draws) post
      (drawErrors contracts ids) := by
  unfold drawProtocol drawErrors
  split
  · rename_i h
    apply checkedCast (X := Draws contracts ids) (O := O) (d := data) (p := drawSpec contracts ids)
      (state := keep ∧ ∀ draws, Q draws) (post := post)
      (q := OracleProtocolSpec.done) (u := inferInstance)
      (error := Ledger.nodeError (drawLoss contracts ids))
      (by simp [drawSpec, h]) (drawUniform contracts ids)
      (by unfold drawUniform; split <;> rfl)
    refine ⟨.done fun bad accepted => bad ⟨(finish _ accepted.2).1, fun z => ?_⟩⟩
    have zero : z = fun _ => 0 :=
      funext fun i => absurd i.isLt (by simp [drawCount, List.isEmpty_iff.mp h])
    rw [zero]
    exact (finish _ accepted.2).2
  · rename_i h
    apply checkedCast (X := Draws contracts ids) (O := O) (d := data) (p := drawSpec contracts ids)
      (state := keep ∧ ∀ draws, Q draws) (post := post)
      (q := OracleProtocolSpec.challenge (Draws contracts ids) OracleProtocolSpec.done)
      (u := inferInstance) (error := Ledger.nodeError (drawLoss contracts ids))
      (by simp [drawSpec, h]) (drawUniform contracts ids)
      (by unfold drawUniform; split <;> first | rfl | contradiction)
    refine ⟨.oracleChallenge (fun z : Draws contracts ids => keep ∧ Q z)
      (fun bad => ?_) fun z => .done fun hn accepted => hn (finish z accepted.2)⟩
    change Pr{let z ← $ᵗ (Draws contracts ids)}[keep ∧ Q z] ≤
      Ledger.nodeError (drawLoss contracts ids)
    by_cases held : keep
    · obtain ⟨p, nz, deg, vanish⟩ := low fun all => bad ⟨held, all⟩
      refine le_trans ?_ (prEvent_eval_eq_zero_univ_le_div p nz deg)
      exact prEvent_mono _ _ _ fun z hz => vanish z hz.2
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ ok => held ok.1)).trans_le bot_le

/-- The claims hold exactly when every gap is zero, read by position with zero past the end. -/
private theorem gaps_zero_iff (data : O.Data) (claims : List (HostedClaim O)) :
    (∀ c ∈ claims, c.target = Hosted.cubeSum (c.member.summand data)) ↔
      ∀ index, (claims.map (claimGap data)).getD index 0 = 0 := by
  constructor
  · intro all index
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : claims[index]? with
    | none => rfl
    | some c => simp [claimGap, all c (List.mem_of_getElem? h)]
  · intro zero c mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have := zero i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at this
    exact (sub_eq_zero.mp this).symm

section Host

variable {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- The host input language of hosted claims, along an equality of their shapes. -/
private theorem cast_input (claims : List (HostedClaim O)) {ss : List Hosted.MemberShape}
    (same : claimShapes claims = ss) (native : Hosted.NativePart O shape)
    (targets : Fin shape.claimCount → F128) (d : O.Data) :
    let members : Hosted.HostedMembers O ss := same ▸ claimMembers claims
    let allTargets : Fin (shape.claimCount + ss.length) → F128 :=
      same ▸ batchTargets (shape := shape) targets claims
    (allTargets, d) ∈ Hosted.hostInputLanguage native members ↔
      (∀ j, targets j = Hosted.cubeSum (native.summand j d)) ∧
      ∀ c ∈ claims, c.target = Hosted.cubeSum (c.member.summand d) := by
  subst ss
  exact Reduce.Ports.HostPorts.input_iff claims native targets d

/-- **The host input at a draw**: the native claims and every listed claim are true. -/
theorem host_input_iff (statement : S) (draws : Draws contracts ids) (data : O.Data) :
    (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws) ↔
      (∀ j, nativeTargets j = Hosted.cubeSum (native.summand j data)) ∧
      ∀ c ∈ portClaims contracts ids statement (drawOf contracts ids draws) preceding,
        c.target = Hosted.cubeSum (c.member.summand data) := by
  exact cast_input (portClaims contracts ids statement (drawOf contracts ids draws) preceding)
    (portClaims_shapes contracts ids statement (drawOf contracts ids draws) preceding) native
    nativeTargets data

/-- **A lawful batch has a polynomial certificate for its host input.** If the host input fails at
some draw, one nonzero polynomial of degree at most the phase loss vanishes wherever it holds.

The native and earlier claims do not depend on the draws. When one of them fails, the constant
polynomial one serves. -/
theorem host_low (statement : S) (data : O.Data)
    (lawful : BatchLawful contracts ids statement preceding.length data) :
    ¬ (∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws)) →
      ∃ p : MvPolynomial (Fin (drawCount contracts ids)) F128,
        p ≠ 0 ∧ p.totalDegree ≤ drawLoss contracts ids ∧
        ∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
          Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws) →
          eval draws p = 0 := by
  have post : ∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
      Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws) ↔
      ((∀ j, nativeTargets j = Hosted.cubeSum (native.summand j data)) ∧
        ∀ c ∈ preceding, c.target = Hosted.cubeSum (c.member.summand data)) ∧
      ∀ id : {id // id ∈ ids}, ∀ index,
        (familyGaps contracts ids statement preceding.length data id.1 draws).getD index 0 = 0 := by
    intro draws
    rw [host_input_iff, portClaims, List.forall_mem_append, List.forall_mem_flatMap, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [Subtype.forall]
    exact forall₂_congr fun id _ => gaps_zero_iff data _
  have test := (Test.fixed (n := drawCount contracts ids) (d := drawLoss contracts ids)
      ((∀ j, nativeTargets j = Hosted.cubeSum (native.summand j data)) ∧
        ∀ c ∈ preceding, c.target = Hosted.cubeSum (c.member.summand data))).and
    (Test.all fun id : {id // id ∈ ids} => Test.all fun index =>
      Test.eq (lawful id.1 id.2 index) (Low.const 0) (fun _ => Iff.rfl) Iff.rfl)
  refine (test.congr ((forall_congr' post).trans ⟨fun h => ⟨(h 0).1,
    fun id index z => (h z).2 id index⟩, fun h z => ⟨h.1, fun id index => h.2 id index z⟩⟩)
    post).2

/-- **The draw certificate of the port reduction for a lawful batch.** If the host input fails at
some draw, the drawn host input holds with error at most the node error of the phase.

This is the premise `draw` of `portProtocol_checked`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem hostDraw_checked (statement : S) (data : O.Data)
    (lawful : BatchLawful contracts ids statement preceding.length data) :
    Checked (drawProtocol contracts ids ()) data
      (∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      (fun draws e => (targetsAt contracts ids preceding nativeTargets statement draws, e) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      (drawErrors contracts ids) :=
  (drawProtocol_checked contracts ids data True _ _
    (host_low contracts ids native preceding nativeTargets statement data lawful)
    fun _ h => ⟨trivial, h⟩).weaken And.right fun _ _ h => h

/-- **Soundness of the port reduction for a lawful batch**, with no draw premise. If some draw
gives a false host input, the verifier accepts with output `post` with error at most the phase
error, the host error and nothing for the final check.

The premise `agree` is the host's condition that the native and member terms agree. The premise
`finish` says an accepted, undeferred output satisfying `post` is a true host output.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_checked_lawful (statement : S) (data : O.Data)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    (lawful : BatchLawful contracts ids statement preceding.length data)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ portShapes contracts ids))
        (fun _ => 0))) :=
  portProtocol_checked contracts ids native preceding nativeTargets statement data agree
    (hostDraw_checked contracts ids native preceding nativeTargets statement data lawful) finish

/-- **Soundness of the port reduction for lawful families**, with no draw premise. -/
theorem portProtocol_checked_of_lawful (statement : S) (data : O.Data)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids) → O.Data → Prop}
    (lawful : ∀ id ∈ ids, (contracts id).Lawful)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ portShapes contracts ids))
        (fun _ => 0))) :=
  portProtocol_checked_lawful contracts ids native preceding nativeTargets statement data
    (batchLawful_of_lawful contracts ids lawful statement preceding.length data) agree finish

end Host

end BinaryJoltQed.Piop.Reduce.Ports.General
