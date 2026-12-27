import BinaryJoltQed.Piop.Composition.Proofs.Reduction.LateParameters
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Epoch1.Contracts
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws
import BinaryJoltQed.Piop.Memory.Read.Defs.General

/-!
# The Zicclsm port batch is today's batch

The general port batch over the straddle contracts is today's batch. It has the same protocol
specification, the same draws up to a cast of the index, and the same hosted claims and field
block. Each straddle contract reads only its own draws, and its groups give today's draw count.

Each straddle contract is lawful: read its slice affinely from any vector, and every claim gap
has degree at most the family's ledger charge. The bound is `LateParameters.slice_member_low`,
the degree of a member in the family's own draws. A mixed batch reuses this law for its
straddle families. The Zicclsm batch is lawful with no premise as an instance.

## Main statements

* `groups_drawCount`, `sliceParameters_congr`: each contract reads exactly its own draws.
* `zicclsmContract_lawful`, `zicclsmContracts_lawful`: the law of each straddle family.
* `zicclsm_protocolSpec`, `zicclsm_hostClaims`, `zicclsm_firstMember`, `zicclsm_drawLoss`:
  the Zicclsm instance is today's batch.
* `zicclsm_batchLawful`: the Zicclsm batch is lawful.
* `zicclsm_hostDraw_checked`, `zicclsm_portProtocol_checked`: its draw certificate and the
  soundness of its port reduction, with no draw premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open Interactive Interaction OracleComp Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)
open Router.Slots (Checked)
open Integer.Records.DrawProof (Low)
open Memory.Bytecode.HostComposition (errors)
open Epoch1 (Geometry Input Tables familyClaim sliceParameters)
open Memory.Read.General (zicclsmIds)
open private padding_lt from BinaryJoltQed.Piop.Reduce.Ports.Proofs.ZicclsmDecode

variable {O : OracleBundle}

/-- A list map over `attach` equals a plain map when the two functions agree on members. -/
private theorem attach_map_eq {α β : Type*} (l : List α) (F : {x // x ∈ l} → β) (G : α → β)
    (agree : ∀ x (mem : x ∈ l), F ⟨x, mem⟩ = G x) : l.attach.map F = l.map G := by
  rw [← List.attach_map_val (l := l) (f := G)]
  exact List.map_congr_left fun ⟨x, mem⟩ _ => agree x mem

/-- A flat map depends only on its function at members of the list. -/
private theorem flatMap_congr_mem {α β : Type*} (l : List α) (f g : α → List β)
    (agree : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [agree a List.mem_cons_self, ih fun x hx => agree x (List.mem_cons_of_mem a hx)]

variable (geometry : Geometry) (view : O.Data → Tables geometry)

/-- **A straddle family's groups draw its parameters**, so the contract's count is today's. -/
theorem groups_drawCount (family : StraddleFamily) :
    groupDrawCount (Epoch1.parameterGroups geometry family) = geometry.familyDrawCount family := by
  simp only [groupDrawCount, Epoch1.parameterGroups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Ledger.GroupKind.len, Epoch1.Geometry.familyDrawCount,
    Epoch1.Geometry.baseMirrorStart, Epoch1.Geometry.recordPointStart,
    Epoch1.Geometry.protectionStart]
  omega

/-- **The straddle decoder reads only the family's own draws.** Two slices that agree below the
family's draw count give the same parameters. -/
theorem sliceParameters_congr (family : StraddleFamily) {a b : ℕ → F128}
    (agree : ∀ i < geometry.familyDrawCount family, a i = b i) :
    sliceParameters geometry family a = sliceParameters geometry family b := by
  have cycle (c) : chunkStart (geometry.shape family).cycleMirrored c +
      ((geometry.shape family).cycleMirrored c).toNat < geometry.ports.cycleDrawCount family :=
    padding_lt _ c
  have base (c) : chunkStart (geometry.shape family).baseMirrored c +
      ((geometry.shape family).baseMirrored c).toNat < geometry.ports.baseDrawCount family :=
    padding_lt _ c
  have protection : geometry.protectionStart family = geometry.ports.cycleDrawCount family := rfl
  have start : geometry.recordPointStart family =
      geometry.protectionStart family + (geometry.ports.protects family).toNat := rfl
  have mirror : geometry.baseMirrorStart family =
      geometry.recordPointStart family + geometry.recordBits family + 1 := rfl
  have total : geometry.familyDrawCount family =
      geometry.baseMirrorStart family + geometry.ports.baseDrawCount family := rfl
  unfold sliceParameters
  congr 1
  · funext c
    exact agree _ (by have := cycle c.1; omega)
  · funext c
    exact agree _ (by have := cycle c; omega)
  · by_cases h : geometry.ports.protects family
    · have one : (geometry.ports.protects family).toNat = 1 := by simp [h]
      simp only [h, ↓reduceIte]
      rw [agree _ (by omega)]
    · simp [h]
  · funext c
    exact agree _ (by have := c.isLt; omega)
  · exact agree _ (by omega)
  · funext c
    exact agree _ (by have := base c.1; omega)
  · funext c
    exact agree _ (by have := base c; omega)

/-- Renaming into `PortId` keeps the comparison of two straddle families. -/
private theorem ofStraddle_bne (a f : StraddleFamily) :
    (PortId.ofStraddle a != PortId.ofStraddle f) = (a != f) := by
  cases a <;> cases f <;> rfl

/-- The families before a straddle family, renamed into `PortId`. -/
private theorem takeWhile_ofStraddle (families : List StraddleFamily) (family : StraddleFamily) :
    (families.map PortId.ofStraddle).takeWhile (· != PortId.ofStraddle family) =
      (families.takeWhile (· != family)).map PortId.ofStraddle := by
  rw [List.takeWhile_map]
  simp only [Function.comp_def, ofStraddle_bne]

/-- A straddle family's contract in `zicclsmContracts` is its `zicclsmContract`. -/
theorem contracts_ofStraddle (family : StraddleFamily) :
    zicclsmContracts geometry view (PortId.ofStraddle family) =
      zicclsmContract geometry family view := by
  cases family <;> rfl

/-- **The Zicclsm batch draws as many values as today's batch.** -/
theorem zicclsm_drawCount :
    drawCount (zicclsmContracts geometry view) (zicclsmIds geometry.ports) =
      geometry.drawCount := by
  simp only [drawCount, zicclsmIds, List.map_map, Function.comp_def, contracts_ofStraddle,
    zicclsmContract, PortFamilyContract.drawCount, groups_drawCount, Epoch1.Geometry.drawCount]

/-- **The Zicclsm batch hosts today's member shapes**, in the same order. -/
theorem zicclsm_shapes :
    portShapes (zicclsmContracts geometry view) (zicclsmIds geometry.ports) =
      Epoch1.crossingShapes geometry := by
  simp only [portShapes, zicclsmIds, List.flatMap_map, contracts_ofStraddle, zicclsmContract,
    Epoch1.crossingShapes]

/-- **The Zicclsm parameter phase is today's parameter phase.** -/
theorem zicclsm_drawSpec :
    drawSpec (zicclsmContracts geometry view) (zicclsmIds geometry.ports) =
      Epoch1.portDrawSpec geometry := by
  unfold drawSpec Epoch1.portDrawSpec Draws Epoch1.Draws
  rw [zicclsm_drawCount]
  simp [zicclsmIds]

/-- **The Zicclsm batch has today's protocol specification.** -/
theorem zicclsm_protocolSpec (nativeShape : Hosted.NativeShape)
    (preceding : List Hosted.MemberShape) :
    portProtocolSpec (zicclsmContracts geometry view) (zicclsmIds geometry.ports) nativeShape
      preceding = Epoch1.portProtocolSpec geometry nativeShape preceding := by
  unfold portProtocolSpec Epoch1.portProtocolSpec
  rw [zicclsm_shapes, zicclsm_drawSpec]

/-- **The Zicclsm draw phase has today's ledger loss.** -/
theorem zicclsm_drawLoss :
    drawLoss (zicclsmContracts geometry view) (zicclsmIds geometry.ports) =
      Composition.Epoch1.lateLoss geometry := by
  simp only [drawLoss, Composition.Epoch1.lateLoss, zicclsmIds, List.isEmpty_map, List.map_map,
    Function.comp_def, contracts_ofStraddle, zicclsmContract]

/-- **An occupied family's draws start at today's offset.** The premise matters. Today an
unoccupied load family has offset zero by convention. The general offset of an unlisted family
counts every listed family's draws. Rust draws nothing for an unlisted family, so neither value
is ever read.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem zicclsm_drawOffset (family : StraddleFamily)
    (occupied : geometry.ports.occupied family = true) :
    drawOffset (zicclsmContracts geometry view) (zicclsmIds geometry.ports)
      (PortId.ofStraddle family) = geometry.familyOffset family := by
  unfold drawOffset zicclsmIds
  rw [takeWhile_ofStraddle, List.map_map]
  simp only [Function.comp_def, contracts_ofStraddle, zicclsmContract,
    PortFamilyContract.drawCount, groups_drawCount]
  unfold occupiedFamilies
  cases family with
  | load => simp [occupied, Epoch1.Geometry.familyOffset]
  | store =>
    cases h : geometry.ports.occupied StraddleFamily.load <;>
      simp [h, occupied, Epoch1.Geometry.familyOffset]

/-- **A family's first member has today's index**, so the packet reads the same block. -/
theorem zicclsm_firstMember (preceding : ℕ) (family : StraddleFamily) :
    firstMember (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding
      (PortId.ofStraddle family) = Epoch1.firstMember geometry preceding family := by
  unfold firstMember Epoch1.firstMember zicclsmIds
  rw [takeWhile_ofStraddle, List.map_map]
  simp only [Function.comp_def, contracts_ofStraddle, zicclsmContract, List.length_map]

/-- A listed crossing member's claim is the claim of its kind. -/
private theorem crossingClaim_eq (input : Input geometry) (draws : Epoch1.Draws geometry)
    (preceding : ℕ) (entry : Epoch1.CrossingMember geometry)
    (mem : entry ∈ Epoch1.crossingMembers geometry input draws) :
    Epoch1.crossingClaim geometry view input draws preceding ⟨entry, mem⟩ =
      familyClaim geometry entry.family view input (Epoch1.parameters geometry draws entry.family)
        (Epoch1.firstMember geometry preceding entry.family) entry.kind :=
  rfl

/-- An occupied family's general claims are today's claims of its kinds. -/
private theorem family_claims (input : Input geometry) (draws : Epoch1.Draws geometry)
    (preceding : ℕ) (family : StraddleFamily) (occupied : geometry.ports.occupied family = true) :
    (zicclsmContracts geometry view (PortId.ofStraddle family)).claims input
        (familyDraws (zicclsmContracts geometry view) (zicclsmIds geometry.ports)
          (Epoch1.drawOf draws) (PortId.ofStraddle family))
        (firstMember (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding
          (PortId.ofStraddle family)) =
      (Epoch1.kinds family).map (familyClaim geometry family view input
        (Epoch1.parameters geometry draws family)
        (Epoch1.firstMember geometry preceding family)) := by
  have count : (zicclsmContracts geometry view (PortId.ofStraddle family)).drawCount =
      geometry.familyDrawCount family := by
    rw [contracts_ofStraddle]
    exact groups_drawCount geometry family
  have params : sliceParameters geometry family (sliceAt (familyDraws (zicclsmContracts geometry
      view) (zicclsmIds geometry.ports) (Epoch1.drawOf draws) (PortId.ofStraddle family))) =
        Epoch1.parameters geometry draws family := by
    refine sliceParameters_congr geometry family fun i hi => ?_
    have inside : i < (zicclsmContracts geometry view (PortId.ofStraddle family)).drawCount := by
      rw [count]
      exact hi
    simp only [sliceAt, familyDraws, inside, ↓reduceDIte,
      zicclsm_drawOffset geometry view family occupied]
  rw [← params, ← zicclsm_firstMember geometry view preceding family]
  cases family <;> rfl

/-- **At today's draw vector the Zicclsm claims are today's hosted claims.** -/
theorem zicclsm_portClaims (input : Input geometry) (draws : Epoch1.Draws geometry)
    (preceding : List (HostedClaim O)) :
    portClaims (zicclsmContracts geometry view) (zicclsmIds geometry.ports) input
      (Epoch1.drawOf draws) preceding = Epoch1.hostClaims geometry view input draws preceding := by
  unfold portClaims Epoch1.hostClaims
  rw [attach_map_eq _ _ _ (crossingClaim_eq geometry view input draws preceding.length)]
  refine congrArg (fun rest => preceding ++ rest) ?_
  unfold zicclsmIds Epoch1.crossingMembers
  rw [List.flatMap_map, List.map_flatMap]
  refine flatMap_congr_mem _ _ _ fun family mem => ?_
  have occupied : geometry.ports.occupied family = true := by
    simpa [occupiedFamilies] using (List.mem_filter.mp mem).2
  refine (family_claims geometry view input draws preceding.length family occupied).trans ?_
  rw [List.map_map]
  rfl

/-- The draw vector of today's batch with the same entries as a Zicclsm draw vector. -/
def zicclsmDraws (draws : Draws (zicclsmContracts geometry view) (zicclsmIds geometry.ports)) :
    Epoch1.Draws geometry :=
  fun index => draws (Fin.cast (zicclsm_drawCount geometry view).symm index)

/-- **The Zicclsm draws read as today's draws.** The cast changes only the type of the index. -/
theorem zicclsm_drawOf
    (draws : Draws (zicclsmContracts geometry view) (zicclsmIds geometry.ports)) :
    drawOf (zicclsmContracts geometry view) (zicclsmIds geometry.ports) draws =
      Epoch1.drawOf (zicclsmDraws geometry view draws) := by
  funext index
  have count := zicclsm_drawCount geometry view
  unfold drawOf Epoch1.drawOf
  by_cases h : index < geometry.drawCount
  · have h' : index < drawCount (zicclsmContracts geometry view) (zicclsmIds geometry.ports) := by
      rwa [count]
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : ¬index < drawCount (zicclsmContracts geometry view) (zicclsmIds geometry.ports) := by
      rwa [count]
    simp only [h, h', ↓reduceDIte]

/-- **The Zicclsm batch hosts today's claims** at every draw vector. -/
theorem zicclsm_hostClaims (input : Input geometry)
    (draws : Draws (zicclsmContracts geometry view) (zicclsmIds geometry.ports))
    (preceding : List (HostedClaim O)) :
    portClaims (zicclsmContracts geometry view) (zicclsmIds geometry.ports) input
      (drawOf (zicclsmContracts geometry view) (zicclsmIds geometry.ports) draws) preceding =
      Epoch1.hostClaims geometry view input (zicclsmDraws geometry view draws) preceding := by
  rw [zicclsm_drawOf]
  exact zicclsm_portClaims geometry view input _ preceding

/-- An entry of a mapped list, with zero past the end, keeps a bound common to all entries. -/
private theorem low_getD {n d : ℕ} {α : Type} (l : List α) (F : (Fin n → F128) → α → F128)
    (h : ∀ a ∈ l, Low d fun x => F x a) (index : ℕ) :
    Low d fun x => (l.map (F x)).getD index 0 := by
  by_cases hi : index < l.length
  · simpa [List.getD_eq_getElem?_getD, hi] using h _ (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, hi] using Low.const (n := n) (d := d) 0

/-- **A straddle family's charge pays for its members.** The point $\tau_P$ charges $m_P$ and the
weight $\eta$ charges one, so the charge is at least $m_P + 1$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups` -/
theorem recordBits_lt_familyCharge (family : StraddleFamily) :
    geometry.recordBits family + 1 ≤ familyCharge (Epoch1.parameterGroups geometry family) := by
  have point : geometry.recordBits family ≤ ((Ledger.group (.point (geometry.recordBits family))
      0).map fun group => group.kind.loss).sum := by
    unfold Ledger.group
    split <;> simp_all [Ledger.GroupKind.loss, Ledger.GroupKind.len]
  have weight : ((Ledger.group (.linear 1) 0).map fun group => group.kind.loss).sum = 1 := by
    simp [Ledger.group, Ledger.GroupKind.loss, Ledger.GroupKind.len]
  simp only [familyCharge, Epoch1.parameterGroups, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.sum_append]
  omega

/-- **The law of a straddle family.** Read the family's slice affinely from any vector. Then
every claim gap of the family is a polynomial of degree at most the family's ledger charge.

This holds for any listed set of families, so a batch that mixes straddle families with other
families reuses it. The bound is the degree of each member in the family's own draws, and the
point and bound weight pay for it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups` -/
theorem zicclsmContract_lawful (family : StraddleFamily) :
    (zicclsmContract geometry family view).Lawful := by
  intro input first data n slice affine index
  have hs : ∀ i, Low 1 fun x => sliceAt (slice x) i := by
    intro i
    by_cases h : i < (zicclsmContract geometry family view).drawCount
    · simpa [sliceAt, h] using affine ⟨i, h⟩
    · simpa [sliceAt, h] using Low.const (n := n) (d := 1) (0 : F128)
  simp only [zicclsmContract, List.map_map, Function.comp_def]
  refine (low_getD (d := geometry.recordBits family + 1) (Epoch1.kinds family) _
    (fun kind hk => ?_) index).mono (recordBits_lt_familyCharge geometry family)
  obtain ⟨lhs, rhs⟩ := Composition.Epoch1.LateParameters.slice_member_low
    (s := fun x => sliceAt (slice x)) input (view data) hs kind hk
  exact lhs.sub rhs

/-- **Every contract of the Zicclsm batch is lawful**: the straddle contracts by their law, and
the idle contracts because they have no claims. -/
theorem zicclsmContracts_lawful (id : PortId) : (zicclsmContracts geometry view id).Lawful := by
  unfold zicclsmContracts
  split
  · exact zicclsmContract_lawful geometry view _
  · intro _ _ _ n _ _ index
    simpa [idleContract] using Low.const (n := n) (d := familyCharge []) (0 : F128)

/-- **The Zicclsm batch is lawful**, as an instance of the family law.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups` -/
theorem zicclsm_batchLawful (input : Input geometry) (preceding : ℕ) (data : O.Data) :
    BatchLawful (zicclsmContracts geometry view) (zicclsmIds geometry.ports) input preceding
      data :=
  batchLawful_of_lawful _ _ (fun id _ => zicclsmContracts_lawful geometry view id) input
    preceding data

section Host

variable {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **The draw certificate of the Zicclsm port reduction**, with no premise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
theorem zicclsm_hostDraw_checked (input : Input geometry) (data : O.Data) :
    Checked (drawProtocol (zicclsmContracts geometry view) (zicclsmIds geometry.ports) ()) data
      (∀ draws, (targetsAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding
          nativeTargets input draws, data) ∈ Hosted.hostInputLanguage native
        (membersAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding input
          draws))
      (fun draws e => (targetsAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports)
          preceding nativeTargets input draws, e) ∈ Hosted.hostInputLanguage native
        (membersAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding input
          draws))
      (drawErrors (zicclsmContracts geometry view) (zicclsmIds geometry.ports)) :=
  hostDraw_checked _ _ native preceding nativeTargets input data
    (zicclsm_batchLawful geometry view input preceding.length data)

/-- **Soundness of the Zicclsm port reduction**, with no draw premise. The premises `agree` and
`finish` are those of `portProtocol_checked`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem zicclsm_portProtocol_checked (input : Input geometry) (data : O.Data)
    {post : PortOutput (zicclsmContracts geometry view) (zicclsmIds geometry.ports) ×
      Hosted.HostOutput shape (claimShapes preceding ++
        portShapes (zicclsmContracts geometry view) (zicclsmIds geometry.ports)) →
      O.Data → Prop}
    (agree : ∀ draws, Hosted.TermsAgree native
      (membersAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding input
        draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput (zicclsmContracts geometry view) (zicclsmIds geometry.ports) draws
        preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding input
          draws)) :
    Checked (portProtocol (zicclsmContracts geometry view) (zicclsmIds geometry.ports) native
        preceding nativeTargets input) data
      (∀ draws, (targetsAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding
          nativeTargets input draws, data) ∈ Hosted.hostInputLanguage native
        (membersAt (zicclsmContracts geometry view) (zicclsmIds geometry.ports) preceding input
          draws))
      post
      (errors (drawErrors (zicclsmContracts geometry view) (zicclsmIds geometry.ports))
        (errors (q := OracleProtocolSpec.done)
          (Hosted.hostRbrError shape (claimShapes preceding ++
            portShapes (zicclsmContracts geometry view) (zicclsmIds geometry.ports)))
          (fun _ => 0))) :=
  portProtocol_checked_lawful _ _ native preceding nativeTargets input data
    (zicclsm_batchLawful geometry view input preceding.length data) agree finish

end Host

end BinaryJoltQed.Piop.Reduce.Ports.General
