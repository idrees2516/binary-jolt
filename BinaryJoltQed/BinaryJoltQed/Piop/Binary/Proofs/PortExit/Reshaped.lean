import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Continuation
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Points
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.General
import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Host.Composition

/-!
# The port exit with families and earlier claims chosen from the memory output

Rust builds the port batch from the memory segment's output. The points $a_{\rm ram}$ and $r_4$
come from the read output, and $r_5$ from the value output. The binary record claims read the
value output too. So each memory output `a` has its own family contracts `contracts a` and its
own earlier claims `preceding a`. Their shapes do not change with `a`.

A composed protocol needs one round shape. This file fixes a reference family map `ref` and a
list of earlier shapes `earlier`. It rebuilds each contract on the reference's challenge groups
and member shapes (`PortFamilyContract.reshape`). The rebuilt port reduction then has the
reference's protocol spec by definition. Its earlier shapes move to `earlier` along the equation
`claimShapes (preceding a) = earlier` (`portProtocolOn`). The output moves to the reference's
types in the last step of the pair (`bindPairMap`).

## Main results

* `PortFamilyContract.reshape_eq`: the rebuilt contract equals the contract.
* `Checked.bindPairMap_of_keeps`: `bindPair` with its output pair mapped, under the same errors.
* `portProtocolOn_checked`: a certificate of the port reduction at `contracts a` gives one of the
  rebuilt reduction.
* `PortInventory.holds_checked_of_reshaped_ports`: the memory segment and the port reduction built
  for each output check the whole ported exit, at one error schedule.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open Interactive Interaction OracleComp Verifier.Transcript
open Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (PortId)
open Memory.Bytecode.HostComposition (errors)

variable {O : OracleBundle} {S : Type}

/-- **A contract rebuilt on the round shape of another.** It keeps the claims and point length of
`c`. It takes the challenge groups and member shapes of `ref`, which equal those of `c`.

How to read it. The claims read a draw vector of `ref`'s length. They pass it to `c` along the
equal lengths. Why: the port reduction's spec reads only groups and shapes. A contract rebuilt
on `ref` gives `ref`'s spec by definition, not only by an equation. -/
def PortFamilyContract.reshape (c ref : PortFamilyContract O S) (same : c.SameShape ref) :
    PortFamilyContract O S where
  parameterGroups := ref.parameterGroups
  shapes := ref.shapes
  pointBits := c.pointBits
  claims statement slice first :=
    c.claims statement (fun i => slice (Fin.cast (congrArg groupDrawCount same.1) i)) first
  claims_shapes _ _ _ := (c.claims_shapes _ _ _).trans same.2

/-- **The rebuilt contract is the contract.** Its groups and shapes are equal to those of `c`,
and its claims are those of `c`. -/
theorem PortFamilyContract.reshape_eq (c ref : PortFamilyContract O S) (same : c.SameShape ref) :
    c.reshape ref same = c := by
  cases c
  cases ref
  obtain ⟨groups, shapes⟩ := same
  dsimp only at groups shapes
  subst groups shapes
  rfl

/-- **Each family's contract rebuilt on the reference family's round shape.** -/
def reshapedContracts (ref contracts : PortId → PortFamilyContract O S)
    (same : ∀ id, (contracts id).SameShape (ref id)) : PortId → PortFamilyContract O S :=
  fun id => (contracts id).reshape (ref id) (same id)

/-- The rebuilt contracts are the contracts. -/
theorem reshapedContracts_eq (ref contracts : PortId → PortFamilyContract O S)
    (same : ∀ id, (contracts id).SameShape (ref id)) :
    reshapedContracts ref contracts same = contracts :=
  funext fun id => (contracts id).reshape_eq (ref id) (same id)

/-- The rebuilt contracts have the reference's round shape, by definition. -/
theorem reshapedContracts_sameShape (ref contracts : PortId → PortFamilyContract O S)
    (same : ∀ id, (contracts id).SameShape (ref id)) :
    ∀ id, (reshapedContracts ref contracts same id).SameShape (ref id) :=
  fun _ => ⟨rfl, rfl⟩

variable {ids : List PortId} {shape : Hosted.NativeShape} {earlier : List Hosted.MemberShape}

/-- **The errors of the port reduction**: the draw phase's error, then the host's round errors,
then zero for the final check. -/
abbrev portErrors (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
    (shape : Hosted.NativeShape) (preceding : List Hosted.MemberShape) :
    Errors (portProtocolSpec contracts ids shape preceding) :=
  errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
    (Hosted.hostRbrError shape (preceding ++ portShapes contracts ids)) fun _ => 0)

/-- **A port output read on the reference's types.** The packet keeps its values
(`portOutputEquiv`). The host output keeps its value along the equal member shapes. -/
def toReference {ref contracts : PortId → PortFamilyContract O S}
    (same : ∀ id, (contracts id).SameShape (ref id)) {preceding : List (HostedClaim O)}
    (precedingShapes : claimShapes preceding = earlier)
    (out : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids)) :
    PortOutput ref ids × Hosted.HostOutput shape (earlier ++ portShapes ref ids) :=
  (portOutputEquiv same out.1, cast (by rw [precedingShapes, portShapes_eq_of_sameShape same])
    out.2)

/-- **The port reduction on the reference's round shape.** It runs the port reduction of the
rebuilt contracts. Its earlier shapes are moved to `earlier` along `precedingShapes`.

How to read it. The messages and checks are those of `portProtocol` at `contracts` and
`preceding`. Only the types change. The spec is `ref`'s, so the protocol for every memory output
has one round shape. -/
def portProtocolOn (ref : PortId → PortFamilyContract O S) (ids : List PortId)
    (contracts : PortId → PortFamilyContract O S) (same : ∀ id, (contracts id).SameShape (ref id))
    (native : Hosted.NativePart O shape) (preceding : List (HostedClaim O))
    (precedingShapes : claimShapes preceding = earlier)
    (nativeTargets : Fin shape.claimCount → F128) (statement : S) :
    Choreo .oracle (.base O) O Unit Unit
      (PortOutput (reshapedContracts ref contracts same) ids ×
        Hosted.HostOutput shape (earlier ++ portShapes ref ids))
      (portProtocolSpec ref ids shape earlier) := by
  subst precedingShapes
  exact portProtocol (reshapedContracts ref contracts same) ids native preceding nativeTargets
    statement

/-- A certificate moves to equal contracts. -/
private theorem checked_of_contracts_eq {ref c c' : PortId → PortFamilyContract O S}
    (eq : c' = c) (same : ∀ id, (c id).SameShape (ref id))
    (same' : ∀ id, (c' id).SameShape (ref id)) (native : Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S) (data : O.Data) {state : Prop}
    {post : PortOutput ref ids × Hosted.HostOutput shape (claimShapes preceding ++
      portShapes ref ids) → O.Data → Prop}
    (port : Checked (portProtocol c ids native preceding nativeTargets statement) data state
      (fun out e => post (toReference same rfl out) e) (portErrors c ids shape (claimShapes preceding))) :
    Checked (portProtocol c' ids native preceding nativeTargets statement) data state
      (fun out e => post (toReference same' rfl out) e)
      (portErrors c' ids shape (claimShapes preceding)) := by
  subst eq
  exact port

/-- **A certificate of the port reduction gives one of the reduction on the reference's shape.**
The state and the errors carry over. The output test reads the output on the reference's types.

Why each premise is there. `same` and `precedingShapes` say the families and earlier claims have
the reference's shapes. `port` is the certificate at the contracts themselves. -/
theorem portProtocolOn_checked (ref : PortId → PortFamilyContract O S) (ids : List PortId)
    (contracts : PortId → PortFamilyContract O S) (same : ∀ id, (contracts id).SameShape (ref id))
    (native : Hosted.NativePart O shape) (preceding : List (HostedClaim O))
    (precedingShapes : claimShapes preceding = earlier)
    (nativeTargets : Fin shape.claimCount → F128) (statement : S) (data : O.Data) {state : Prop}
    {post : PortOutput ref ids × Hosted.HostOutput shape (earlier ++ portShapes ref ids) →
      O.Data → Prop}
    (port : Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      state (fun out e => post (toReference same precedingShapes out) e)
      (portErrors contracts ids shape (claimShapes preceding))) :
    Checked (portProtocolOn ref ids contracts same native preceding precedingShapes nativeTargets
        statement) data state
      (fun out e => post (portOutputEquiv (reshapedContracts_sameShape ref contracts same) out.1,
        out.2) e)
      (portErrors ref ids shape earlier) := by
  subst precedingShapes
  exact checked_of_contracts_eq (reshapedContracts_eq ref contracts same) same
    (reshapedContracts_sameShape ref contracts same) native preceding nativeTargets statement data
    port

end BinaryJoltQed.Piop.Reduce.Ports.General

namespace BinaryJoltQed.Piop.Router.Slots

open Interactive Interaction OracleComp PFunctor FreeM

variable {O : OracleBundle} {A C : Type} {p q : OracleProtocolSpec}

/-- **Run two steps and return the first output with a map of the second.** It is `bindPair`
whose last step forms `(a, f a b)` in place of `(a, b)`. The second step's output type `B a` may
depend on `a`. The rounds are those of `bindPair`. -/
def bindPairMap (s : Choreo .oracle (.base O) O Unit Unit A p) {B : A → Type}
    (k : (a : A) → Choreo .oracle (.base O) O Unit Unit (B a) q) (f : (a : A) → B a → C) :
    Choreo .oracle (.base O) O Unit Unit (A × C) (PairSpec p q) :=
  s.bind fun a => (k a).bind fun b => Choreo.done (a, f a b) (OracleMap.id O)

/-- **Composing certificates through `bindPairMap`.** It is `Checked.bindPair_of_keeps` with the
second output read through `f a`. The errors are those of `bindPair`. -/
theorem Checked.bindPairMap_of_keeps [Choreo.HasUniformChallenges p]
    [Choreo.HasUniformChallenges q] {s : Choreo .oracle (.base O) O Unit Unit A p} {B : A → Type}
    {k : (a : A) → Choreo .oracle (.base O) O Unit Unit (B a) q} {f : (a : A) → B a → C}
    {data : O.Data} {state : Prop} {mid : A → O.Data → Prop} {post : A → C → O.Data → Prop}
    {err : Errors p} {cost : Errors q}
    (hs : Checked s data state mid err) (hKeeps : ∀ tr, (s.eval data tr).2.2 = data)
    (hk : ∀ a, Checked (k a) data (mid a data) (fun b d => post a (f a b) d) cost) :
    Checked (bindPairMap s k f) data state (fun out d => post out.1 out.2 d)
      (pairErrors err cost) := by
  refine Checked.bind_of_keeps hs hKeeps fun a => ?_
  refine Checked.bind (mid := fun b d => post a (f a b) d) (hk a) fun b d => ?_
  unfold Checked
  exact ⟨.done fun hn h => hn h.2⟩

end BinaryJoltQed.Piop.Router.Slots

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPairMap pairErrors)
open BinaryJoltQed.Piop.Ports (PortId)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General

namespace PortInventory

variable {O : OracleBundle} {S A : Type}
  {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **The memory segment and a port reduction built for each memory output check the whole
ported exit.** For each output `a` the port reduction runs the families `contracts a` and the
earlier claims `preceding a`. They have the shapes of `ref` and `earlier`. So every output gives
one round shape and one error schedule.

How to read it. The second step is `portProtocolOn` at `a`. The output test reads the pair of
`a` and the port output on `ref`'s types.

Why each premise is there. `memory` and `keeps` are the memory segment, as in
`holds_checked_of_continuation`. `same` and `precedingShapes` say the round shape does not move
with `a`. `port` is the port reduction's certificate at `a`, for an output that passes the memory
test. A per-output exit such as `portChecked_of_committed_tables` gives it.

`batch/pipeline.rs::PortBatchInputs::new`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem holds_checked_of_reshaped_ports (link : host.CycleJoin stage)
    (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {s : Choreo .oracle (.base O) O Unit Unit A p} {checkedOut : A → O.Data → Prop}
    {readErr : Errors p}
    (memory : Checked s data (inventory.MemoryHolds claims data) checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    {ids : List PortId} {shape : Hosted.NativeShape} {earlier : List Hosted.MemberShape}
    (ref : PortId → PortFamilyContract O S) (contracts : A → PortId → PortFamilyContract O S)
    (same : ∀ a id, (contracts a id).SameShape (ref id))
    (native : A → Hosted.NativePart O shape) (preceding : A → List (HostedClaim O))
    (precedingShapes : ∀ a, claimShapes (preceding a) = earlier)
    (nativeTargets : A → Fin shape.claimCount → F128) (statement : A → S)
    {portPost : A → PortOutput ref ids × Hosted.HostOutput shape (earlier ++ portShapes ref ids) →
      O.Data → Prop}
    (port : ∀ a, checkedOut a data →
      Checked (portProtocol (contracts a) ids (native a) (preceding a) (nativeTargets a)
        (statement a)) data (inventory.IncrementsHold claims data)
        (fun out e => portPost a (toReference (same a) (precedingShapes a) out) e)
        (portErrors (contracts a) ids shape (claimShapes (preceding a)))) :
    Checked (bindPairMap s
        (fun a => portProtocolOn ref ids (contracts a) (same a) (native a) (preceding a)
          (precedingShapes a) (nativeTargets a) (statement a))
        fun a out => (portOutputEquiv (reshapedContracts_sameShape ref (contracts a) (same a))
          out.1, out.2)) data
      ((link.portedExit inventory sent reported reported_after).Holds claims data)
      (fun out e => checkedOut out.1 data ∧ portPost out.1 out.2 e)
      (pairErrors readErr (portErrors ref ids shape earlier)) := by
  refine Router.Slots.Checked.bindPairMap_of_keeps
    (mid := fun a d => checkedOut a d ∧ inventory.IncrementsHold claims data)
    (post := fun a c e => checkedOut a data ∧ portPost a c e) ?_ keeps fun a => ?_
  · by_cases hIncrements : inventory.IncrementsHold claims data
    · exact memory.weaken (fun h => ⟨h, hIncrements⟩) fun _ _ h => h.1
    · exact Checked.impossible fun _ h => hIncrements h.2
  · by_cases hOut : checkedOut a data
    · exact (portProtocolOn_checked ref ids (contracts a) (same a) (native a) (preceding a)
        (precedingShapes a) (nativeTargets a) (statement a) data (port a hOut)).weaken
        (fun h => ⟨hOut, h⟩) fun _ _ h => h.2
    · exact Checked.impossible fun _ h => hOut h.1

end PortInventory

end BinaryJoltQed.Piop.Binary
