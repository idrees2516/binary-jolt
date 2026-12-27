import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Correction
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Router
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.CrossingSources

/-!
# The reserved router opening before the key check

For a fixed slot output and datum the projected read may subtract a scalar
multiple of the protected word. Only the source factor of the memory member
changes. The router batch keeps its original wire, including every target.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberCorrection

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Configured.LinkProof (wordCoefficient adjust unchanged_term)
open EvalContext (slice mleAt)
open private Configured.LinkProof.product_initial Configured.LinkProof.adjusted_term from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Correction
open private IntegerHost.factors IntegerHost.routers IntegerHost.opening IntegerHost.member from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private extend_eq extend_constant from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues

variable {B : OracleBundle} {b : BridgeView B} (p : Placement (committedTable b))
    (z : F128) (x : Input b.admitted)

/-- The correction is multilinear in the cycle point once the slot is fixed. -/
private def shift (b : BridgeView B) (z : F128) (x : Input b.admitted)
    (r : Fin b.logT → F128) (d : B.Data) : F128 :=
  z * tableAt b.admitted (Memory.Read.protectedResidual (readConfig b.bytecode) (b.trace d))
    (slice x.slotPoint 0 6) r

/-- The reported old word is the only adjusted native field. -/
private def corrected (r : Fin b.logT → F128) (d : B.Data) :=
  let val := IntegerHost.opening b p x r d
  { val with cells := adjust val.cells (shift b z x r d) }

/-- Subtract the protected word before the source column is extended. -/
private def columns (d : B.Data) : Fin 5 → Fin (2 ^ b.logT) → F128 :=
  let f := IntegerHost.factors b p x 2 d
  let t := cycleFactor b.admitted (Memory.Read.protectedResidual (readConfig b.bytecode) (b.trace d))
    (slice x.slotPoint 0 6)
  fun i => if i = 1 then fun j =>
    f 1 j - wordCoefficient b.bytecode.configuration.zicclsm x.slotPoint * (z * t j)
    else f i

/-- The five factors give the same degree bound and partial evaluations as before. -/
private def memory : CycleMember b.admitted B where
  poly fixed d := Router.Cycles.cycleProduct fixed (columns p z x d)
  degreeOf_le fixed d := cycleProduct_degreeOf_le fixed (columns p z x d)
  partialEvalFirst_poly fixed d := partialEvalFirst_cycleProduct fixed (columns p z x d)

/-- Distribute the fixed coefficient through interpolation of the source factor. -/
private theorem memory_eval (r : Fin b.logT → F128) (d : B.Data) :
    Protocol.eq x.outerCyclePoint r * Configured.routerTerm b.bytecode.configuration.zicclsm
      x.slotPoint (corrected p z x r d).cells 2 =
    ((memory p z x).poly (FixedCycleCoordinates.initial b.admitted) d).eval r := by
  let f := IntegerHost.factors b p x 2 d
  let m := columns p z x d
  let v := (IntegerHost.opening b p x r d).cells
  have diff : mleAt r (m 1) = mleAt r (f 1) -
      wordCoefficient b.bytecode.configuration.zicclsm x.slotPoint * shift b z x r d := by
    have dist (u t : Fin (2 ^ b.logT) → F128) (w : F128) :
        mleAt r (fun i => u i - w * (z * t i)) = mleAt r u - w * (z * mleAt r t) := by
      simp only [mleAt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      apply congrArg (fun a => mleAt r u - a)
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp only [m, columns, ite_true, f, shift, tableAt]
    apply dist
  have eq : mleAt r (f 0) = Protocol.eq x.outerCyclePoint r := extend_eq _ _
  have pos : mleAt r (f 2) = v.base.pos0 := rfl
  have access : mleAt r (f 3) = v.base.accessKind := rfl
  have one : mleAt r (f 4) = 1 := extend_constant _ _
  have same (j : Fin 5) (hj : j ≠ 1) : m j = f j := by simp only [m, columns, hj, ite_false, f]
  change Protocol.eq x.outerCyclePoint r * Configured.routerTerm b.bytecode.configuration.zicclsm
    x.slotPoint (adjust v (shift b z x r d)) 2 =
    (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial b.admitted) m).eval r
  rw [Configured.LinkProof.adjusted_term, mul_sub, Configured.LinkProof.product_initial,
    diff, same 0 (by decide), same 2 (by decide), same 3 (by decide), same 4 (by decide)]
  have orig := MemberRouter.router_product p x r d 2
  change mleAt r (f 0) * mleAt r (f 1) * mleAt r (f 2) * mleAt r (f 3) * mleAt r (f 4) =
    Protocol.eq x.outerCyclePoint r *
      Configured.routerTerm b.bytecode.configuration.zicclsm x.slotPoint v 2 at orig
  rw [← orig, eq, pos, access, one]
  ring

variable (gs : List (Router.Slots.Virtual.RoutedGather B))

/-- Change the interpretation of the memory member and of its opening together. -/
private def batch : NativeBatch b.admitted (cycleOracles b)
    (SlotResult b.admitted p.frame gs) (families p.frame).phase :=
  let input := inputOf b.admitted p.frame gs
  { count := 5
    member := fun l i => if i = 2 then memory p z (input l.statement)
      else IntegerHost.member b p (input l.statement) i
    claim := fun l => (input l.statement).folds
    Opening := NativeCells (families p.frame).advice (families p.frame).load.isSome
      (families p.frame).store.isSome false
    openingAt := fun l => corrected p z (input l.statement)
    terminal := fun l point values index =>
      let slot := input l.statement
      Protocol.eq slot.outerCyclePoint point *
        Configured.routerTerm b.bytecode.configuration.zicclsm slot.slotPoint values.cells index
    Out := LinkedStatement (SlotResult b.admitted p.frame gs) (families p.frame).phase ×
      (Fin b.logT → F128) × NativeCells (families p.frame).advice (families p.frame).load.isSome
        (families p.frame).store.isSome false
    output := fun linked point values => (linked, point, values)
    outputClaims := {q | q.1.2.2 = corrected p z (input q.1.1.statement) q.1.2.1 q.2}
    routers_le := le_rfl
    outputSlotPoint := fun out => (input out.1.statement).slotPoint
    outputCyclePoint := fun out => out.2.1
    outputLinks := fun out => out.1.links }

/-- The four other members do not read the changed cell. -/
private theorem terminal : (batch p z gs).toMemberBatch.TerminalAgrees := by
  intro linked r opening d reported (i : Fin 5)
  let input := inputOf b.admitted p.frame gs linked.statement
  change opening = corrected p z input r d at reported
  subst opening
  change Protocol.eq input.outerCyclePoint r * Configured.routerTerm b.bytecode.configuration.zicclsm
    input.slotPoint (adjust (IntegerHost.opening b p input r d).cells (shift b z input r d)) i =
    ((if i = 2 then memory p z input else IntegerHost.member b p input i).poly
      (FixedCycleCoordinates.initial b.admitted) d).eval r
  split
  · rename_i h
    subst i
    exact memory_eval p z input r d
  · rename_i h
    rw [unchanged_term _ _ _ _ i h, ← MemberRouter.router_product p input r d i]
    exact (Configured.LinkProof.product_initial (a := b.admitted) r (IntegerHost.factors b p input i d)).symm

open private Native.joined_part Native.scalar_only from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement

section Members

variable {a : Admitted} {o : ConfiguredOracles a} (h : JoinHost a o)
    (batch : NativeBatch a o h.Statement h.phase) (wire : batch.Opening = h.native.batch.Opening)

/-- The host `h` with the native batch `batch`, which has the opening type of `h`. -/
def withBatch : JoinHost a o :=
  { h with native := { h.native with batch := batch }, nativeWire := wire.trans h.nativeWire }

/-- The host `withBatch` with other members, openings and output claims. Its verifier
reads none of them. -/
def withMembers
    (member : LinkedStatement h.Statement h.phase → Fin batch.count → CycleMember a o.bundle)
    (opening : LinkedStatement h.Statement h.phase → (Fin a.logT → F128) → o.bundle.Data →
      batch.Opening)
    (claims : Set (batch.Out × o.bundle.Data)) : JoinHost a o :=
  withBatch h { batch with member := member, openingAt := opening, outputClaims := claims } wire

/-- The cycle source `src` read for `withMembers`. Its contract, configuration, families and
layout do not read the replaced fields. -/
def sourceWith {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}
    (src : CycleSource (withBatch h batch wire) p)
    (member : LinkedStatement h.Statement h.phase → Fin batch.count → CycleMember a o.bundle)
    (opening : LinkedStatement h.Statement h.phase → (Fin a.logT → F128) → o.bundle.Data →
      batch.Opening)
    (claims : Set (batch.Out × o.bundle.Data)) :
    CycleSource (withMembers h batch wire member opening claims) p :=
  ⟨src.contract, src.native, src.configuration, src.families, src.layout⟩

end Members

section Host

variable {p}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- The joined host with its native batch replaced by the corrected batch for `z`. The new
batch reads the RAM opening corrected by `z`. The provider registration, the key links and the
slot statement are unchanged. -/
def revised (z : F128) : JoinHost b.admitted (cycleOracles b) :=
  let h := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
  let next := batch p z (CoveredCycles.gathers front pointer route cov xs)
  withMembers h h.native.batch rfl next.member next.openingAt next.outputClaims

/-- The cycle source of the corrected host `revised`. It reuses the contract, configuration,
families and layout of the original integer source. All layout and output equalities refer to
the unchanged wire fields. -/
def source (z : F128) : CycleSource (revised front fit pointer route cov xs z) p :=
  let h := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
  let next := batch p z (CoveredCycles.gathers front pointer route cov xs)
  sourceWith h h.native.batch rfl (CoveredCycles.integer front fit pointer route cov xs).checked
    next.member next.openingAt next.outputClaims

/-- The checked cycle batch of the corrected host agrees with its terminal check. The providers
ignore the changed RAM word: neither M nor the crossing scalar uses the old memory word. -/
theorem revised_terminal (z : F128) :
    let src := source front fit pointer route cov xs z
    (src.checkedBatch.batch.withHosted b.admitted none).TerminalAgrees := by
  intro src
  let gs := CoveredCycles.gathers front pointer route cov xs
  refine src.checkedBatch_terminal (terminal p z gs) ?_
  intro _ linked point opening d reported pair mem
  let input := inputOf b.admitted p.frame gs linked.statement
  change opening = corrected p z input point d at reported
  subst opening
  let sources := Placed.fixed p b.bytecode route
  let reg := register (fromM front pointer cov) sources xs
  obtain ⟨provider, bits⟩ := Native.joined_part (domain := ⟨b.logT⟩)
    (exit := (families p.frame).exitShape) reg linked.statement pair mem
  let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
  change pair.1 ∈ mProvider b weights cov.gatherValues pointer ::
    (Join.crossingScalar (xs.load.entry sources) (xs.store.entry sources)).toList at provider
  rw [bits]
  rcases List.mem_cons.mp provider with first | last
  · rw [first]
    exact MemberSources.integer_sources front fit pointer cov input point d
      (corrected p z input point d).cells.base.ramRead
  · rw [Native.scalar_only _ _ _ last]
    exact MemberSources.crossing_sources p route xs input point d
      (corrected p z input point d).cells.base.ramRead

end Host

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberCorrection
