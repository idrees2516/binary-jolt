import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Sources
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReaderHost
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.TerminalKeys
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# Crossing sources of the reserved join

A crossing consumes the old destination register and, for a load, its increment.
Both come from the trace on which the router opening was evaluated.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberSources

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open EvalContext (slice mleAt)
open private IntegerHost.opening IntegerHost.routers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private Native.scalar_term Native.joined_part Native.scalar_only Native.load_cell Native.store_cell from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
open private Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes
open private bridge_mle from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private extend_constant from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p)

/-- A selected crossing obtains its source from the trace on which the
router opening was evaluated, including for a reserved but idle family. The crossing sources
agree even when the RAM read field of the opening is replaced by any field element `ram`. -/
theorem crossing_sources (p : Placement (committedTable b))
    (route : Straddle.Family → ℕ → ℕ) (xs : Selections p.frame) (input : Input b.admitted)
    (point : Fin b.logT → F128) (d : B.Data) (ram : F128) :
    let src := Placed.fixed p b.bytecode route
    (Join.crossingProvider (logT := b.logT) (xs.load.entry src) (xs.store.entry src)).SourcesAgree
      d (slice input.slotPoint 0 6) point ({(IntegerHost.opening b p input point d).cells with
        base := {(IntegerHost.opening b p input point d).cells.base with ramRead := ram}}).expanded := by
  intro src term
  let x := slice input.slotPoint 0 6
  let v := {(IntegerHost.opening b p input point d).cells with
    base := {(IntegerHost.opening b p input point d).cells.base with ramRead := ram}}
  have sourced {f : Straddle.Family} (sel : Selection p.frame f)
      (c : Join.CrossingGather B) (mem : c ∈ sel.entry src) :
      c.source d = src.trace d f.valueSource := by
    rw [← sel.kind src c mem]
    obtain ⟨_, sample, rfl⟩ := Placed.entry_sample sel src (Option.mem_toList.mpr mem)
    rfl
  rcases Native.scalar_term (xs.load.entry src) (xs.store.entry src) d x point v.expanded term with
    ⟨c, mem, source, value⟩ | ⟨c, mem, source, value⟩
  · have present : (families p.frame).load.isSome = true := by
      have same : (xs.load.entry src).map (·.table.logRecords) =
          (families p.frame).load := xs.load.dimension src
      rw [← same, Option.mem_def.mp mem]
      rfl
    rw [value, source, sourced xs.load c mem, Native.load_cell v present]
    have eq := Placed.load_source p b.bytecode route d x point
    rw [trace_eq p d] at eq
    exact eq.symm
  · rw [value, source, sourced xs.store c mem, Native.store_cell v]
    have eq := Placed.store_source p b.bytecode route d x point
    rw [trace_eq p d] at eq
    exact eq.symm

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberSources
