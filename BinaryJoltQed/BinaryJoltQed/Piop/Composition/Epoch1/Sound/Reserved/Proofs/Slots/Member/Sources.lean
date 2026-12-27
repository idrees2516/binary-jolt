import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReaderHost
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.TerminalKeys
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# Sources of the reserved join

The native cycle opening uses the history of the placed rows. Prepared M
sources never inspect the RAM word. They read the other cells at the six
low slot coordinates. A crossing consumes the old destination register and,
for a load, its increment at those same coordinates.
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

/-- The placed trace equals the bridge trace on every datum. The layout places the original
trace in sheet zero. The field conversion of each committed Boolean cell has a unique Boolean
preimage. -/
theorem trace_eq (p : Placement (committedTable b)) (d : B.Data) :
    Placed.trace p d = b.trace d := by
  funext cycle column
  simp only [Placed.trace, Placement.witness, Placement.bit, Placement.field, committedTable,
    Nat.zero_mul, Nat.zero_add]
  let x := b.trace d cycle column
  change decide ((if x then (1 : F128) else 0) = 1) = x
  cases x <;> simp

/-- The two occupancy flags determine the offsets into the expanded list. -/
private theorem extract {adv l s l' s' : Bool} (present : adv = true)
    (hl : l' = l) (hs : s' = s) (op : CycleValues adv l s) :
    GatherSources.ofExpanded l' s' op.expanded =
      ⟨op.base.rs1, op.base.rs2, op.base.rdPre, op.base.imm, op.advice present,
        op.base.ramRead, op.base.branch, op.base.shouldBranch⟩ := by
  subst adv
  subst l'
  subst s'
  exact (AdapterProofs.cycle_opening_order l s op).2

/-- Evaluate the native source tables with the bridge's own RAM word.
A scalar source has constant interpolation in the word-bit variables. -/
private theorem original (b : BridgeView B) (input : Input b.admitted)
    (point : Fin b.logT → F128) (d : B.Data) :
    NativeValuesAgree b d (slice input.slotPoint 0 6) point
      (routerValues b.bytecode b.trace b.straddles input b.straddleLoad true
        b.straddleStore point d).expanded := by
  refine ⟨routerValues b.bytecode b.trace b.straddles input b.straddleLoad true
    b.straddleStore point d, rfl, ?_⟩
  have bits (t : Fin (2 ^ wordBits) → Fin (2 ^ b.logT) → F128) :
      atBitPoint (slice input.slotPoint 0 6) t =
        fun j => mleAt (slice input.slotPoint 0 6) (fun i => t i j) :=
    funext fun j => bridge_mle _ (fun i => t i j)
  simp only [bridge_mle, bits, BridgeView.nativeSource, extend_constant]
  rfl

include front in
/-- Compare the source evaluations before expanding either opening list. -/
private theorem replace_ram (pointer : ℕ → ℕ) (cov : Coverage b)
    (op : CycleValues true b.straddleLoad b.straddleStore) (ram : F128)
    (native : List F128) (d : B.Data) (x : Fin wordBits → F128) (point : Fin b.logT → F128)
    (changed : GatherSources.ofExpanded b.straddleLoad b.straddleStore native =
      ({op with base := {op.base with ramRead := ram}} :
        CycleValues true b.straddleLoad b.straddleStore).sources)
    (orig : NativeValuesAgree b d x point op.expanded) :
    let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
    (mProvider b weights cov.gatherValues pointer).SourcesAgree d x point native := by
  intro weights term
  refine Eq.trans ?_ (mProvider_sourcesAgree b weights cov.gatherValues pointer d
    x point op.expanded orig term)
  dsimp only [mProvider]
  split
  · rename_i h
    rw [changed, (AdapterProofs.cycle_opening_order _ _ op).2]
    exact (FrontPacking.preparedSource b front.sources ⟨term.val, h⟩).2.2.2 op ram _ _
  · rfl

include front fit in
/-- Changing the RAM read to include the effects of the placed stores
leaves every registered M term unchanged. The statement allows any replacement RAM read `ram`,
including a corrected opening. -/
theorem integer_sources (pointer : ℕ → ℕ) (cov : Coverage b) (input : Input b.admitted)
    (point : Fin b.logT → F128) (d : B.Data) (ram : F128) :
    let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
    (mProvider b weights cov.gatherValues pointer).SourcesAgree d (slice input.slotPoint 0 6)
      point ({(IntegerHost.opening b p input point d).cells with
        base := {(IntegerHost.opening b p input point d).cells.base with ramRead := ram}}).expanded := by
  intro weights
  let op := routerValues b.bytecode b.trace b.straddles input b.straddleLoad true
    b.straddleStore point d
  let actual := {(IntegerHost.opening b p input point d).cells with
    base := {(IntegerHost.opening b p input point d).cells.base with ramRead := ram}}
  have present : (families p.frame).advice = true := by
    simp [families, cycleFamilies, Join.Families.advice, front.selected]
  have changed : GatherSources.ofExpanded b.straddleLoad b.straddleStore actual.expanded =
      ({op with base := {op.base with ramRead := actual.base.ramRead}} :
        CycleValues true b.straddleLoad b.straddleStore).sources :=
    (extract present fit.load fit.store actual).trans (by
      simp only [CycleValues.sources]
      congr 1)
  exact replace_ram front pointer cov op actual.base.ramRead actual.expanded d
    (slice input.slotPoint 0 6) point changed (original b input point d)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberSources
