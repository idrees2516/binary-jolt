import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.ReductionRows
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.TableShapes
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.PlacedContext
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.OneSheet

/-!
# The cycle reduction at the placement's widths of an admitted statement

The cycle reduction's round degree is fixed by the chunk widths it reads, and the ledger prices
its rounds at the degree of the shape's placement widths (`Shape.ledgerBase`). Rust's reduction
reads the placement's layout too: every placement step stores the layout it selects in
`CheckedInputs`, and `from_upstream` reads it there. So at the admitted context
`Instance.placedContext` the reduction is priced by the ledger with no width premise.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`

The placement's widths pass the layout facts that the context needs when the placement keeps the
native layout of `check_layout`. Rust keeps it when no record placement replaces it:
`FamilyDescriptor::with_retained_layout` clones the native layout when no retained, straddle or
Keccak family is live
(`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`), and the M
placement runs only under M without Xbigint
(`crates/binary-jolt-verifier/src/statement/integer.rs:59`). Otherwise the retained search
(`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:741`) or the M placement
(`crates/binary-jolt-verifier/src/statement/integer.rs:67`) may select other chunk counts. The
placement's widths still pass the layout facts for every admitted header whose M and Xbigint
placement keeps its base layout or takes a chunk-count candidate
(`Shape.HeaderAdmitted.placementLayoutFacts`).

## Main definitions

* `PlacementKeepsNativeLayout`: the shape's placement widths are the native layout.

## Main results

* `Shape.HeaderAdmitted.keepsNativeLayout`: an admitted header with no record placement keeps
  the native layout.
* `reductionHostRowsPriced_placed`, `reductionHostRowsPriced_of_nativeLayout`: the host batch's
  draws cost at most their rows.
* `Schedule.HostBatches.reduceCycles_spanCheckedAt_placed`,
  `Schedule.HostBatches.reduceCycles_spanCheckedAt_of_nativeLayout`: the host's stage
  `reduce.cycles` is certified at its joint draw.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape LedgerInputs Instance CommittedOracle PlacementLayoutFacts
  ProgramAtFrame)
open BinaryJoltQed.Full (InstructionSet)
open Ledger.Full (FullShape)
open Reduce.Cycles (TableView BatchShape reduceCyclesProtocolSpec ConfiguredInput CyclesOutput
  inputLanguage outputLanguage)

/-- **The shape's placement keeps the native layout**: its chunk widths are those that
`check_layout` builds from the shape's two exponents.

It is a fact about the placement selection, not about admission. It holds when no record
placement replaces the native layout: no retained, straddle or Keccak family and no M or Xbigint
(`Shape.HeaderAdmitted.keepsNativeLayout`). There `Mirrors.placeEmpty` takes
`NativeLayout.default`, which has the widths of `layoutOf`. It fails in general: the retained
search and the M placement may select other chunk counts.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
def PlacementKeepsNativeLayout (s : Shape) : Prop :=
  Verifier.layoutOf s.logKBytecode s.logKRam.toNat = some s.core.widths

/-- **The placement keeps the native layout when it takes the default chunk counts**:
`NativeLayout.default` has the widths that `layoutOf` returns
(`NativeLayout.layoutOf_of_default`). -/
theorem placementKeepsNativeLayout_of_default {s : Shape}
    (chosen : _root_.BinaryJoltQed.Full.NativeLayout.default s.logKBytecode s.logKRam.toNat =
      some s.placement.native) : PlacementKeepsNativeLayout s :=
  _root_.BinaryJoltQed.Full.NativeLayout.layoutOf_of_default chosen

/-- **An admitted header with no record placement keeps the native layout.** When no retained,
straddle or Keccak family is reserved and the configuration has neither M nor Xbigint, Rust's
placement is `with_retained_layout`'s clone of the native layout, so its widths are those of
`check_layout`. With M or Xbigint, or with a retained family, the M placement, the Xbigint
placement or the retained search may select other chunk counts, and this statement says
nothing.
`crates/binary-jolt-verifier/src/statement.rs:387-397` (the retained families),
`crates/binary-jolt-verifier/src/statement.rs:401-402` (`FamilyDescriptor::with_retained_layout`),
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem Shape.HeaderAdmitted.keepsNativeLayout {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    {s : Shape} (admitted : s.HeaderAdmitted mirrors)
    (noRetained : _root_.BinaryJoltQed.Full.Epoch1.retained s.records.reserved = false)
    (noM : s.configuration.m = false) (noXbigint : s.configuration.xbigint = false) :
    PlacementKeepsNativeLayout s := by
  have chosen := admitted.placementChosen
  unfold _root_.BinaryJoltQed.Full.Epoch1.Mirrors.choosePlacement
    _root_.BinaryJoltQed.Full.Epoch1.Mirrors.placeRetained at chosen
  simp only [noRetained, noM, noXbigint, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at chosen
  obtain ⟨_, _, base, placed, rfl⟩ := chosen
  exact placementKeepsNativeLayout_of_default
    (_root_.BinaryJoltQed.Full.Epoch1.Mirrors.placeEmpty_native placed)

variable {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape} (x : Instance I oracle s)
  (program : Verifier.TrustedProgram) (at_ : ProgramAtFrame x.frame program)
  (commitment : ByteArray)

/-- **The host batch's draws cost at most their ledger rows** at the placed context of a full
statement. The context's widths are the ledger's, so its round degree is the ledger's. This is
`reductionHostRowsPriced` with its degree premise discharged.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem reductionHostRowsPriced_placed (placed : PlacementLayoutFacts s) {B : OracleBundle}
    (view : TableView (x.placedContext program at_ placed commitment) B)
    (shape : BatchShape (x.placedContext program at_ placed commitment)) (inputs : LedgerInputs) :
    ReductionHostRowsPriced view shape (s.ledgerShape inputs) :=
  reductionHostRowsPriced view shape _ le_rfl

/-- **The host batch's draws cost at most their ledger rows** when the placement keeps the
native layout: `reductionHostRowsPriced_placed` with the layout facts of `check_layout`. -/
theorem reductionHostRowsPriced_of_nativeLayout (keeps : PlacementKeepsNativeLayout s)
    {B : OracleBundle}
    (view : TableView (x.placedContext program at_ (x.placementLayoutFacts_of_keeps keeps)
      commitment) B)
    (shape : BatchShape (x.placedContext program at_ (x.placementLayoutFacts_of_keeps keeps)
      commitment)) (inputs : LedgerInputs) :
    ReductionHostRowsPriced view shape (s.ledgerShape inputs) :=
  reductionHostRowsPriced_placed x program at_ commitment _ view shape inputs

namespace Schedule

variable {σ J : Type} {B : OracleBundle}

/-- **The host's stage `reduce.cycles` is certified at its joint draw** when it runs the cycle
reduction (`runs`) at the placed context of a full statement. The context has the shape's trace
exponent and placement widths (`Instance.placedContext_logT`), so this is
`HostBatches.reduceCycles_spanCheckedAt_of_widths` at the shape's ledger with no width or trace
premise.
`crates/binary-jolt-verifier/src/verifier/openings.rs:119` (`reduce::verify_stream`) -/
theorem HostBatches.reduceCycles_spanCheckedAt_placed (placed : PlacementLayoutFacts s)
    (view : TableView (x.placedContext program at_ placed commitment) B)
    (shape : BatchShape (x.placedContext program at_ placed commitment)) (inputs : LedgerInputs)
    (host : HostBatches J B σ) (inputOf : J → σ → ConfiguredInput view shape)
    (merge : σ → CyclesOutput view shape → σ) (i : J) (d : B.Data) {pre post : σ → Prop}
    (runs : ReductionBatchRuns host view shape inputOf merge)
    (start : ∀ y, (inputOf i y, d) ∈ inputLanguage view shape → pre y)
    (finish : ∀ y z, post (merge y z) → (z, d) ∈ outputLanguage view shape) :
    (host.step .reduceCycles).SpanCheckedAt (s.ledgerShape inputs).reductionEvents
      [⟨reduceCyclesProtocolSpec view shape,
        jointSpan (1 + (reductionFamilyCounts (s.ledgerShape inputs)).countP (· ≠ 0)) _ _⟩]
      i d pre post :=
  HostBatches.reduceCycles_spanCheckedAt_of_widths view shape _ host inputOf merge i d
    (x.placedContext_logT program at_ placed commitment) rfl runs start finish

/-- **The host's stage `reduce.cycles` is certified at its joint draw** when the placement keeps
the native layout: `HostBatches.reduceCycles_spanCheckedAt_placed` with the layout facts of
`check_layout`.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem HostBatches.reduceCycles_spanCheckedAt_of_nativeLayout
    (keeps : PlacementKeepsNativeLayout s)
    (view : TableView (x.placedContext program at_ (x.placementLayoutFacts_of_keeps keeps)
      commitment) B)
    (shape : BatchShape (x.placedContext program at_ (x.placementLayoutFacts_of_keeps keeps)
      commitment)) (inputs : LedgerInputs)
    (host : HostBatches J B σ) (inputOf : J → σ → ConfiguredInput view shape)
    (merge : σ → CyclesOutput view shape → σ) (i : J) (d : B.Data) {pre post : σ → Prop}
    (runs : ReductionBatchRuns host view shape inputOf merge)
    (start : ∀ y, (inputOf i y, d) ∈ inputLanguage view shape → pre y)
    (finish : ∀ y z, post (merge y z) → (z, d) ∈ outputLanguage view shape) :
    (host.step .reduceCycles).SpanCheckedAt (s.ledgerShape inputs).reductionEvents
      [⟨reduceCyclesProtocolSpec view shape,
        jointSpan (1 + (reductionFamilyCounts (s.ledgerShape inputs)).countP (· ≠ 0)) _ _⟩]
      i d pre post :=
  HostBatches.reduceCycles_spanCheckedAt_placed x program at_ commitment _ view shape inputs host
    inputOf merge i d runs start finish

end Schedule

end BinaryJoltQed.Piop.Composition.Full
