import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Obligations
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.BudgetSlots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.SheetExtraction
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.VerifierAttachment
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Soundness obligations of the epoch-1 verifier with an M reservation

When the placement reserves M ranks, the verifier reads the sheets with the BitZ front and the
reserved reader of `CommonSchedule`. Extraction needs one fact about this reader. If the sheets
break `SheetExtraction.identitiesRelation`, the reader rejects except after a bad challenge.
The probability of each bad challenge is at most its row of the compressed ledger.

The integer clause of the relation asks for one bridge reading of the sheets. Several batches
of the reader test parts of that reading. This module states one certificate per batch, each
on the whole reserved wire and at the same price. A certificate's initial test is the part of
the integer clause that the batch tests, for every reading that agrees with the reader.

## Main definitions

* `reservedRate` prices each challenge of the reserved wire by its row of `reservedNodes s`.
* `IntegerReading` is a bridge reading of the sheets with the structural equations of the
  integer clause. `ReservedClause` is that clause.
* `ReaderReading` is a reading on the reader's bridge, at its layout, sparse shape and advice
  words.
* `ArithmeticBlock`, `SparseBlock`, `PointerBlock`, `ParityBlock` and `MembershipBlock` are the
  certificates for the five tested parts of the integer clause.
* `NativeBlock` is the certificate for the remaining identities, given the integer clause.
* `ReservedIdentities` is the certificate for the whole relation.

## The order of the blocks

A block may assume the conclusions of earlier blocks. Its tree then only has to reject sheets
on which those conclusions hold and its own test fails. The blocks fall into five tiers.

* Tier 0 has no premises: `PointerBlock`, `ParityBlock`, and the reduction and bytecode blocks
  of `ReservedNative`. The reduction block concludes `Obligations.ChunksHold`.
* Tier 1 assumes `Obligations.ChunksHold`: `MembershipBlock` and the outer block of
  `ReservedNative`.
* Tier 2 assumes the one-hot chunks, the pointer digits and class membership: `SparseBlock`
  and `ArithmeticBlock`. Tiers 0 to 2 give the integer clause.
* Tier 3 is the slot and cycle block of `ReservedNative`. It assumes the integer clause, zero
  lane residuals, the one-hot chunks and the bytecode conclusions.
* Tier 4 is the memory block of `ReservedNative`. It assumes every earlier conclusion and the
  lane rows. `Obligations.lanesHold_of_residual` derives the lane rows from the residuals, the
  chunks, the bytecode conclusions and the slot result. Tiers 3 and 4 give `NativeBlock`.

Every premise of a block is the conclusion of a lower tier, or follows from such conclusions.
The order therefore has no cycle.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open scoped ENNReal
open Interactive Interaction Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Spec (IntegerPlacement pointerIndicators)
open Commitment (Bundle)
open CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots (Checked Errors)
open Integer (IntegerEquationsHold)
open Integer.Bridge (ArithmeticWitness BridgeView ParityCoverage RecordSpan)
open Integer.Records (MOpcode PrologueInput mLayout_residualBounded)
open Protocol.Layout (balancedWidths)
open SheetExtraction (selectedRows)
open UnreservedVerifier (Route)
local notation "identitiesRelation" => SheetExtraction.identitiesRelation

variable {s : Shape}

/-- **The M reservation of the placement.** The premise `on` states that the placement reserves
M ranks. It makes the optional reservation present. -/
def reservation (on : s.placement.integer ≠ none) : IntegerPlacement :=
  s.placement.integer.get (Option.isSome_iff_ne_none.mpr on)

/-- **The price of each challenge of the reserved wire.** The challenge has the error of its row
in `reservedNodes s`. This list is the compressed ledger with an integer reservation, and
`binaryJoltNodeError` reads it on this branch.

Read the definition as the lookup `PathBudget.atNode` by position along
`CommonSchedule.reservedSpec`, with its uniform draws. The premise `on` selects the reserved
branch, where this wire is defined. `PathBound.reserved_fits` gives each charged challenge a row.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def reservedRate (on : s.placement.integer ≠ none) : Errors (CommonSchedule.reservedSpec s on) :=
  PathBudget.atNode (CommonSchedule.reservedUniform s on).uniform (reservedNodes s)

/-- **The packed pointer rectangles of the M reservation.** The reservation splits the record
ranks into aligned spans. Each span is placed in one of the last rectangles of the placement.

Read `ws` as the balanced digit widths of a cycle pointer. `spans` are the rank spans of the
reservation. `rects` are the last rectangles of the placement, one per span.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordSpan` -/
def pointerSpans (i : Instance s) (m : IntegerPlacement) : List RecordSpan :=
  let ws := balancedWidths i.frame.logT m.pointerChunks
  let spans := Integer.Records.recordSpans m.ranks (pointerIndicators ws).flatten.length
  let rects := i.frame.placement.rects.drop (i.frame.placement.rects.length - spans.length)
  (spans.zip rects).map fun (span, r) =>
    ⟨span.first, span.logRecords, span.offset, span.logWidth, r.row, r.column, r.logColumns⟩

/-- **A bridge reading of the sheets.** A reading fixes a datum of the bridge's oracles and an
arithmetic witness on it. The bridge must have the dimensions, program and pointer layout of the
instance. Its pointer cells must be the original sheet cells. Its record census must be the
header's census.

Read `v` as the bridge view over the oracle bundle `O` and `m` as the M reservation. Each field
after `witness` is one structural equation of the integer clause of
`SheetExtraction.identitiesRelation`. None of them depends on a challenge.
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare` -/
structure IntegerReading (i : Instance s) (sheets : s.Sheets) (m : IntegerPlacement)
    {O : OracleBundle} (v : BridgeView O) where
  /-- The datum of the bridge's oracles. -/
  data : O.Data
  /-- The arithmetic witness on the bridge. -/
  witness : ArithmeticWitness v
  /-- The bridge has the trace length of the instance. -/
  logT : v.logT = i.frame.logT
  /-- The bridge has the chunk widths of the instance. -/
  widths : v.admitted.widths = i.frame.widths
  /-- The bridge has the configuration of the registration. -/
  configuration : v.bytecode.configuration = i.frame.registration.configuration
  /-- The bridge reads the public program rows of the instance. -/
  rows : HEq v.bytecode.pub (selectedRows i)
  /-- The pointer table has the sheet count of the placement. -/
  sheetsLog : v.pointer.committedSheetsLog = i.frame.placement.logSheets
  /-- Every pointer cell is the original cell of the sheets. -/
  cells : ∀ j c, v.pointer.cell data j c = Original.cell i.frame sheets j.val c.val
  /-- The record census is the header's census. -/
  counts : v.registration.placement.counts =
    fun op => i.frame.header.integerCount (MOpcode.index op)
  /-- The arithmetic layout has the reserved capacities. -/
  capacities : ∀ op,
    witness.layout.capacities op = i.frame.placement.integerCapacity (MOpcode.index op)
  /-- The pointer table has the ranks of the reservation. -/
  ranks : v.registration.placement.ranks = m.ranks
  /-- The pointer digits have the balanced widths of the reservation. -/
  digits : List.ofFn v.pointer.width = balancedWidths i.frame.logT m.pointerChunks
  /-- The pointer table reads the packed rectangles of the reservation. -/
  spans : v.pointer.spans = pointerSpans i m

namespace IntegerReading

variable {i : Instance s} {sheets : s.Sheets} {m : IntegerPlacement} {O : OracleBundle}
  {v : BridgeView O} (r : IntegerReading i sheets m v)

/-- **The integer equations hold on the reading.** The records of the reading satisfy every
equation of the M layout. The BitZ front tests these equations.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def Arithmetic : Prop :=
  IntegerEquationsHold (r.witness.layout.toIntegerSystem
      (mLayout_residualBounded _ r.witness.admitted))
    (r.witness.layout.logicalVector (r.witness.live r.data))

/-- **The sparse relations hold on the reading.** Some prologue input makes the record checks,
the decoder projections and the auxiliary sums hold. The sparse prologue tests these relations.

The input is existential because its claimed values are the honest projections. Only the
record checks and the shape constrain it.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
def Sparse : Prop :=
  ∃ input : PrologueInput r.witness.sparse,
    r.witness.sparse.SparseRelationsHold input (r.witness.sources r.data)

/-- **The pointer digits are one-hot.** Each digit of each record selects exactly one value. A
record at or past `v.live` selects zero. The pointer certificate tests this.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare` -/
def Pointers : Prop :=
  v.pointer.OneHot v.live r.data

/-- **The advice coverage holds.** At each cycle the parity of the records below `v.live` that
point there is the Advice flag. The advice coverage check tests this.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def Parity : Prop :=
  ParityCoverage v r.data

/-- **Class membership holds.** For each record below `v.live`, the virtual Advice bit is one.
The packed virtual immediate is the record's class code. Coverage registration tests these
equations.

The equations name virtual sources, which read the trace through the record's pointer. They fix
the opcode of the fetched row only once the pointer and bytecode digits select single rows.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
def Membership : Prop :=
  Integer.Bridge.MembershipHolds v r.data

end IntegerReading

/-- **The integer clause of the relation.** This is the `some m` branch of the last conjunct of
`SheetExtraction.identitiesRelation`, with the same text.

Read it as follows. Some bridge reading of the sheets has the structural equations of
`IntegerReading`. Its records satisfy the integer equations and the sparse relations. Its
pointer digits are one-hot, and advice coverage and class membership hold.
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare` -/
def ReservedClause (i : Instance s) (sheets : s.Sheets) (m : IntegerPlacement) : Prop :=
  let f := i.frame
  let P := selectedRows i
  ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data)
      (witness : ArithmeticWitness v) (input : PrologueInput witness.sparse),
    v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
    v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
    v.pointer.committedSheetsLog = f.placement.logSheets ∧
    (∀ j c, v.pointer.cell d j c = Original.cell f sheets j.val c.val) ∧
    v.registration.placement.counts = (fun op => f.header.integerCount (MOpcode.index op)) ∧
    (∀ op, witness.layout.capacities op = f.placement.integerCapacity (MOpcode.index op)) ∧
    IntegerEquationsHold (witness.layout.toIntegerSystem
      (mLayout_residualBounded _ witness.admitted))
      (witness.layout.logicalVector (witness.live d)) ∧
    witness.sparse.SparseRelationsHold input (witness.sources d) ∧
    v.registration.placement.ranks = m.ranks ∧
    List.ofFn v.pointer.width = balancedWidths f.logT m.pointerChunks ∧
    v.pointer.OneHot v.live d ∧ ParityCoverage v d ∧ Integer.Bridge.MembershipHolds v d ∧
    let ws := balancedWidths f.logT m.pointerChunks
    let spans := Integer.Records.recordSpans m.ranks (pointerIndicators ws).flatten.length
    let rects := f.placement.rects.drop (f.placement.rects.length - spans.length)
    v.pointer.spans = (spans.zip rects).map (fun (s, r) =>
      ⟨s.first, s.logRecords, s.offset, s.logWidth, r.row, r.column, r.logColumns⟩)

/-- **The bridge of the reserved reader.** The reader for instance `i` fixes its packed input
before any message. Its host supplies this bridge view.

The packed input reads the lane cursor of the prime phase, which sets the work meter of the
prime sampler, and no record pointer. The bridge therefore does not depend on `π`. The
parameter stays so that the certificates below keep their form.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
def readerBridge (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (i : Instance s)
    (_π : ℕ → ℕ) :
    BridgeView
      (let k := PublicVerifier.input on i cursor; SparseReport.selected k.u k.v k.a).bundle :=
  (PublicVerifier.input on i cursor).host.bridge

/-- **A reading agrees with the reserved reader.** Its datum restricts to the packed sheets. Its
arithmetic witness has the reader's layout and sparse shape. Its advice words are the advice
words of the reader's integer stage on the sheets.

The layout, sparse shape and advice words are fixed because the arithmetic witness of an
`IntegerReading` leaves them free. With them free, the integer equations would not follow from
the reader's checks.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def ReadsReader (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) {i : Instance s} {sheets : s.Sheets}
    (r : IntegerReading i sheets (reservation on) (readerBridge on cursor i π)) : Prop :=
  let k := PublicVerifier.input on i cursor
  let stage := (k.u.front k.v k.a).stage
  (SparseReport.selected k.u k.v k.a).queries.original.f r.data = k.read sheets ∧
    r.witness.layout = k.u.layout.layout ∧
    r.witness.sparse = (k.u.sparse k.a.levels).shape ∧
    ∀ op index, r.witness.advice r.data op index =
      (stage.plan.recordsOf (stage.witness (k.read sheets)) op index).advice

/-- **The readings that agree with the reserved reader.** Each is an `IntegerReading` on the
reader's bridge at the reservation of the placement, with `ReadsReader`. -/
def ReaderReading (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (i : Instance s) (sheets : s.Sheets) : Type :=
  {r : IntegerReading i sheets (reservation on) (readerBridge on cursor i π)
    // ReadsReader on cursor π r}

/-- **A certificate on the reserved wire.** Take any instance and datum. The reserved reader
rejects when `claim` fails on the sheets, except after a bad challenge. A bad challenge
has probability at most its `reservedRate`.

Read `Checked` as a round-by-round soundness tree for one input of the reader. Its initial test
is `claim`, its output test is trivial and its node errors are `reservedRate on`. The policies
`π` and `ρ` are the record pointer and the crossing route of the reader. The lane cursor of the
prime phase sets the work meter of the prime sampler. The node errors do not depend on it.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
def Block (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : Route) (claim : Instance s → s.Sheets → Prop) : Prop :=
  ∀ (i : Instance s) (d : (Bundle s).Data),
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d (claim i d.2) (fun _ _ => True)
      (reservedRate on)

/-- **The BitZ front tests the integer equations.** The reader rejects unless the integer
equations hold on every reading that agrees with it. The premises are the one-hot chunks, the
pointer digits and class membership.

The front tests the packed records of the sheets. The reading reads its records through the
pointers and the trace. The premises make the two agree. One-hot pointer digits select one
cycle per record. One-hot chunks select one position and one bytecode row per cycle. Class
membership fixes the class of the fetched row. The reduction block of `ReservedNative` supplies
the one-hot chunks. `PointerBlock` and `MembershipBlock` supply the other two premises.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def ArithmeticBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets =>
    Obligations.ChunksHold i sheets →
    (∀ r : ReaderReading on cursor π i sheets, r.1.Pointers) →
    (∀ r : ReaderReading on cursor π i sheets, r.1.Membership) →
    ∀ r : ReaderReading on cursor π i sheets, r.1.Arithmetic

/-- **The sparse prologue tests the sparse relations.** The reader rejects unless the sparse
relations hold on every reading that agrees with it. The premises are the one-hot chunks, the
pointer digits and class membership.

The prologue tests the packed records of the sheets. The reading reads its sources through the
pointers and the trace. The premises make the two agree. One-hot pointer digits select one
cycle per record. One-hot chunks select one position and one bytecode row per cycle. Class
membership fixes the class of the fetched row. The reduction block of `ReservedNative` supplies
the one-hot chunks. `PointerBlock` and `MembershipBlock` supply the other two premises.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
def SparseBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets =>
    Obligations.ChunksHold i sheets →
    (∀ r : ReaderReading on cursor π i sheets, r.1.Pointers) →
    (∀ r : ReaderReading on cursor π i sheets, r.1.Membership) →
    ∀ r : ReaderReading on cursor π i sheets, r.1.Sparse

/-- **Record preparation tests the pointer digits.** The reader rejects unless the pointer
digits are one-hot on every reading that agrees with it.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare` -/
def PointerBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets => ∀ r : ReaderReading on cursor π i sheets, r.1.Pointers

/-- **The advice coverage check tests the parity of the records.** The reader rejects unless
advice coverage holds on every reading that agrees with it.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def ParityBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets => ∀ r : ReaderReading on cursor π i sheets, r.1.Parity

/-- **Coverage registration tests class membership.** The reader rejects unless class
membership holds on every reading that agrees with it. The premise is that the chunks are
one-hot.

Registration draws the membership point and combines the Advice and immediate gathers. Later
batches open those gathers against the trace. They read the trace correctly only when the
chunks are one-hot. The reduction block of `ReservedNative` supplies this premise.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
def MembershipBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets =>
    Obligations.ChunksHold i sheets → ∀ r : ReaderReading on cursor π i sheets, r.1.Membership

/-- **The native batches test the other identities.** The reader rejects unless the other
conjuncts of `SheetExtraction.identitiesRelation` hold, whenever the integer clause holds.

Read the initial test as an implication. The integer clause comes from the five integer
certificates. This certificate supplies the outer lanes, slots, cycles, memory, bytecode,
reduction and opening identities on the reserved wire.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def NativeBlock (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ fun i sheets =>
    ReservedClause i sheets (reservation on) → identitiesRelation i sheets

/-- **The reserved reader tests the whole relation.** This is the analogue of
`ExtractionRate.LocalIdentities` for the reserved wire, at `reservedRate`. -/
def ReservedIdentities (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : Route) : Prop :=
  Block on cursor π ρ identitiesRelation

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
