import BinaryJoltQed.Piop.Binary.Proofs.PortChecks
import BinaryJoltQed.Piop.Binary.Proofs.Typed

/-!
# The binary component for the Zbc product

This file specializes the binary component to the carry-less product of Zbc: `CLMUL`, `CLMULH`
and `CLMULR`. Zbc has no write term, so the segment runs with `writes = false`.

* `zbcHolds_of_relation`: on Boolean columns, the component's relation gives the typed
  carry-less relation for every live record.
* `checked_zbcSegment`: if some live record breaks the typed relation, the bytecode batch's
  final claims hold on an accepting run only after a bad draw.
* `zbc_recordDrawCount`: the record draw has $6 + m$ entries plus the mirror draws.
* `zbc_componentError`: the component's error written out.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow)

variable {O : OracleBundle}

namespace BinaryView

variable (view : BinaryView O)

/-- **The component's relation gives the typed Zbc relation.** Suppose the view is a Zbc view,
and its columns at each live record are those of a typed record and its row. If the component's
relation holds, every live record satisfies the carry-less product equation.

How to read it: `records` and `rows` name the typed record and row of each record index. Dead
records are not constrained.

Why each premise is there. `hKind` selects the Zbc roles. `hColumns` says the columns are Boolean
columns of the typed words, which `residual_eq_zero_iff_productHolds` needs.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem zbcHolds_of_relation (hKind : view.kind = .carryless) (digits : DigitPointer O view.logT)
    (data : O.Data) (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
    (hColumns : ∀ record < view.live,
      view.CarrylessColumns data record (records record) (rows record))
    (hRelation : view.Relation digits data) :
    ∀ record < view.live, (records record).ProductHolds (rows record) := fun record hLive =>
  (view.residual_eq_zero_iff_productHolds data record _ _ hKind (hColumns record hLive)).mp
    (hRelation.1 record (lt_of_lt_of_le hLive view.live_le))

/-- **The Zbc record draw has $6 + m$ entries plus the mirror draws**: five source coefficients,
one coverage coefficient, the $m$ coordinates of the record point, and the mirror draws.

Why `writes` is `false`: only Xgf128 draws a write coefficient.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem zbc_recordDrawCount (hKind : view.kind = .carryless) (digits : DigitPointer O view.logT) :
    view.recordDrawCount digits false = 6 + view.logRecords + digits.layout.mirrorDrawCount := by
  simp only [BinaryView.recordDrawCount, hKind, BinaryKind.sources, List.length_cons,
    List.length_nil, Bool.false_eq_true, ite_false]
  omega

end BinaryView

/-- **The binary component's error, written out**: for $2^m$ records and $d$ pointer digits
it is $(6m + 2 + m \max(d + 1, 3))/q$.

How to read it: $6m + 2$ is the five binary draws and $m \max(d + 1, 3)$ the record member's
rounds. The certificate at the cycle point costs nothing here: the cycle join's rounds pay for
it (`configured_certifies_pointer`). No term depends on the product kind, so this is also the
Zbc error. -/
theorem zbc_componentError (logRecords digitCount : ℕ) :
    binaryComponentError logRecords digitCount =
      (6 * logRecords + 2 + logRecords * max (digitCount + 1) 3 : ℚ) /
        Fintype.card F128 := by
  rw [binaryComponentError, binaryError]
  ring

section Segment

variable {view : BinaryView O} (digits : DigitPointer O view.logT)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **Soundness of the Zbc segment.** Suppose the view is a Zbc view whose columns at each live
record are those of a typed record and its row. If some live record breaks the carry-less
product equation, the bytecode batch's final claims hold on an accepting run only after a bad
draw. Those claims are its output claims and the claims it hands to the openings
(`BinaryHost.CycleJoin.CheckedClaims`). The error of each draw is `segmentErrors`.

How to read it: the premises are those of `checked_segment_checkingPorts` with `writes = false`.
`hKind` and `hColumns` turn the component's relation into the typed relation
(`zbcHolds_of_relation`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_zbcSegment (hKind : view.kind = .carryless)
    (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost view (view.recordDrawCount digits false) outerSpec
      (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : host.BytecodeBatch digits false)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < view.live,
      view.CarrylessColumns data record (records record) (rows record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hDecoded : view.PointerDecoded digits)
    (hPre : link.PreSound ports digits data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted) :
    Checked (segment digits false host x) data
      ((∀ record < view.live, (records record).ProductHolds (rows record)) ∧ start)
      (batch.Done (link.CheckedClaims opened))
      (segmentErrors view.logRecords (view.recordDrawCount digits false)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_segment_checkingPorts link ports linkError agree contract linkSound batch hosted opened
    x data start preErr afterErr hOuter hDecoded hPre hRead hHosts).weaken
    (fun h => ⟨view.zbcHolds_of_relation hKind digits data records rows hColumns h.1, h.2⟩)
    fun _ _ h => h

end Segment

end BinaryJoltQed.Piop.Binary
