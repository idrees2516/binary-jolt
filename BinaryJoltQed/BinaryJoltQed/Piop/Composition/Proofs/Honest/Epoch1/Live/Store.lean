import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Live.Exchange

/-!
# The honest store continuation with active crossing records

After the memory read, the joint host checks one member per occupied crossing family.
A member checks the link weights and counts, the one-hot pointer cells and the port
access claims. The store member also checks the port write claim, which uses the
closing store reply of the exchange. The finish then opens the native cells at the
cycle point.

The idle case built these members from an empty census. Here the members come from
two facts. The registered pointers agree with the committed cycles, which the ready
slot return records. The physical rows decode to the committed tables, which is
`decode`.

## Main results

* `decode`: the physical crossing rows of committed sheets decode to their tables.
* `fromReports`: the host members and the finish accept for every memory report.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.LiveStore

open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open CrossingRegistration
open UnreservedVerifier (Route)
open Reduce.Ports (vertexIndex)
open Reduce.Ports.Epoch1 (Geometry placedSheets placedRows placedIndicator placedIndicator_bit)
open private Commitment.Reader.liveReads from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Commitment
open private IdleMembers.digit_mem from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers

/-- The decoder and the physical store row read the same 128 increment cells. -/
private theorem delta (frame : Spec.Epoch1.PlacedHeader)
    (bits : Reduce.Ports.Epoch1.PlacedBits frame) (f : Reduce.Ports.StraddleFamily)
    (g : Reduce.Ports.Vertex ((Geometry.ofPlaced frame).recordBits f)) :
    (frame.decodeRow (placedSheets frame bits) f (vertexIndex g)).delta =
      if f = .store then some (placedRows frame bits f g).delta else none := by
  by_cases store : f = .store
  · simp only [Spec.Epoch1.PlacedHeader.decodeRow, placedRows, ite_eq_left store]
  · simp only [Spec.Epoch1.PlacedHeader.decodeRow, ite_eq_right store]

variable {s : Shape} (off : s.placement.integer = none) (i : Instance s) (route : Route)
    (xs : Selections i.frame) (out : ResumeCycles.Result off i route xs) (d : (Bundle s).Data)

/-- **The physical crossing rows decode to the committed tables.** Take an occupied
family and a booked rank. The indicator and increment cells of that rank decode to its
row. An active rank decodes to its crossing record, and a padding rank is unused.

In Lean, `CrossingWeight.Decode` asks `RanksDecode` of the placed rows of each occupied
family against the table rows of the cycle source. The fixed route does not enter it.

The premise `committed` supplies the placement of each record at its rank and the blank
rows above the active count.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream` -/
theorem decode (committed : Committed i d) :
    CrossingWeight.Decode (ResumeCycles.plan off i route xs).source d.2 := by
  obtain ⟨tab, rs, ms, enc, packed, fits, rep, proj, _⟩ := committed.encoding
  let p := ResumeCycles.placement i
  let r := reader i
  have placed : placedSheets i.frame (p.bit d.2) = i.frame.placeRecords tab rs ms :=
    (Original.witness_eq i.frame r.admitted r.time r.ram r.widths d.2).trans packed
  have reads : Commitment.LiveReads p r.program d.2 rs :=
    Commitment.Reader.liveReads (B := Original.bundle i.frame) r id d.2
      committed.execution enc fits rep proj
  intro f _ g
  by_cases live : vertexIndex g < (Geometry.ofPlaced p.frame).live f
  · rw [ite_eq_left live]
    have stored : vertexIndex g < i.frame.ranks f :=
      lt_of_lt_of_le live (i.frame.census_live_le_ranks f)
    obtain ⟨⟨h, j⟩, tile⟩ := Option.isSome_iff_exists.mp
      (((i.frame.census f).unrank_isSome_iff (vertexIndex g)).mpr live)
    obtain ⟨x, _, _, _, row, time, ram, _⟩ := reads.rank f _ h j tile
    change Reduce.Ports.Epoch1.RowDecodes (placedRows i.frame (p.bit d.2) f g)
      ((Placed.table p d.2 f).row (vertexIndex g))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [row]
      exact time.trans_eq (congrArg (2 ^ ·) r.time.symm)
    · rw [row]
      exact ram.trans_eq (congrArg (2 ^ ·) r.ram.symm)
    · rw [reads.rows]
      funext c
      change i.frame.readRecord (placedSheets i.frame (p.bit d.2))
        (.crossing (.cycle f (vertexIndex g) (placedIndicator i.frame.logT c))) = _
      rw [placed, i.frame.readPlaced tab rs ms _
        (i.frame.mem_cycle stored (IdleMembers.digit_mem i.frame.logT c))]
      exact placedIndicator_bit i.frame.logT (i.frame.honestRow f rs (vertexIndex g)).cycle c
    · rw [reads.rows]
      funext c
      change i.frame.readRecord (placedSheets i.frame (p.bit d.2))
        (.crossing (.base f (vertexIndex g) (placedIndicator i.frame.logKRam c))) = _
      rw [placed, i.frame.readPlaced tab rs ms _
        (i.frame.mem_base stored (IdleMembers.digit_mem i.frame.logKRam c))]
      exact placedIndicator_bit i.frame.logKRam (i.frame.honestRow f rs (vertexIndex g)).baseWord c
    · exact delta i.frame (p.bit d.2) f g
  · rw [ite_eq_right live]
    exact IdleMembers.inactive i.frame (p.bit d.2) tab rs ms placed f (fits.2 f) g
      (Nat.le_of_not_lt live)

/-- **Honest store continuation.** On every supported cycle return of a ready slot
return, the joint host members and the finish accept for every memory report. This
includes the port write member of an active crossing store.

In Lean, `CycleReturns.FromReports` quantifies over the memory reports `m` of the read
and value batches. `HostFinish.complete` reduces it to the host members, which
`IdleMembers.of_reports` builds from the pointer and decoding facts.

The premise `committed` supplies the honest execution. The premise `ready` supplies the
registered pointer agreement `CrossingWeight.Route`. The premise `replies` says that the
store sample, when present, carries the honest message.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream` -/
theorem fromReports (committed : Committed i d) (ready : SlotPrefix.Ready off i route d xs out)
    (replies : ExchangeSupport.Replies (ResumeCycles.placement i) (reader i).program d.2 xs)
    (y : CycleResult (ResumeCycles.plan off i route xs).host
      (ResumeCycles.plan off i route xs).source.links (ResumeCycles.placement i))
    {stmt : (ResumeCycles.plan off i route xs).host.Statement}
    {tr : OracleTranscript (ResumeCycles.plan off i route xs).source.checkedSpec}
    (returned : CycleReturns.Returned (ResumeCycles.plan off i route xs) stmt d.2 tr y) :
    CycleReturns.FromReports off i route xs d.2 y := by
  have members : ∀ m, ValueSupport.Reports (ResumeCycles.plan off i route xs).source y d.2 m →
      JointHostSupport.Members (ResumeCycles.plan off i route xs).source y m d.2 :=
    fun m memory => IdleMembers.of_reports (ResumeCycles.plan off i route xs) y d.2 m
      ready.pointers (decode off i route xs d committed) returned memory
  obtain ⟨_, _, _, _, _, fields, _⟩ := returned
  obtain ⟨_, _, _, _, _, _, _, claims, _, keys, _⟩ := fields
  refine HostFinish.complete off i route xs y d committed ?_ ?_ ?_ members
  · rw [y.same]
    exact claims.1
  · exact congrArg (fun z => z.cells) keys
  · intro x selected
    exact (replies.2.1 x (by rw [selected]; exact List.mem_singleton_self _)).1

end BinaryJoltQed.Piop.Composition.Epoch1.LiveStore
