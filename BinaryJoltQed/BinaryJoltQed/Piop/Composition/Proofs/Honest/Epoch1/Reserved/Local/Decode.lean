import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

/-!
# Decoding the crossing indicators on reserved sheets

The live rank is the public tile's inverse at the given class and index.
The packed row stores the indicators of the corresponding cycle and first
word. Inactive ranks use the blank projection even below capacity.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalDecode

open Interactive Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Spec.Epoch1 (Shape Instance PlacedHeader)
open Commitment (Bundle Committed)
open Reduce.Cycles (TableView)
open Reduce.Ports (StraddleFamily Vertex vertexIndex)
open Reduce.Ports.Epoch1 (Geometry PlacedBits placedIndicator placedIndicator_bit
  placedSheets placedRows RowDecodes RanksDecode)
open private IdleMembers.digit_mem from BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers

/-- Both words lie in RAM at a live rank. The indicator bits read by the
port members are precisely those read by the frame decoder. -/
private theorem live (frame : PlacedHeader) (bits : PlacedBits frame)
    (tab : Fin (2 ^ frame.logT) → Fin 256 → Bool) (rs : List Rv64i.StraddleRecord)
    (ms : List Constraints.Run.MRecord)
    (packed : placedSheets frame bits = frame.placeRecords tab rs ms)
    (rep : Constraints.Run.RecordsRepresentable (2 ^ frame.logT) (2 ^ frame.logKRam) rs ms)
    (f : StraddleFamily)
    (counts : Straddle.CountsMatch f (frame.census f) (Straddle.familyRecords f rs))
    (g : Vertex ((Geometry.ofPlaced frame).recordBits f))
    (low : vertexIndex g < (frame.census f).live) :
    RowDecodes (placedRows frame bits f g)
      ((frame.decodeTable (placedSheets frame bits) f).row (vertexIndex g)) := by
  have stored := low.trans_le (frame.census_live_le_ranks f)
  obtain ⟨⟨flag, j⟩, tile⟩ := Option.isSome_iff_exists.mp
    (((frame.census f).unrank_isSome_iff (vertexIndex g)).mpr low)
  obtain ⟨r, member, decode⟩ := frame.decodeRow_live_record tab rs ms rep f counts tile
  obtain ⟨cycle, base⟩ := rep.1 r (List.mem_filter.mp (List.mem_filter.mp member).1).1
  have row : (frame.decodeTable (placedSheets frame bits) f).row (vertexIndex g) =
      frame.honestRow f rs (vertexIndex g) := by
    rw [packed]
    exact frame.decodeRow_live tab rs ms rep f low
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [packed]
    change (frame.decodeRow (frame.placeRecords tab rs ms) f (vertexIndex g)).cycle < _
    rw [decode]
    exact cycle
  · rw [packed]
    change (frame.decodeRow (frame.placeRecords tab rs ms) f (vertexIndex g)).baseWord + 1 < _
    rw [decode]
    exact base
  · rw [row]
    funext i
    change frame.readRecord (placedSheets frame bits)
      (.crossing (.cycle f (vertexIndex g) (placedIndicator frame.logT i))) = _
    rw [packed, frame.readPlaced tab rs ms _
      (frame.mem_cycle stored (IdleMembers.digit_mem frame.logT i))]
    exact placedIndicator_bit _ _ i
  · rw [row]
    funext i
    change frame.readRecord (placedSheets frame bits)
      (.crossing (.base f (vertexIndex g) (placedIndicator frame.logKRam i))) = _
    rw [packed, frame.readPlaced tab rs ms _
      (frame.mem_base stored (IdleMembers.digit_mem frame.logKRam i))]
    exact placedIndicator_bit _ _ i
  · change (frame.decodeRow (placedSheets frame bits) f (vertexIndex g)).delta = _
    by_cases store : f = .store
    · simp only [Spec.Epoch1.PlacedHeader.decodeRow, placedRows, ite_eq_left store]
    · simp only [Spec.Epoch1.PlacedHeader.decodeRow, ite_eq_right store]

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- The committed packing and census hold on any extension of these sheets. -/
private theorem ranks (committed : Committed i d) {frame : PlacedHeader}
    (bits : PlacedBits frame) (same : frame = i.frame)
    (cells : HEq (placedSheets frame bits) d.2) (f : StraddleFamily) :
    RanksDecode (.ofPlaced frame) f (placedRows frame bits f)
      (frame.decodeTable (placedSheets frame bits) f).row := by
  subst frame
  obtain ⟨tab, rs, ms, _, packed, fits, rep, _⟩ := committed.encoding
  have placed := (eq_of_heq cells).trans packed
  intro g
  split
  · exact live i.frame bits tab rs ms placed rep f (fits.2 f) g ‹_›
  · exact IdleMembers.inactive i.frame bits tab rs ms placed f (fits.2 f) g (Nat.le_of_not_lt ‹_›)

/-- Decoding survives registration of the M endpoints on the joint bundle. -/
private theorem decode (committed : Committed i d) {a : Admitted} {o : ConfiguredOracles a}
    {host : JoinHost a o} {view : TableView a o.bundle} {p : Placement view}
    (source : CycleSource host p) (x : o.bundle.Data) (same : p.frame = i.frame)
    (cells : HEq (p.witness x) d.2) : CrossingWeight.Decode source x :=
  fun f _ => ranks i d committed (p.bit x) same cells f

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalDecode
