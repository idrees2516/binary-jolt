import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.Memory
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit

/-!
# The RAM writes of the placed crossing records

The read hooks write only through the store family. Its records are the committed projections
of the live store rows of the placed tables. The aggregate update of the hooks is therefore the
record increment of the live rows. The load rows contribute nothing.

## Main results

* `record_increments`: the port writes of the hooks on the placed records are the record
  increments of the live rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryWrites

open Interactive Interaction Verifier Verifier.Transcript
open Memory.Read.Epoch1 (allWrites portWrites_recordHooks)
open Ports.Epoch1 (portWrite ofCrossing)
open Reduce.Cycles (TableView)
open Constraints.Run.Epoch1 (crossingPort recordIncrement)
open Straddle (Family)
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

variable {a : Admitted} {B : OracleBundle} {view : TableView a B} (p : Placement view)

/-- **The hooks on the placed records write the record increments.** Only the store writer
contributes to the aggregate update. Its records are the live store rows of the placed tables.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
theorem record_increments (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) :
    let g := portGeometry p.frame
    let tables := p.frame.decodeTable (p.witness d)
    let src : MemorySources B := ⟨fun f data =>
      (p.frame.decodeTable (p.witness data) f).live.map fun e => ofCrossing e.1 e.2,
      fun _ => (0, 0)⟩
    ∀ (k : Fin (2 ^ a.logKRam)) (bit : Fin 64) (j : Fin (2 ^ a.logT)),
      Memory.Read.portWrites (readConfig n) (readHooks (geometry := g) n src) d k bit j =
      recordIncrement a.widths ((tables .load).live ++ (tables .store).live) k bit j := by
  intro g tables src k bit j
  have writers : allWrites (fun (_ : Fin (Memory.Read.writerCount (readPlan g).toPortPlan))
      data => src.records .store data) d = src.records .store d := by
    apply CrossingRegistration.writer_list g (src.records .store d)
    intro absent
    have noRanks : p.frame.ranks .store = 0 := by simpa [g, portGeometry] using absent
    have empty := p.frame.census_live_le_ranks .store
    rw [noRanks] at empty
    apply List.eq_nil_of_length_eq_zero
    have live : src.records .store d = Reduce.Ports.Epoch1.liveRecords
        (Reduce.Ports.Epoch1.Geometry.ofPlaced p.frame) .store (tables .store).row := rfl
    rw [live, Reduce.Ports.Epoch1.live_length]
    exact Nat.eq_zero_of_le_zero empty
  have writes (l w : ℕ) : portWrite (((tables .load).live ++ (tables .store).live).map
      crossingPort) l w = portWrite (src.records .store d) l w := by
    rw [List.map_append]
    refine CrossingRegistration.ignore_loads _ _ _ _ ?_
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rank, _, found⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp found
    have loads : ∀ pair ∈ Family.load.pairs, pair.kind.isStore = false := by decide
    rw [crossingPort, Ports.Epoch1.CommittedRecord.writeAt_ofCrossing]
    simp [loads (Family.load.pair flag) (List.get_mem _ _)]
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  refine (portWrites_recordHooks (config := readConfig n) (oracle := B)
    CharTwo.add_self_eq_zero (readPlan g) (fun l data => src.reads (readerFamily g l) data)
    (fun _ data => src.records .store data) d k bit j).trans ?_
  rw [writers, Constraints.Run.Epoch1.recordIncrement_eq, Constraints.Run.Epoch1.recordDelta,
    writes]
  rfl

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryWrites
