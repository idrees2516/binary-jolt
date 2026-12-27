import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-!
# Origin of the virtual read support for any cycle source

The key identity on each live table fixes the kind and byte offset at the record's own cycle.
A native store at such a cycle leaves the old word unchanged. So the record shares of the read
hooks miss every gated store increment. `portReadsDisjoint_of_keys` proves this for the plan
without M coverage. This module proves it for any cycle source, as the reserved wire needs.

## Main results

* `reads_disjoint_of_keys`: the read hooks of a cycle source miss every gated store increment.
* `reads_disjoint_of_lanes`: the same from the chunk, lane and key facts of the trace and tables.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemorySeparation

open Interactive Interaction Verifier Verifier.Transcript
open Router.Cycles (ConfiguredOracles)
open Integer.Bridge (JoinHost)
open Reduce.Cycles (TableView)
open Reduce.Ports (occupiedFamilies)
open Straddle (KeyCycle TableKeyLinkAt linkCycleOf tableKey_agrees keyAgreement_of_keyAgrees)
open Memory.Read (PortReadsDisjoint readFieldTable)
open Memory.Read.Epoch1 (readShare readTable_toPortPlan)
open Constraints.Run (ListsProgram laneRow)
open Constraints.Run.Epoch1 (laneBase laneWitness)
open Protocol (laneParts)
open Protocol.Tables (OneHot)
open Rv64i (Program)
open CrossingRegistration
open private reader_mem from BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private CrossingRegistration.reservation_enabled CrossingRegistration.base_bound
  CrossingRegistration.native_gate from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-- The epoch-1 read share of an accessor is the protection fold times the record share of its
family. -/
theorem readHooks_readTable {a : Admitted} {B : OracleBundle} (g : Reduce.Ports.PortGeometry)
    (native : Memory.Bytecode.NativeConfiguration a) (sources : MemorySources B)
    (draws : Memory.Read.PortDraws (readConfig native).logKRam (readPlan g).toPortPlan)
    (accessor : Fin (Memory.Read.accessorCount (readPlan g).toPortPlan)) (data : B.Data)
    (k : Fin (2 ^ (readConfig native).logKRam)) (j : Fin (2 ^ (readConfig native).logT)) :
    (readHooks (geometry := g) native sources).readTable draws accessor data k j =
      Memory.Read.Epoch1.memoryFold (readPlan g) draws.2 *
        readShare (sources.records (readerFamily g accessor) data)
          (sources.reads (readerFamily g accessor) data).memoryWeight k.val j.val := by
  rw [readTable_toPortPlan]
  rfl

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle} {p : Placement v}
    {host : JoinHost a o}

/-- **The read hooks of a cycle source miss every gated store increment.** The conclusion is
`PortReadsDisjoint`. For all draws, each read weight times the native store increment is zero.

The premises are the following. The native configuration is in scope (`scope`), and it lists
the program (`listed`). The bytecode chunks of every cycle are one-hot (`hot`), and the lane
relations hold (`lanes`). `route` says `keys` is the link key of each cycle's lane row.
`origin` gives the key links on each occupied table with a positive `census.live`. Then a native
store at a record's cycle leaves the old word unchanged.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
theorem reads_disjoint_of_keys (src : CycleSource host p)
    (scope : src.native.configuration.InScope = true)
    (y : CycleResult host src.links p) (d : o.bundle.Data) {prog : Program}
    (listed : ListsProgram src.native.configuration prog a.lowestAddress.toBitVec src.native.pub)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths,
      OneHot (src.trace d j) c.1 c.2)
    (lanes : ∀ j, Lane.Holds (laneWitness
      ((src.tables d .load).table.live ++ (src.tables d .store).table.live) (src.trace d)
      a.widths src.native.pub src.native.configuration a.lowestAddress.toBitVec j))
    (keys : ℕ → KeyCycle)
    (route : ∀ j : Fin (2 ^ a.logT), keys j.val =
      (linkCycleOf src.native.configuration
        (laneRow src.native.configuration (src.trace d) a.widths src.native.pub j)
        (laneBase ((src.tables d .load).table.live ++ (src.tables d .store).table.live)
          (src.trace d) a.widths src.native.pub j)
        (laneParts (src.trace d) a.widths j)).key)
    (origin : ∀ f ∈ occupiedFamilies (portGeometry p.frame),
      let t := (src.tables d f).table
      0 < t.census.live → ∀ α b u, TableKeyLinkAt a.logT t keys α b u) :
    PortReadsDisjoint (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records)) (src.trace d) d := by
  let g := portGeometry p.frame
  let s := (Crossings.fromRouter y.after).sources src.records
  intro draws accessor k bit j
  rw [readHooks_readTable g src.native s, mul_assoc]
  let f := readerFamily g accessor
  let t := (src.tables d f).table
  have mem : f ∈ occupiedFamilies g := reader_mem g accessor
  have lines : src.native.configuration.ZicclsmLines := by
    refine ⟨?_, Router.Slots.Routing.no_expansion _ scope⟩
    rw [src.configuration]
    exact CrossingRegistration.reservation_enabled p.frame f mem
  refine mul_eq_zero_of_right _ (CrossingRegistration.share_separated (src.records f d)
    (s.reads f d).memoryWeight k.val j.val _ ?_)
  intro r hr time
  change r ∈ t.live.map (fun e => Ports.Epoch1.ofCrossing e.1 e.2) at hr
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨flag, _⟩, tile, rfl⟩ := Option.map_eq_some_iff.mp found
  have live : i < t.census.live := List.mem_range.mp hi
  have valid : t.Valid := ⟨p.frame.census_live_le_ranks f, p.frame.ranks_le_pow f⟩
  have link := (tableKey_agrees a.logT t valid keys
    (origin f mem (lt_of_le_of_lt (Nat.zero_le i) live)) i live).2
    (f.pair flag) (by simp [Straddle.Table.pairAt, tile])
  change (t.row i).cycle = j.val at time
  rw [time, route j] at link
  have exp : a.logKRam ≤ 61 := by
    have := a.dims.ram.2
    show Protocol.Tables.logKRam a.widths ≤ 61
    omega
  have window : 2 ^ a.logKRam ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) exp
  have base : (t.row i).baseWord < 2 ^ a.logKRam := by
    rw [← p.ram]
    exact CrossingRegistration.base_bound p.frame (p.witness d) f i
  have pair : f.pair flag ∈ f.pairs := List.get_mem _ _
  have agree := keyAgreement_of_keyAgrees pair
    ((Protocol.laneParts_ramIndex_lt (src.trace d) a.widths j).trans_le window)
    (base.trans_le window) link
  exact CrossingRegistration.native_gate src.native (src.trace d)
    ((src.tables d .load).table.live ++ (src.tables d .store).table.live) listed lines j
    (hot j) (lanes j) agree (f.pair_straddles flag) bit

open Constraints.Run.Epoch1 (LaneRowsHold)
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

/-- **The chunk, lane and key facts separate the read hooks.** Take a trace and tables equal to
those of a cycle source. Its configuration is in scope and lists the program. Assume its chunks
are one-hot, its lane rows hold and its tables carry the key links. Then the read hooks miss
every gated store increment. That is, `PortReadsDisjoint` sets each weighted overlap of a read
with a native store increment to zero.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
theorem reads_disjoint_of_lanes (src : CycleSource host p)
    (scope : src.native.configuration.InScope = true)
    (y : CycleResult host src.links p) (d : o.bundle.Data) {prog : Program}
    (B : BitTable a) (T : ∀ f : Straddle.Family, Straddle.Table f)
    (trace : src.trace d = B) (tables : p.frame.decodeTable (p.witness d) = T)
    (listed : ListsProgram src.native.configuration prog a.lowestAddress.toBitVec src.native.pub) :
    let rows := (T .load).live ++ (T .store).live
    let cfg := src.native.configuration
    let keys := fun n : ℕ =>
      let j : Fin (2 ^ a.logT) := Fin.ofNat _ n
      (linkCycleOf cfg (laneRow cfg B a.widths src.native.pub j)
        (laneBase rows B a.widths src.native.pub j) (laneParts B a.widths j)).key
    Protocol.ChunksOneHot a.widths (readFieldTable B) →
    LaneRowsHold cfg a.widths (readFieldTable B) rows src.native.pub a.lowestAddress.toBitVec →
    (∀ f α b u, TableKeyLinkAt a.logT (T f) keys α b u) →
    PortReadsDisjoint (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records)) (src.trace d) d := by
  subst trace tables
  intro rows cfg keys chunks laneRows origin
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  have embed : ∀ j b,
      readFieldTable (src.trace d) j b = Protocol.Tables.ofBool (src.trace d j b) :=
    fun _ _ => rfl
  have hot := Constraints.Run.hot_of_embed (src.trace d) a.widths embed chunks
  obtain ⟨C, same, lanes⟩ := laneRows
  cases Constraints.Run.embedded_unique embed same
  refine reads_disjoint_of_keys src scope y d listed ?_ lanes keys ?_ ?_
  · exact fun j x hx => hot j x (by simp [Protocol.Layout.constraintChunks, hx])
  · intro j
    have index : Fin.ofNat (2 ^ a.logT) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [keys, index, cfg]
    rfl
  · exact fun f _ _ => origin f

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemorySeparation
