import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Separation
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.BadCycle
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleSlice
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation
import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured

/-!
# Separating a load-only crossing from native stores

The first key coefficient alone tests each live load's kind code. A bytecode
row with this code has its store flag clear. This suffices for separation
even before the lifted address and the native lane equations are known.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberLoad

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Reduce.Ports
open Reduce.Cycles (TableView)
open Integer.Bridge (JoinHost)
open Memory.Read.Epoch1 (readShare)
open Memory.Read (PortReadsDisjoint readFieldTable)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open private Straddle.key_at_rank Straddle.pair_fields from
  BinaryJoltQed.Piop.Straddle.Proofs.KeyLink.Agreement
open private Straddle.decode_kind from
  BinaryJoltQed.Piop.Straddle.Proofs.Link
open private Memory.Bytecode.selected_variant from
  BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured
open private CrossingRegistration.reader_mem from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {v : TableView a o.bundle} {p : Placement v} (src : CycleSource host p)

/-- Isolate a Boolean record rank, leaving the address coefficient zero. -/
private theorem choose_rank {phase : Option LinkPhase} {g : PortGeometry}
    (fit : phase = keyPhase g) (t : ReservedTable g .load)
    (occ : .load ∈ occupiedFamilies g) (rank : ℕ) :
    ∃ draws : Fin (linkDrawCount phase) → F128,
      keyCoefficients g (List.ofFn draws) .load = ⟨1, 0⟩ ∧
      t.point (List.ofFn draws) = Straddle.rankPoint t.table.logRecords rank := by
  subst phase
  let start := keyStart g .load
  have room : start + 2 + g.recordBits .load ≤ linkDrawCount (keyPhase g) := key_space occ
  let draws := fun i : Fin (linkDrawCount (keyPhase g)) =>
    if i.val = start then (1 : F128) else if i.val = start + 1 then 0
    else if rank.testBit (i.val - (start + 2)) then 1 else 0
  have atIndex (n : ℕ) (hn : n < linkDrawCount (keyPhase g)) :
      (List.ofFn draws).getD n 0 = draws ⟨n, hn⟩ := by simp [List.getD, hn]
  refine ⟨draws, ?_, ?_⟩
  · change Straddle.KeyCoefficients.mk ((List.ofFn draws).getD (start + 0) 0)
      ((List.ofFn draws).getD (start + 1) 0) = _
    rw [atIndex _ (by omega), atIndex _ (by omega)]
    simp [draws]
  · funext i
    have hi : i.val < g.recordBits .load := t.dimension ▸ i.isLt
    change (List.ofFn draws).getD (start + 2 + i.val) 0 = _
    rw [atIndex _ (by omega)]
    simp [draws, Straddle.rankPoint, show start + 2 + i.val ≠ start by omega,
      show start + 2 + i.val ≠ start + 1 by omega]

/-- The sampled link equations at all draws identify the fetched code at
one named cycle, regardless of any other ranks pointing there. -/
private theorem code (stmt : host.Statement) (d : o.bundle.Data)
    (all : ∀ z, src.KeyMatching stmt d z)
    (occ : .load ∈ occupiedFamilies (portGeometry p.frame)) :
    let t := (src.tables d .load).table
    ∀ i < t.census.live, ∀ j : Fin (2 ^ a.logT), (t.row i).cycle = j.val →
      Tables.fetch a.widths (fieldTable (src.trace d)) (Memory.Bytecode.straddleRowTable src.native)
        j = t.recordCode i := by
  intro t i hi j time
  let g := portGeometry p.frame
  let b := EvalContext.slice (host.native.view stmt).slotPoint 0 6
  let col := Tables.fetch a.widths (fieldTable (src.trace d))
    (Memory.Bytecode.straddleRowTable src.native)
  let addr := fun k => addressValue a.widths b (src.trace d k)
  let ext := fun (f : Fin (2 ^ a.logT) → F128) (k : ℕ) =>
    if h : k < 2 ^ a.logT then f ⟨k, h⟩ else 0
  have fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) src.families
  obtain ⟨draws, coeff, point⟩ := choose_rank (g := g) fit.phase (src.tables d .load) occ i
  have eq := all draws .load occ
  have fits : t.census.live ≤ 2 ^ t.logRecords :=
    (p.frame.census_live_le_ranks .load).trans (p.frame.ranks_le_pow .load)
  change Straddle.linkTableTarget t (keyCoefficients g (List.ofFn draws) .load) b
    ((src.tables d .load).point (List.ofFn draws)) =
    ∑ k : Fin (2 ^ a.logT), Straddle.pushWeight t.records
      (cubeWeight ((src.tables d .load).point (List.ofFn draws))) k.val *
      (keyCoefficients g (List.ofFn draws) .load).combine (col k) (addr k) at eq
  rw [coeff, point, ← Straddle.keyRecordSum_eq_linkTableTarget t fits] at eq
  have link : Straddle.KeyLinkAt a.logT t.records (ext col) (ext addr)
      t.recordCode (t.recordAddress b) ⟨1, 0⟩ (Straddle.rankPoint t.logRecords i) := by
    unfold Straddle.KeyLinkAt Straddle.keyCycleSum
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ eq.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ext, dite_eq_left k.isLt]
    rfl
  have identity := Straddle.key_at_rank (T := t.records) (g := i) fits hi link
  change (if (t.row i).cycle < 2 ^ a.logT then
    Straddle.KeyCoefficients.combine ⟨1, 0⟩ (ext col (t.row i).cycle) (ext addr (t.row i).cycle)
    else 0) = Straddle.KeyCoefficients.combine ⟨1, 0⟩ (t.recordCode i) (t.recordAddress b i) at identity
  simpa only [time, j.isLt, ext, ↓reduceDIte, ↓reduceIte, Straddle.KeyCoefficients.combine,
    one_mul, zero_mul, add_zero] using identity

/-- A load code cannot coexist with a set store flag on the selected row. -/
private theorem clear (n : Memory.Bytecode.NativeConfiguration a) (bits : BitTable a)
    (j : Fin (2 ^ a.logT)) (hot : ∀ c ∈ Layout.bytecodeChunks a.widths,
      Tables.OneHot (bits j) c.1 c.2)
    (pair : StraddlePair) (mem : pair ∈ Straddle.Family.load.pairs)
    (kind : Tables.fetch a.widths (fieldTable bits) (Memory.Bytecode.straddleRowTable n) j =
      Straddle.kindCodeField pair.kind) :
    Tables.store a.widths (readFieldTable bits) n.pub j = 0 := by
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  obtain ⟨bound, fetch⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := F128) a.widths bits j hot
  let k : Fin (2 ^ a.logKBytecode) := ⟨_, bound⟩
  have store : Tables.store a.widths (readFieldTable bits) n.pub j =
      Tables.ofBool (n.pub.store k) := fetch (fun l => Tables.ofBool (n.pub.store l))
  have tag : Memory.Bytecode.straddleRowTable n k = Straddle.kindCodeField pair.kind :=
    (fetch (Memory.Bytecode.straddleRowTable n)).symm.trans kind
  have off : n.pub.store k = false := by
    cases valid : n.pub.valid k with
    | false => exact (n.encoded.invalid k valid).2.2.2.2.2.1
    | true =>
      obtain ⟨q, variant, hv, one, _, _, _, _, flag, _⟩ := n.encoded.kinds k valid
      have picked := Memory.Bytecode.selected_variant n k hv one
      rw [Memory.Bytecode.straddleRowTable, picked, Memory.Bytecode.straddleTag,
        Option.bind_some] at tag
      have access := Straddle.decode_kind (Straddle.pair_fields mem).1
        ((variant.lineFor n.configuration).access.bind (·.kind)) tag
      have loads : ∀ r ∈ Straddle.Family.load.pairs, r.kind.isStore = false := by decide
      have idle := loads pair mem
      change n.pub.store k = Protocol.Configured.isStore n.configuration variant at flag
      rw [flag, Protocol.Configured.isStore, access]
      cases h : pair.kind <;> rw [h] at idle <;> contradiction
  rw [store, off]
  rfl

/-- Every committed load read lives at a cycle with zero native store factor. -/
private theorem load_support (stmt : host.Statement) (d : o.bundle.Data)
    (all : ∀ z, src.KeyMatching stmt d z)
    (hot : ∀ j, ∀ c ∈ Layout.bytecodeChunks a.widths, Tables.OneHot (src.trace d j) c.1 c.2)
    (mem : .load ∈ occupiedFamilies (portGeometry p.frame))
    (j : Fin (2 ^ a.logT)) (bit : Fin 64) :
    ∀ r ∈ src.records .load d, r.cycle = j.val →
      Tables.store a.widths (readFieldTable (src.trace d)) src.native.pub j *
        Tables.incTable (readFieldTable (src.trace d)) bit j = 0 := by
  intro r hr time
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨flag, w⟩, tile, rfl⟩ := Option.map_eq_some_iff.mp found
  have live : i < (src.tables d .load).table.census.live := List.mem_range.mp hi
  have atRow := code src stmt d all mem i live j time
  have same : (src.tables d .load).table.recordCode i =
      Straddle.kindCodeField (Straddle.Family.load.pair flag).kind := by
    rw [Straddle.Table.recordCode, Straddle.Table.pairAt, tile]
    rfl
  exact mul_eq_zero_of_left (clear src.native (src.trace d) j (hot j)
    (Straddle.Family.load.pair flag) (List.get_mem _ _) (atRow.trans same)) _

/-- **Matching keys separate the RAM reads from the writes.** In a read-only reservation every
nonempty accessor reads the load family. On each cycle, the read share times the native write
factor is zero. A key match at each rank gives this on cycles with a nonzero load share.

The premise `hot` says that the bytecode chunks are one-hot. -/
theorem disjoint (stmt : host.Statement) (d : o.bundle.Data)
    (all : ∀ z, src.KeyMatching stmt d z)
    (hot : ∀ j, ∀ c ∈ Layout.bytecodeChunks a.widths, Tables.OneHot (src.trace d j) c.1 c.2)
    (y : CycleResult host src.links p) (store : p.frame.ranks .store = 0) :
    PortReadsDisjoint (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records)) (src.trace d) d := by
  let g := portGeometry p.frame
  let s := (Crossings.fromRouter y.after).sources src.records
  intro draws accessor k bit j
  rw [ReservedNative.MemorySeparation.readHooks_readTable g src.native s, mul_assoc]
  let f := readerFamily g accessor
  have mem : f ∈ occupiedFamilies g := CrossingRegistration.reader_mem g accessor
  have load : f = .load := by
    have on := (List.mem_filter.mp mem).2
    cases h : f with
    | load => rfl
    | store => simp [h, g, portGeometry, store] at on
  refine mul_eq_zero_of_right _ (CrossingRegistration.share_separated (src.records f d)
    (s.reads f d).memoryWeight k.val j.val _ ?_)
  rw [load] at mem ⊢
  exact load_support src stmt d all hot mem j bit

open Interaction OracleComp Integer.Records.DrawProof Ledger Ledger.Epoch1
open scoped ENNReal
open private MatchingLoss.live_low MatchingLoss.atCycle MatchingLoss.trace_live from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MatchingLoss
open private Native.digits_bound from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.Native

/-- Decoding a pointer always gives an index inside the trace cube. -/
private theorem cycle_bound (data : o.bundle.Data) (family : StraddleFamily) (i : ℕ) :
    ((src.tables data family).table.row i).cycle < 2 ^ a.logT := by
  let read := fun d => p.frame.readRecord (p.witness data)
    (.crossing (.cycle family i d))
  have h := Native.digits_bound read (Spec.straddleWidths p.frame.logT) 0
  simp only [Nat.zero_add, pow_zero, Spec.straddleSum] at h
  change Spec.readPointer (Spec.straddleWidths p.frame.logT) read < 2 ^ a.logT
  rw [← p.trace, Spec.readPointer, Spec.pointerIndicators, List.map_map]
  exact h

/-- The key discrepancy is linear in the two coefficients and multilinear
in the record point of its family. -/
private theorem keyMatchAt_test (statement : host.Statement) (data : o.bundle.Data)
    (family : StraddleFamily) :
    Test ((portGeometry p.frame).recordBits family + 1)
      (∀ x, src.KeyMatchAt statement data x family)
      (fun x => src.KeyMatchAt statement data x family) := by
  let g := portGeometry p.frame
  let reserved := src.tables data family
  let b := EvalContext.slice (host.native.view statement).slotPoint 0 6
  let code := Tables.fetch a.widths (fieldTable (src.trace data))
    (Memory.Bytecode.straddleRowTable src.native)
  let address := fun j => addressValue a.widths b (src.trace data j)
  have valid : reserved.table.Valid :=
    ⟨p.frame.census_live_le_ranks family, p.frame.ranks_le_pow family⟩
  have inside : ∀ i < reserved.table.census.live, (reserved.table.row i).cycle < 2 ^ a.logT :=
    fun i _ => cycle_bound src data family i
  refine Test.eq
    (MatchingLoss.live_low (n := linkDrawCount host.phase) reserved
      reserved.table.recordCode (reserved.table.recordAddress b))
    (MatchingLoss.live_low reserved
      (fun i => MatchingLoss.atCycle code (reserved.table.row i).cycle)
      (fun i => MatchingLoss.atCycle address (reserved.table.row i).cycle)) ?_ Iff.rfl
  intro x
  let α := keyCoefficients g (List.ofFn x) family
  let u := reserved.point (List.ofFn x)
  exact iff_of_eq (congrArg₂ (fun a b : F128 => a = b)
    (Straddle.keyRecordSum_eq_linkTableTarget reserved.table
      (valid.1.trans valid.2) α b u).symm
    (MatchingLoss.trace_live reserved.table a.logT code address α u inside))

/-- If one draw fails key matching, a fresh uniform link vector matches with probability at most
the link phase error `nodeError (phaseLoss shape.linkGroups)`. The proof fixes a discrepant
draw and family before sampling the entire link vector. All matches lie in the zero set of this
one family's discrepancy polynomial. -/
theorem key_matching_bound {shape : ReplayShape} (dims : CycleDimensions host shape)
    (statement : host.Statement) (data : o.bundle.Data)
    (bad : ∃ witness, ¬ src.KeyMatching statement data witness) :
    Pr{let x ← $ᵗ (Fin (linkDrawCount host.phase) → F128)}[
      src.KeyMatching statement data x] ≤ nodeError (phaseLoss shape.linkGroups) := by
  obtain ⟨witness, failed⟩ := bad
  obtain ⟨family, h⟩ := not_forall.mp failed
  obtain ⟨mem, mismatch⟩ := not_imp.mp h
  obtain ⟨p, nz, degree, vanishes⟩ := (keyMatchAt_test src statement data family).2
    (fun allDraws => mismatch (allDraws witness))
  have bound := degree.trans (MemberBadCycle.key_degree_le_loss src dims family mem)
  refine le_trans ?_ (prEvent_eval_eq_zero_univ_le_div p nz bound)
  exact prEvent_mono _ _ _ fun x hx => vanishes x (hx family mem)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberLoad
