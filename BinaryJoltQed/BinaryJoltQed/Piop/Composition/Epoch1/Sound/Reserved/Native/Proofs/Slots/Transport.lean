import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Transfer
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing

/-!
# Crossing facts between a bridge datum and the original sheets

A bridge datum whose placed witness is the sheets has the trace, the crossing tables, the
history and the lane cycles of the sheets. The value identity of a family and the key links on
the placed tables then hold on the tables of the sheets. This is the reserved form of the
transport in `CrossingObligations`.

## Main results

* `placed_reads`: the placed table, old word pair and cycles are those of the sheets.
* `sheet_value`: a value identity on the placed table gives the value reads of the sheets.
* `sheet_keys`: the key links on the placed tables give the key links of the sheets.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotTransport

open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Instance Shape PlacedHeader)
open Integer.Bridge (BridgeView committedTable)
open CrossingRegistration
open Constraints.Run (laneRow)
open Constraints.Run.Epoch1 (scanPairs laneBase)
open Protocol.Tables (PublicRows logKRam logKBytecode)
open Straddle (Family TableKeyLinkAt linkCycleOf ValueReads ValueHolds)
open SheetExtraction (selectedRows rowAt)
open private Native.digits_bound from BinaryJoltQed.Piop.Composition.Proofs.Reduction.Native

variable {B : OracleBundle} {v : BridgeView B} (p : Placement (committedTable v)) (d : B.Data)

/-- **The placed trace of a datum is sheet zero of its sheets.** -/
theorem trace_eq {F : PlacedHeader} (W : F.Sheets) (frame : p.frame = F)
    (same : HEq (p.witness d) W) (ht : v.admitted.logT = F.logT) :
    Placed.trace p d = fun j => W ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j) := by
  subst frame
  obtain rfl := eq_of_heq same
  rfl

/-- Two cycle maps that agree inside the trace give the same key link. -/
theorem key_congr {f : Family} (t : Straddle.Table f) (n : ℕ) {c c' : ℕ → Straddle.KeyCycle}
    (h : ∀ j < 2 ^ n, c j = c' j) (α : Straddle.KeyCoefficients F128) (b : Fin 6 → F128)
    (u : Fin t.logRecords → F128) :
    TableKeyLinkAt n t c α b u ↔ TableKeyLinkAt n t c' α b u := by
  have sums : Straddle.keyCycleSum n t.records (fun j => (c j).code)
      (fun j => Protocol.lift (c j).address b) α u = Straddle.keyCycleSum n t.records
      (fun j => (c' j).code) (fun j => Protocol.lift (c' j).address b) α u := by
    unfold Straddle.keyCycleSum
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [h j (Finset.mem_range.mp hj)]
  unfold TableKeyLinkAt Straddle.KeyLinkAt
  rw [sums]

variable {s : Shape} (i : Instance s) (w : s.Sheets)

/-- **The one-hot chunks of the sheets at equal dimensions.** -/
theorem trace_chunks (chunks : Obligations.ChunksHold i w) (t : ℕ) (u : Protocol.Layout.ChunkWidths)
    (ht : t = i.frame.logT) (hu : u = i.frame.widths) :
    Protocol.ChunksOneHot u (fun (j : Fin (2 ^ t)) c =>
      (Protocol.Tables.ofBool (w ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j) c) :
        F128)) := by
  subst ht hu
  exact chunks

variable (frame : p.frame = i.frame) (same : HEq (p.witness d) w)
    (ht : v.admitted.logT = i.frame.logT) (hu : v.admitted.widths = i.frame.widths)
    (hp : HEq v.bytecode.pub (selectedRows i))
    (hc : v.bytecode.configuration = i.frame.registration.configuration)

include frame same ht hu hp hc in
/-- **The placed crossing facts are those of the sheets.** This covers the placed table of each
family and its old word pairs. It also covers the lane cycle at each trace index. -/
theorem placed_reads (f : Family) :
    let t := i.frame.decodeTable w
    let rows := (t .load).live ++ (t .store).live
    Placed.table p d f = t f ∧
      Placed.oldPair p v.bytecode d f =
        scanPairs (w ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f) ∧
      ∀ j : Fin (2 ^ v.admitted.logT), Placed.cycle p v.bytecode d j.val =
        (rowAt i w (Fin.ofNat _ j.val)).1 := by
  intro t rows
  have tables (k : Family) : Placed.table p d k = t k := by
    show p.frame.decodeTable (p.witness d) k = i.frame.decodeTable w k
    rw [MemoryTransfer.decode_eq p d w frame same]
  have history : Placed.rows p d = rows := congrArg₂ List.append
    (congrArg Straddle.Table.live (tables .load)) (congrArg Straddle.Table.live (tables .store))
  have trace := trace_eq p d w frame same ht
  have move (n : ℕ) (u : Protocol.Layout.ChunkWidths) (P : PublicRows (logKRam u) (logKBytecode u))
      (cfg : Bytecode.Configuration) (hn : n = i.frame.logT) (hw : u = i.frame.widths)
      (hq : HEq P (selectedRows i)) (hg : cfg = i.frame.registration.configuration) :
      let b := fun j : Fin (2 ^ n) => w ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) hn) j)
      scanPairs b u P rows (t f) =
          scanPairs (w ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f) ∧
        ∀ j : Fin (2 ^ n), linkCycleOf cfg (laneRow cfg b u P j) (laneBase rows b u P j)
          (Protocol.laneParts b u j) = (rowAt i w (Fin.ofNat _ j.val)).1 := by
    subst hn hw hg
    obtain rfl := eq_of_heq hq
    refine ⟨rfl, fun j => ?_⟩
    have index : Fin.ofNat (2 ^ i.frame.logT) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact congrArg Prod.fst (congrArg (rowAt i w) index.symm)
  obtain ⟨scan, atCycle⟩ := move _ _ v.bytecode.pub _ ht hu hp hc
  refine ⟨tables f, ?_, fun j => ?_⟩
  · change scanPairs (Placed.trace p d) v.admitted.widths v.bytecode.pub (Placed.rows p d)
      (Placed.table p d f) = _
    rw [trace, history, tables]
    exact scan
  · unfold Placed.cycle
    rw [dite_eq_left j.isLt, trace, history]
    exact atCycle j

include frame same ht hu hp hc in
/-- **A placed value identity gives the value reads of the sheets.** The conclusion supplies a
value view and a witness `u` with two properties. `ValueReads` says the witness reads the
sheets at the record cycles. `ValueHolds` says it satisfies the value identity of the family.
Each record in use points inside the trace, where the placed cycle is the cycle of the sheets. -/
theorem sheet_value (f : Family) (truth : AdaptiveClosing.Truth p v.bytecode d f) :
    let t := i.frame.decodeTable w
    let rows := (t .load).live ++ (t .store).live
    let cycles := fun n => (rowAt i w (Fin.ofNat _ n)).1
    ∃ view u, ValueReads (t f) view cycles
      (scanPairs (w ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) u ∧
      ValueHolds (t f) view u := by
  intro t rows cycles
  obtain ⟨table, pair, atCycle⟩ := placed_reads p d i w frame same ht hu hp hc f
  have reads := Placed.reads p v.bytecode d f
  have holds := truth.equations
  rw [table, pair] at reads
  rw [table] at holds
  refine ⟨0, _, ⟨reads.pointer, ?_, reads.oldWords, reads.committed⟩, holds⟩
  intro g hg
  rw [reads.sources g hg]
  let j := ((t f).row g).cycle
  have inside : j < 2 ^ v.admitted.logT := by
    let read := fun digit => i.frame.readRecord w (.crossing (.cycle f g digit))
    have bound := Native.digits_bound read (Spec.straddleWidths i.frame.logT) 0
    simp only [Nat.zero_add, pow_zero, Spec.straddleSum] at bound
    change Spec.readPointer (Spec.straddleWidths i.frame.logT) read < 2 ^ v.admitted.logT
    rw [ht, Spec.readPointer, Spec.pointerIndicators, List.map_map]
    exact bound
  have same : Placed.cycle p v.bytecode d j = cycles j := atCycle ⟨j, inside⟩
  rw [same]

include frame same ht hu hp hc in
/-- **The placed key links give the key links of the sheets.** The placed tables are the tables
of the sheets. The placed cycles are their cycles inside the trace. -/
theorem sheet_keys (b : Fin 6 → F128)
    (links : ∀ f α u, TableKeyLinkAt p.frame.logT (Placed.table p d f)
      (fun n => (Placed.cycle p v.bytecode d n).key) α b u) :
    ∀ f α u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable w f)
      (fun n => (rowAt i w (Fin.ofNat _ n)).1.key) α b u := by
  intro f α
  obtain ⟨table, _, atCycle⟩ := placed_reads p d i w frame same ht hu hp hc f
  have link := links f α
  rw [table, frame] at link
  intro u
  refine (key_congr _ _ (fun j hj => ?_) α b u).mp (link u)
  rw [← ht] at hj
  exact congrArg Straddle.LinkCycle.key (atCycle ⟨j, hj⟩)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotTransport
