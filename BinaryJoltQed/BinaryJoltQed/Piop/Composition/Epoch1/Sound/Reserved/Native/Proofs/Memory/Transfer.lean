import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory

/-!
# Memory facts between a bridge datum and the original sheets

Take a bridge datum whose pointer cells are the original cells of the sheets. It has the sheets as
its placed witness. Its decoded tables are therefore the tables of the sheets. The sheet obligations
then give the program listing, the one-hot chunks, the lane rows and the key links. They hold at any
dimensions equal to those of the instance. Conversely, the outputs and protected words at those
dimensions give `MemoryHolds`.

## Main results

* `witness_heq`: the placed witness of such a datum is the sheets.
* `decode_eq`: its decoded tables are the tables of the sheets.
* `base_bound`: the base points bound the base words of the tables of the sheets.
* `rows_linked`: the live records of one cycle name one base word.
* `sheet_facts`: the sheet obligations at dimensions equal to those of the instance.
* `memory_holds_of`: the output and protection facts at those dimensions give `MemoryHolds`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryTransfer

open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Instance Shape PlacedHeader)
open Integer.Bridge (BridgeView committedTable)
open Obligations (ChunksHold SlotCycleHolds LanesHold MemoryHolds)
open Constraints.Run (ListsProgram laneRow)
open Constraints.Run.Epoch1 (laneBase LaneRowsHold OutputsAgree ProtectionHolds
  selectedRowsOfFrame)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Straddle (TableKeyLinkAt linkCycleOf)
open SheetExtraction (selectedRows)
open private CrossingObligations.MemoryProof.linked from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory

section Witness

variable {B : OracleBundle} {v : BridgeView B} (p : Placement (committedTable v)) (d : B.Data)

/-- **The placed witness of a datum is the sheets of its cells.** Let every pointer cell be the
original cell of the sheets. The frame is that of the placement. Then reading the placed sheets
recovers the sheets. -/
theorem witness_heq {F : PlacedHeader} (W : F.Sheets) (frame : p.frame = F)
    (cells : ∀ j c, v.pointer.cell d j c = Original.cell F W j.val c.val) :
    HEq (p.witness d) W := by
  subst frame
  refine heq_of_eq (funext fun sheet => funext fun cycle => funext fun column => ?_)
  have index : Original.cell p.frame W cycle.val (sheet.val * 256 + column.val) =
      W sheet cycle column := by
    unfold Original.cell
    have div : (sheet.val * 256 + column.val) / 256 = sheet.val := by omega
    congr 1 <;> apply Fin.ext
    · change (sheet.val * 256 + column.val) / 256 % _ = _
      rw [div]
      exact Nat.mod_eq_of_lt sheet.isLt
    · exact Nat.mod_eq_of_lt cycle.isLt
    · change (sheet.val * 256 + column.val) % 256 = _
      omega
  simp only [Placement.witness, Placement.bit, Placement.field, committedTable]
  simp only [cells, Fin.val_cast]
  erw [index]
  cases W sheet cycle column <;> simp

/-- **The decoded tables of a datum are the tables of its sheets.** The placed witness is the
sheets, at the frame of the placement. -/
theorem decode_eq {F : PlacedHeader} (W : F.Sheets) (frame : p.frame = F)
    (same : HEq (p.witness d) W) : p.frame.decodeTable (p.witness d) = F.decodeTable W := by
  subst frame
  obtain rfl := eq_of_heq same
  rfl

/-- **The base points bound the base words of the sheets.** Let every base point of the datum
hold. Then each live base word and its successor are RAM words. -/
theorem base_bound {F : PlacedHeader} (W : F.Sheets) (frame : p.frame = F)
    (tables : p.frame.decodeTable (p.witness d) = F.decodeTable W)
    (bases : ∀ x, BasePoint p.frame (p.bit d) x) (f : Straddle.Family) :
    ∀ g < (F.decodeTable W f).census.live,
      ((F.decodeTable W f).row g).baseWord + 1 < 2 ^ v.admitted.logKRam := by
  intro g live
  have h := (bases 0).two_word_bound (f := f) g (by rw [frame]; exact live)
  change ((p.frame.decodeTable (p.witness d) f).row g).baseWord + 1 < 2 ^ p.frame.logKRam at h
  rw [tables, p.ram] at h
  exact h

end Witness

variable {s : Shape} (i : Instance s) (w : s.Sheets)

/-- **The sheet obligations at the dimensions of the instance.** Take the program listing, the
one-hot chunks, the lane rows and the key links. They hold at any dimensions, rows,
configuration and lowest address equal to those of the instance. -/
theorem sheet_facts (chunks : ChunksHold i w) (lanes : LanesHold i w)
    (slots : SlotCycleHolds i w) (t : ℕ) (u : Protocol.Layout.ChunkWidths)
    (P : PublicRows (logKRam u) (logKBytecode u)) (c : Bytecode.Configuration)
    (addr : Rv64i.Word) (ht : t = i.frame.logT) (hu : u = i.frame.widths)
    (hp : HEq P (selectedRows i)) (hc : c = i.frame.registration.configuration)
    (ha : addr = i.base.lowestAddress.toBitVec) :
    let bits := fun (j : Fin (2 ^ t)) => w ⟨0, Nat.two_pow_pos _⟩
      (Fin.cast (congrArg (2 ^ ·) ht) j)
    let tables := i.frame.decodeTable w
    let rows := (tables .load).live ++ (tables .store).live
    let key := fun n : ℕ =>
      let j : Fin (2 ^ t) := Fin.ofNat _ n
      (linkCycleOf c (laneRow c bits u P j) (laneBase rows bits u P j)
        (Protocol.laneParts bits u j)).key
    ListsProgram c i.source addr P ∧
    Protocol.ChunksOneHot u (fun j k => (ofBool (bits j k) : F128)) ∧
    LaneRowsHold c u (fun j k => (ofBool (bits j k) : F128)) rows P addr ∧
    ∀ f α b x, TableKeyLinkAt t (tables f) key α b x := by
  obtain ⟨pub, low, _, _, valid⟩ := selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  rw [low] at valid
  unfold LanesHold at lanes
  simp only [low] at lanes
  subst t u c addr
  obtain rfl := eq_of_heq hp
  exact ⟨valid.lists, chunks, lanes, slots.1⟩

/-- **The live records of one cycle name one base word.** The key links fix the base word of each
record. They read it from the lane at its cycle. The bound keeps both words of each access in RAM.
-/
theorem rows_linked (chunks : ChunksHold i w) (lanes : LanesHold i w)
    (slots : SlotCycleHolds i w) {A : Admitted} (admitted : A = (Commitment.reader i).admitted)
    (bound : ∀ f, ∀ g < (i.frame.decodeTable w f).census.live,
      ((i.frame.decodeTable w f).row g).baseWord + 1 < 2 ^ A.logKRam) :
    let tables := i.frame.decodeTable w
    ∀ j : Fin (2 ^ A.logT), ∃ base, ∀ row ∈ (tables .load).live ++ (tables .store).live,
      row.2.cycle = j.val → row.2.baseWord = base := by
  subst admitted
  exact CrossingObligations.MemoryProof.linked i w chunks lanes slots bound

/-- **The outputs and protected words at the dimensions of the instance give `MemoryHolds`.**
The base-word bound is the third conjunct. -/
theorem memory_holds_of (t : ℕ) (u : Protocol.Layout.ChunkWidths)
    (P : PublicRows (logKRam u) (logKBytecode u)) (ht : t = i.frame.logT)
    (hu : u = i.frame.widths) (hp : HEq P (selectedRows i)) :
    let bits := fun (j : Fin (2 ^ t)) c =>
      (ofBool (w ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) ht) j) c) : F128)
    let tables := i.frame.decodeTable w
    let rows := (tables .load).live ++ (tables .store).live
    OutputsAgree u bits rows P ∧ ProtectionHolds u bits rows P i.base.protectedWords →
    (∀ f, ∀ g < (tables f).census.live, ((tables f).row g).baseWord + 1 < 2 ^ logKRam u) →
    MemoryHolds i w := by
  subst t u
  obtain rfl := eq_of_heq hp
  exact fun h b => ⟨h.1, h.2, b⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryTransfer
