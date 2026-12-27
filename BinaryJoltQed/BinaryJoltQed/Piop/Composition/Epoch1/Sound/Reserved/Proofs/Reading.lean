import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PointerSpans

/-!
# A bridge reading that agrees with the reserved reader

The reserved reader fixes its packed input from the public instance before any prover message.
Its host supplies a bridge over the selected oracle bundle. This module reads that bridge at a
datum whose original sheets are the given sheets. Every structural equation of
`IntegerReading` then comes from a field of the packed input or of its host. No challenge is
involved.

The single-level reader keeps the original sheets as its bundle. The multilevel reader extends
them with an auxiliary payload, which any value can fill. Either way, every sheet message has a
datum of the reader's bundle.

## Main results

* `reading_at` reads a given datum of the sheets with a reading that agrees with the reader.
* `exists_reader_reading` gives a reading that agrees with the reserved reader.
* `reader_trace`: on a datum with the original cells of the sheets, the bridge trace is sheet
  zero.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Spec.Epoch1 (Shape Instance PlacedHeader)
open CrossingRegistration.IntegerHost
open Integer.Bridge (ArithmeticWitness)

variable {s : Shape}

/-- **Every sheet message has a datum of the reader's bundle.** Both branches of the arithmetic
reader project their bundle onto the whole original commitment. -/
theorem reader_original_surjective (u : FrontPacking) (v : u.ReaderValid) (a : u.Arithmetic) :
    Function.Surjective (SparseReport.selected u v a).queries.original.f := by
  suffices ∀ r : SparseReport.Reader (u.front v a).stage,
      PackedInput.Branch (u.front v a).stage r → Function.Surjective r.queries.original.f from
    this _ (PackedInput.selectedBranch u v a)
  rintro ⟨B, q, moves, first⟩ branch
  dsimp only [PackedInput.Branch] at branch
  rcases branch with ⟨same, one, eq⟩ | ⟨_, same, eq⟩
  · subst B
    have h : q = FrontOracles.single (u.front v a).stage one := eq_of_heq eq
    subst q
    exact fun w => ⟨w, rfl⟩
  · subst B
    have h : q = FrontOracles.multiple (u.front v a).stage := eq_of_heq eq
    subst q
    exact fun w => ⟨(w, fun _ => false), rfl⟩

/-- Flat column addressing commutes with a cast of the sheet and trace dimensions. -/
private theorem flat_cell {h t h' t' : ℕ}
    (x : Fin (2 ^ h) → Fin (2 ^ t) → Fin 256 → Bool)
    (y : Fin (2 ^ h') → Fin (2 ^ t') → Fin 256 → Bool)
    (height : h = h') (time : t = t') (same : HEq x y) (j c : ℕ) :
    x (Fin.ofNat _ (c / 256)) (Fin.ofNat _ j) (Fin.ofNat 256 c) =
      y (Fin.ofNat _ (c / 256)) (Fin.ofNat _ j) (Fin.ofNat 256 c) := by
  subst h' t'
  rw [eq_of_heq same]

/-- **The host's pointer spans are the packed rectangles of the reservation.** Count from the
end of the placement. This skips the prefix, the shared words and the upper words. -/
theorem host_pointer_spans (i : Instance s) (k : PackedInput.Input i) :
    k.host.bridge.pointer.spans = pointerSpans i k.u.integer := by
  have cells : (Spec.pointerIndicators (Protocol.Layout.balancedWidths i.frame.logT
      k.u.integer.pointerChunks)).flatten.length =
      Spec.pointerCells i.frame.logT k.u.integer.pointerChunks := Spec.indicatorLength _
  have count := placement_rects_length i.frame k.reservation
  dsimp only at count
  rw [k.host.rectangles, k.physical, pointerSpans]
  dsimp only
  rw [cells, count, Nat.add_sub_cancel]
  simp only [bridgeSpans, physicalAt, spans, List.drop_drop, List.map_map]
  rfl

/-- **Every datum with the original cells of the sheets is read by a reading.** Take each
structural equation. It is a field of the packed input or its host. The arithmetic witness takes the
reader's layout, sparse shape and advice words. -/
theorem reading_at (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (i : Instance s) (sheets : s.Sheets)
    (data : (let k := PublicVerifier.input on i cursor;
      SparseReport.selected k.u k.v k.a).bundle.Data)
    (original : (let k := PublicVerifier.input on i cursor;
      SparseReport.selected k.u k.v k.a).queries.original.f data =
        (PublicVerifier.input on i cursor).read sheets) :
    ∃ r : ReaderReading on cursor π i sheets, r.1.data = data := by
  let k := PublicVerifier.input on i cursor
  let stage := (k.u.front k.v k.a).stage
  have counts : k.u.layout.layout.counts = k.host.bridge.registration.placement.counts :=
    (funext fun op => (k.u.packing.live op).symm).trans k.host.commitment.counts.symm
  let w : ArithmeticWitness k.host.bridge :=
    { layout := k.u.layout.layout
      admitted := k.u.layout.admitted
      counts := counts
      sparse := (k.u.sparse k.a.levels).shape
      blocks := rfl
      advice := fun _ op j => (stage.plan.recordsOf (stage.witness (k.read sheets)) op j).advice
      auxiliary := fun _ _ => 0 }
  have selected : k.u.integer = reservation on :=
    Option.some.inj (k.reservation.symm.trans
      (Option.some_get (Option.isSome_iff_ne_none.mpr on)).symm)
  have frame := k.selected.frame
  have rows : HEq (SheetExtraction.selectedRows i) i.base.pub :=
    cast_heq (congrArg₂ Protocol.Tables.PublicRows i.selectedLayout.2.2.1.symm
      i.selectedLayout.2.2.2.symm) i.base.pub
  refine ⟨⟨{ data := data
             witness := w
             logT := k.host.placed.trace.symm.trans (congrArg PlacedHeader.logT frame)
             widths := k.host.placed.widths.symm.trans (congrArg PlacedHeader.widths frame)
             configuration := k.host.commitment.configuration.trans
               (k.u.configuration.trans (congrArg (fun f : PlacedHeader =>
                 f.registration.configuration) k.frame))
             rows := k.host.commitment.publicRows.trans
               (k.pub.trans ((Commitment.reader i).pub.trans rows.symm))
             sheetsLog := k.host.placed.sheets.trans
               (congrArg (fun f : PlacedHeader => f.placement.logSheets) frame)
             cells := ?_
             counts := counts.symm.trans k.counts
             capacities := ?_
             ranks := k.host.commitment.ranks.trans
               (k.u.ranks.trans (congrArg Spec.IntegerPlacement.ranks selected))
             digits := ?_
             spans := (host_pointer_spans i k).trans (congrArg (pointerSpans i) selected) },
           original, rfl, rfl, fun _ _ => rfl⟩, rfl⟩
  · intro j c
    refine (k.selected.flat data j c).trans ?_
    rw [original]
    exact flat_cell (k.read sheets) sheets
      (k.u.sheets.trans (congrArg (fun f : PlacedHeader => f.placement.logSheets) k.frame))
      (k.u.time.trans (congrArg PlacedHeader.logT k.frame)) (k.original sheets) j.val c.val
  · intro op
    exact (k.host.setup.capacities op).trans
      (congrArg (fun f : PlacedHeader => f.placement.integerCapacity op.index) frame)
  · refine k.host.digits.trans ?_
    rw [k.frame, selected]

/-- **The reserved reader has a reading of any sheets.** Lift the sheets to a datum of the
reader's bundle. Each structural equation is a field of the packed input or its host. The
arithmetic witness takes the reader's layout, sparse shape and advice words. -/
theorem exists_reader_reading (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ)
    (i : Instance s) (sheets : s.Sheets) : Nonempty (ReaderReading on cursor π i sheets) := by
  let k := PublicVerifier.input on i cursor
  obtain ⟨data, original⟩ := reader_original_surjective k.u k.v k.a (k.read sheets)
  exact ⟨(reading_at on cursor π i sheets data original).choose⟩

/-- **The bridge trace of a datum of the sheets is sheet zero.** Take a datum whose original
cells are the sheets. It has the pointer cells of any reading of the same sheets. Its trace is
sheet zero, indexed by the trace length of the reading.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reader_trace (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (i : Instance s) (sheets : s.Sheets) (r : ReaderReading on cursor π i sheets)
    (e : (let k := PublicVerifier.input on i cursor; SparseReport.selected k.u k.v k.a).bundle.Data)
    (original : (let k := PublicVerifier.input on i cursor;
      SparseReport.selected k.u k.v k.a).queries.original.f e =
        (PublicVerifier.input on i cursor).read sheets) :
    (readerBridge on cursor i π).trace e =
      fun j => sheets ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) r.1.logT) j) := by
  let k := PublicVerifier.input on i cursor
  let b := k.host.bridge
  have cell : ∀ j col, b.pointer.cell e j col = Original.cell i.frame sheets j.val col.val :=
    fun j col => ((k.selected.flat e j col).trans ((congrFun (congrFun (congrFun
      (original.trans r.2.1.symm) _) _) _).trans (k.selected.flat r.1.data j col).symm)).trans
      (r.1.cells j col)
  funext j col
  refine (cell j _).trans ?_
  unfold Original.cell
  congr 1
  · exact Fin.ext (by simp [Nat.div_eq_of_lt col.isLt])
  · have below : j.val < 2 ^ i.frame.logT :=
      r.1.logT ▸ (j.isLt : j.val < 2 ^ (readerBridge on cursor i π).logT)
    exact Fin.ext (by simp [Nat.mod_eq_of_lt below])
  · exact Fin.ext (by simp)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
