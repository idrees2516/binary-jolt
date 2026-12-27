import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Provider
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.SlotPrefix
import BinaryJoltQed.Piop.Composition.Proofs.Honest.GatherSlots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PhysicalReplay
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Coverage

/-!
# Honest coverage and grouped slots with M

The two coverage draws determine the M prefix. Each occupied crossing family then
adds two gathers. The exchange returns the honest slot fields to the cycle host on
the same oracle data, including when M is the only provider.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open CrossingRegistration CrossingRegistration.IntegerHost
open Integer.Bridge Router.Slots.Virtual
open Commitment (LiveReads)
open private CrossingRegistration.IntegerHost.live_pointers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PhysicalReplay
open private CrossingRegistration.ExchangeSupport.by_capacity from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.ExchangeSupport
open private Integer.Bridge.gather_on_live Integer.Bridge.endpoint_live from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.Configured

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    {s : Shape} {i : Instance s} {w : s.Sheets} {π : ℕ → ℕ} {ρ : UnreservedVerifier.Route}

/-- The Boolean trace read by the routing is sheet zero of the bridge. -/
private theorem placed_trace (p : Placement (committedTable b)) (data : B.Data) :
    Placed.trace p data = b.trace data := by
  funext cycle column
  let target := Fin.castLE (Nat.mul_le_mul_left 256
    (Nat.two_pow_pos b.pointer.committedSheetsLog)) column
  let address : Fin (256 * 2 ^ b.pointer.committedSheetsLog) :=
    ⟨0 * 256 + column.val, by rw [Nat.zero_mul, Nat.zero_add]; exact target.isLt⟩
  have same : address = target := Fin.ext (Nat.zero_add column.val)
  change decide ((if b.pointer.cell data cycle address then (1 : F128) else 0) = 1) =
    b.pointer.cell data cycle target
  rw [same]
  cases b.pointer.cell data cycle target <;> simp

/-- Every live crossing belongs to an occupied family, even for a policy with spare ranks. -/
private theorem named_crossings (named : NamesCycles i w π ρ) :
    UnreservedVerifier.Live i w ρ := by
  intro f g hg
  have pos := hg.trans_le (i.frame.census_live_le_ranks f)
  exact named.crossings f (List.mem_filter.mpr ⟨by cases f <;> simp,
    bne_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_le g |>.trans_lt pos))⟩) g hg

/-- Read the stored cycle at a bounded rank without the out-of-range fallback. -/
private theorem named_records (named : NamesCycles i w π ρ) :
    ∀ j : Fin (i.frame.decodeInteger w).length,
      π j.val = ((i.frame.decodeInteger w).get j).cycle := by
  intro j
  rw [named.records j.val j.isLt, honestPointer, List.getElem?_eq_getElem j.isLt]
  rfl

/-- Both providers see the original commitment through the selected placement. -/
private theorem placed_names (named : NamesCycles i w π ρ) {f : Spec.Epoch1.PlacedHeader}
    {x : f.Sheets} (frame : f = i.frame) (cells : HEq x w) :
    (∀ j : Fin (f.decodeInteger x).length, π j.val = ((f.decodeInteger x).get j).cycle) ∧
    ∀ a, ∀ g < (f.census a).live, ρ a g = ((f.decodeTable x a).row g).cycle := by
  subst f
  have sameCells := eq_of_heq cells
  subst x
  refine ⟨named_records named, ?_⟩
  have same : (ResumeCycles.placement i).witness w = w :=
    Original.witness_eq i.frame (Commitment.reader i).admitted (Commitment.reader i).time
      (Commitment.reader i).ram (Commitment.reader i).widths w
  intro a g hg
  refine (named_crossings named a g hg).trans ?_
  unfold RunSlots.routeAt Placed.table
  rw [same]
  rfl

variable (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : UnreservedVerifier.Route) (d : B.Data)

/-- One-hot digits let the rank lookup identify the pointer used by the M gathers. -/
private theorem pointers_of_names (hot : b.pointer.OneHot b.live d)
    (named : ∀ j : Fin (p.frame.decodeInteger (p.witness d)).length,
      pointer j.val = ((p.frame.decodeInteger (p.witness d)).get j).cycle)
    (layout : IntegerLayout p) : PointersAgree b d pointer :=
  (CrossingRegistration.IntegerHost.live_pointers layout d pointer hot).2 named

/-- An absent family and an honest reply both contribute zero. -/
private theorem zero_pairs {X : Type} (sample : Option X) :
    (sample.toList.flatMap fun _ => [(0 : F128), 0]).sum = 0 := by
  cases sample <;> simp

/-- The provider prefix owes one sum. The trace and RAM terms of each crossing vanish
separately because its sent message is the evaluation on these sheets. -/
private theorem residuals (cov : Coverage b) (xs : Selections p.frame)
    (pointers : PointersAgree b d pointer)
    (live : ∀ f, ∀ g < (p.frame.census f).live, route f g = ((Placed.table p d f).row g).cycle)
    (truth : (cov, d) ∈ coverageOutputLanguage b)
    (replies : ExchangeSupport.Replies p b.bytecode d xs) :
    ((CoveredCycles.gathers front pointer route cov xs).map fun g =>
      g.residual b.logT d).sum = 0 := by
  let first := fromM front pointer cov
  have shares := reported_gathers p b.bytecode d first xs
  have ordered := (shares.2.1 route live).trans (shares.2.2
    (fun x hx => (replies.1 x hx).1) (fun x hx => (replies.2.1 x hx).1))
  have initial := (mProvider_honest b cov pointer d pointers (fun _ _ _ _ => rfl)
    (Integer.Bridge.gather_on_live b _ _ (Integer.Bridge.endpoint_live b))
    (coverageOutput_subset_sum b truth)).1
  refine (congrArg (fun a : List F128 => a.sum) ordered).trans ?_
  rw [List.sum_append, List.sum_append, zero_pairs, zero_pairs, add_zero, add_zero]
  simpa only [first, fromM, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using initial

variable (cert : PointerCertificateView b) (access : FrontAccess front) (seed : B.Data)

/-- On every branch the checked slot return supplies the fields and count of this
registration to the continuation. The cycle and integer batches run on the same datum. -/
private theorem coverage_slots {rs : List Rv64i.StraddleRecord}
    (reads : LiveReads p b.bytecode d rs)
    (pointers : PointersAgree b d pointer)
    (live : ∀ f, ∀ g < (p.frame.census f).live, route f g = ((Placed.table p d f).row g).cycle)
    (coverage : (b.registration.endpointValues, d) ∈ coverageInputLanguage b)
    (outer : (front.front.slots, d) ∈ Router.Slots.inputLanguage (CoveredCycles.routing p))
    (resume : ∀ (cov : Coverage b), (cov, d) ∈ coverageOutputLanguage b →
      ∀ xs : Selections p.frame, ExchangeSupport.Replies p b.bytecode d xs →
      ∀ out : CoveredCycles.Result front pointer route cov xs,
        (out, d) ∈ configuredHonestOutputLanguage (CoveredCycles.routing p)
          (families p.frame).exitShape (CoveredCycles.gathers front pointer route cov xs) →
        Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
          (CoveredCycles.gathers front pointer route cov xs) out →
        (CoveredCycles.batches front fit pointer route cov cert access xs out).CompleteAt d) :
    ∀ obs ∈ support ((ReboundCoverage.bindCoverage front fit pointer route cert access seed).jointRunAux
      () d true), obs.2.2 = some obs.2.1.1 := by
  intro obs play
  obtain ⟨mid, hm, child, hc, rfl⟩ := (Choreo.mem_support_jointRunAux_bindPath_iff
    (p₂ := fun _ => (CoveredCycles.moves front).spec)
    (coverageProtocol b b.registration.endpointValues)
    (fun _ cov => CoveredCycles.afterCoverage front fit pointer route cov cert access seed)
    () d true obs).mp play
  obtain ⟨passed, kept, truth, _⟩ := gather_coverage_complete b d coverage mid hm
  have unit : mid.2.1.2 = () := Subsingleton.elim _ _
  rw [unit, passed, Option.isSome_some, kept] at hc
  let cov := mid.2.1.1.1
  let ctx := CoveredCycles.closing front pointer route cov
  obtain ⟨xs, replies, m, hs, tail, ht, result, same, _⟩ :=
    CrossingRegistration.ExchangeSupport.by_capacity p b.bytecode ctx
      (CoveredCycles.run front fit pointer route cov cert access seed)
      (AdmittedShape.coverage_active front pointer cov) (Batches.discard B ()) reads true child hc
  let source := (CoveredCycles.integer front fit pointer route cov xs).checked
  have valid := (Native.configured_input (CoveredCycles.routing p)
    (CoveredCycles.gathers front pointer route cov xs) front.front.slots d).mpr
      ⟨outer, residuals front pointer route d cov xs pointers live truth replies⟩
  obtain ⟨ok, honest, counted⟩ := Native.placed_run source front.front.slots d valid m hs
  have accepted : m.2.2.isSome = true := by
    rw [ok]
    rfl
  rw [accepted, same] at ht
  have actual : (m.2.1.1.1, d) ∈ configuredHonestOutputLanguage (CoveredCycles.routing p)
      (families p.frame).exitShape (CoveredCycles.gathers front pointer route cov xs) := by
    rw [← same]
    exact honest
  have complete := resume cov truth xs replies _ actual counted
  change child.2.2 = some child.2.1.1
  rw [result]
  exact complete (CoveredCycles.localTail front).spec
    (CoveredCycles.follows front fit pointer route cov cert access seed xs _) tail ht

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
