import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.RamBoundary
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedAppend
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Handoff
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.ErrorBound
import BinaryJoltQed.Piop.Keccak.Concrete.ProductSampler

/-!
# The Keccak GKR's errors under its ledger rows

The Keccak GKR's soundness certificate charges each challenge the error of the GKR's own
analysis (`Piop.Keccak.keccakGkrRoundError`). The verifier's grinding ledger charges each draw
the error of its row (`ledgerError`). This file shows that, with Rust's parameters, the ledger
charges at least the GKR's error at every challenge, so the native Keccak chain is certified at
the ledger's errors.

Draw by draw, with $q = 2^{128}$:
* the head: the GKR charges $(\mathrm{segLog} + 10)/q = 11/q$, the ledger $16/q$;
* the product point of each layer: the GKR charges $46/|S|$ for the product point set $S$, at
  least $2^{128} - 2^{64}$ elements, the ledger $46/(2^{128} - 2^{64})$;
* the layer rounds, $3/q$, and $\beta$, $2/q$, on both sides;
* the tail rounds: the GKR charges $2/q$, the ledger $2/q$ and $3/q$ on the last round of each
  slot window (`Ledger.Full.Window.selectorLoss`);
* the slice point $\rho$: $6/q$ on both sides.
No row charges less than the GKR's analysis.
`crates/binary-jolt-keccak/src/schedule.rs:67` (`challenge_policy`),
`crates/binary-jolt-keccak-gkr/src/schedule.rs:41` (`gkr_phases_with_ticks`)

## Main definitions

* `AllWide`: every draw of a protocol has more than one value.
* `ErrorsBelow`: errors at most the ledger's errors of some rows.

## Main statements

* `ErrorsBelow.append`, `ErrorsBelow.repeat`: the bound for protocols in sequence and for a
  repetition.
* `keccakGkr_errorsBelow`: the GKR's errors are at most its rows' errors.
* `nativeChain_errorsBelow`: the native chain's certified errors are at most its rows' errors.
* `nativeChain_checked_ledger`: the native chain is certified at the ledger's errors.
* `nativeChain_checked_ledger_of_records`: the same on the tables read from the records, with
  the RAM premises proved from them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open Piop.Keccak (Params OutputClaim Claims keccakTables keccakGkrProtocolSpec
  keccakGkrRoundError layerRoundError tailRoundError fieldShare)
open Piop.Keccak.Concrete (ghashParams productPoints_card packing_correct wordTailDefined
  wordsInjective)
open Piop.Keccak.Link (SplitTargets NativeOutputs RoutedClaim gkrShape CornerRecords
  RoutedClaimsHold SourcesName WrittenChainHolds)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open Ledger.Full (KeccakShape keccakHeadEvents keccakTailEvents keccakFinishEvents)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSources)
open scoped ENNReal

/-! ### Errors below the ledger's -/

/-- **Every draw of `p` has more than one value.** Then the ledger prices each draw, and its
error is the error of the row at the draw's position. -/
def AllWide (p : OracleProtocolSpec) : Prop :=
  ∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n)

namespace AllWide

/-- The empty protocol has no draw. -/
theorem done : AllWide OracleProtocolSpec.done := fun n => (show PEmpty from n.1).elim

/-- A prover message is no draw. -/
theorem message {X : Type} {rest : X → OracleProtocolSpec} (wide : ∀ x, AllWide (rest x)) :
    AllWide (OracleProtocolSpec.message X rest)
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨x, c⟩, h⟩ => wide x ⟨c, h⟩

/-- A challenge with more than one value, then a protocol whose draws have more than one. -/
theorem challenge {C : Type} {rest : OracleProtocolSpec} (many : ¬ Subsingleton C)
    (wide : AllWide rest) : AllWide (OracleProtocolSpec.challenge C rest)
  | ⟨.inl _, _⟩ => many
  | ⟨.inr ⟨_, c⟩, h⟩ => wide ⟨c, h⟩

/-- Protocols in sequence. -/
theorem append {p : OracleProtocolSpec} {q : FreeM.Path p → OracleProtocolSpec}
    (first : AllWide p) (rest : ∀ path, AllWide (q path)) : AllWide (p.append q) := by
  intro n
  change ¬ Subsingleton (Move oracleRoles _)
  rcases split : Node.appendSplit p q n.1 with m | ⟨path, m⟩
  · rw [position_of_split_left split]
    exact first ⟨m, owner_of_split_left n split⟩
  · rw [position_of_split_right split]
    exact rest path ⟨m, owner_of_split_right n split⟩

/-- A repetition. -/
theorem «repeat» {p : ℕ → OracleProtocolSpec} (each : ∀ i, AllWide (p i)) :
    ∀ (n : ℕ) {q : OracleProtocolSpec}, AllWide q → AllWide (Choreo.repeatProtocolSpec p n q)
  | 0, _, last => last
  | n + 1, _, last => AllWide.repeat each n (append (each n) fun _ => last)

end AllWide

/-- **The errors `ε` of `p` are at most the ledger's errors of the rows `e`**, at every draw. -/
def ErrorsBelow (p : OracleProtocolSpec) (ε : Errors p) (e : List Ledger.Full.Event) : Prop :=
  ∀ n, ε n ≤ ledgerError e p n

/-- **Combined errors grow with their parts.** -/
theorem combineDraw_mono :
    (p₁ : OracleProtocolSpec) → (p₂ : FreeM.Path p₁ → OracleProtocolSpec) →
    (ε₁ δ₁ : Errors p₁) → (ε₂ δ₂ : (path : FreeM.Path p₁) → Errors (p₂ path)) →
    (∀ c, ε₁ c ≤ δ₁ c) → (∀ path c, ε₂ path c ≤ δ₂ path c) →
    ∀ c, combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂ c ≤
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ δ₁ δ₂ c
  | .pure _, _, _, _, _, _, _, h₂, c => h₂ ⟨⟩ c
  | .liftBind _ _, _, _, _, _, _, h₁, _, ⟨.inl x, h⟩ => h₁ ⟨.inl x, h⟩
  | .liftBind _ next, p₂, ε₁, δ₁, ε₂, δ₂, h₁, h₂, ⟨.inr ⟨b, c⟩, h⟩ =>
    combineDraw_mono (next b) (fun path => p₂ ⟨b, path⟩)
      (fun c => ε₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun c => δ₁ ⟨.inr ⟨b, c.val⟩, c.property⟩)
      (fun path => ε₂ ⟨b, path⟩) (fun path => δ₂ ⟨b, path⟩)
      (fun _ => h₁ _) (fun _ => h₂ _) ⟨c, h⟩

/-- **The bound for protocols in sequence.** The rows `e₁` price `p` exactly. -/
theorem ErrorsBelow.append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} {ε₁ : Errors p}
    {ε₂ : (path : FreeM.Path p) → Errors (q path)} (exact : ExactlyPricedBy e₁ p)
    (first : ErrorsBelow p ε₁ e₁) (rest : ∀ path, ErrorsBelow (q path) (ε₂ path) e₂) :
    ErrorsBelow (p.append q) (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q ε₁ ε₂)
      (e₁ ++ e₂) := by
  intro n
  rw [← ledgerError_append q exact]
  exact combineDraw_mono p q _ _ _ _ first rest n

/-- **The bound for a repetition.** Copy `i` is exactly priced by `rows i`, and the rows of the
copies in order, then `e`, bound the repetition followed by `q`. -/
theorem ErrorsBelow.repeat {p : ℕ → OracleProtocolSpec} (rows : ℕ → List Ledger.Full.Event)
    (exact : ∀ i, ExactlyPricedBy (rows i) (p i)) :
    ∀ (n : ℕ) (f : (i : Fin n) → Errors (p i)), (∀ i : Fin n, ErrorsBelow (p i) (f i) (rows i)) →
    ∀ {q : OracleProtocolSpec} {g : Errors q} {e : List Ledger.Full.Event}, ErrorsBelow q g e →
      ErrorsBelow (Choreo.repeatProtocolSpec p n q)
        (Choreo.repeatNodes (M := fun _ => ℝ≥0∞) (roles := oracleRoles) n q f g)
        ((List.range n).flatMap rows ++ e)
  | 0, _, _, _, _, _, last => by simpa using last
  | n + 1, f, each, _, _, _, last => by
    have step := ErrorsBelow.repeat rows exact n (fun i => f i.castSucc)
      (fun i => each i.castSucc) (ErrorsBelow.append (exact n) (each (Fin.last n)) fun _ => last)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    exact step

/-- **A uniform bound.** Every draw of `p` has more than one value and errs at most `c`, and every
row node of `e` charges at least `c`. -/
theorem errorsBelow_of_rows {p : OracleProtocolSpec} {e : List Ledger.Full.Event} {ε : Errors p}
    {c : ℝ≥0∞} (priced : PricedBy e p) (wide : AllWide p)
    (rows : ∀ node ∈ ledgerNodes e, c ≤ node.charge.error) (le : ∀ n, ε n ≤ c) :
    ErrorsBelow p ε e := by
  intro n
  unfold ledgerError
  rw [ite_eq_right (wide n), List.getElem?_eq_getElem (priced n (wide n))]
  exact (le n).trans (rows _ (List.getElem_mem _))

/-- **Only the charges of the rows matter.** -/
theorem ErrorsBelow.of_charges {p : OracleProtocolSpec} {ε : Errors p}
    {e e' : List Ledger.Full.Event}
    (same : (ledgerNodes e).map (·.charge) = (ledgerNodes e').map (·.charge))
    (below : ErrorsBelow p ε e) : ErrorsBelow p ε e' := by
  have errors : (ledgerNodes e).map (·.charge.error) = (ledgerNodes e').map (·.charge.error) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map Ledger.Full.Charge.error) same
  intro n
  refine (below n).trans (le_of_eq ?_)
  simp only [ledgerError, ← List.getElem?_map, errors]

/-- Rows with the same charges have as many nodes. -/
theorem length_ledgerNodes_of_charges {e e' : List Ledger.Full.Event}
    (same : (ledgerNodes e).map (·.charge) = (ledgerNodes e').map (·.charge)) :
    (ledgerNodes e).length = (ledgerNodes e').length := by
  simpa only [List.length_map] using congrArg List.length same

/-! ### The rows of the Keccak GKR -/

/-- A node of loss at least `d` over the whole field charges at least `d / q`. -/
theorem fieldShare_le_binary {d k : ℕ} (h : d ≤ k) :
    fieldShare F128 d ≤ (Ledger.Full.Charge.base (.binary k)).error :=
  ENNReal.div_le_div_right (Nat.cast_le.2 h) _

/-- **Every round of a window of degrees at least `d` charges at least `d / q`.** -/
theorem fieldShare_le_of_mem_sumcheck {w : Ledger.Full.Window} {d : ℕ}
    (degrees : ∀ x ∈ w.degrees, d ≤ x) {node : Ledger.Full.Node}
    (mem : node ∈ ledgerNodes (Ledger.Full.sumcheck w)) :
    fieldShare F128 d ≤ node.charge.error := by
  unfold Ledger.Full.sumcheck at mem
  split_ifs at mem
  · exact absurd mem List.not_mem_nil
  · simp only [ledgerNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Ledger.Full.Event.nodes, Ledger.Full.Window.nodes, List.mem_map] at mem
    obtain ⟨⟨x, i⟩, mem, rfl⟩ := mem
    exact fieldShare_le_binary ((degrees x (List.fst_mem_of_mem_zipIdx mem)).trans
      (Nat.le_add_right _ _))

/-- **A window of a layer charges its degree at every round.** A layer window has no selector
loss. -/
theorem charges_layerWindow (layer n d : ℕ) :
    (ledgerNodes (Ledger.Full.sumcheck ⟨.keccakLayer layer, List.replicate n d⟩)).map
      (·.charge) = List.replicate n (.base (.binary d)) := by
  unfold Ledger.Full.sumcheck
  split_ifs with empty
  · rw [List.isEmpty_iff, List.replicate_eq_nil_iff] at empty
    subst empty
    rfl
  · simp only [ledgerNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Ledger.Full.Event.nodes, Ledger.Full.Window.nodes, List.map_map]
    refine List.eq_replicate_iff.2 ⟨by simp, fun c mem => ?_⟩
    obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 mem
    obtain rfl : x = d := List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hx)
    rfl

/-- **Sum-check rounds under a window.** The window has one node per round, each charging at
least `d / q`, and each round errs at most `d / q`. -/
theorem rounds_errorsBelow (M : Type) {n d : ℕ} {w : Ledger.Full.Window}
    (count : w.degrees.length = n) (degrees : ∀ x ∈ w.degrees, d ≤ x)
    {ε : Errors (Piop.Keccak.roundsProtocolSpec M F128 n)} (le : ∀ c, ε c ≤ fieldShare F128 d) :
    ErrorsBelow _ ε (Ledger.Full.sumcheck w) :=
  errorsBelow_of_rows
    (rounds_pricedByNodeCount M n _ ((length_ledgerNodes_sumcheck w).trans count)).priced
    (AllWide.repeat (fun _ => AllWide.message fun _ =>
      AllWide.challenge (not_subsingleton F128) AllWide.done) n AllWide.done)
    (fun _ mem => fieldShare_le_of_mem_sumcheck degrees mem) le

/-- **A message, then one draw from a set of more than one value**, under one row that charges
at least `c`. -/
theorem messageDraw_errorsBelow {X C : Type} (many : ¬ Subsingleton C)
    {e : List Ledger.Full.Event} {node : Ledger.Full.Node} (nodes : ledgerNodes e = [node])
    {ε : Errors (OracleProtocolSpec.message X fun _ =>
      OracleProtocolSpec.challenge C OracleProtocolSpec.done)}
    {c : ℝ≥0∞} (le : ∀ n, ε n ≤ c) (charge : c ≤ node.charge.error) : ErrorsBelow _ ε e :=
  errorsBelow_of_rows
    ((PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge many PricedByNodeCount.done) e (by rw [nodes]; rfl)).priced
    (AllWide.message fun _ => AllWide.challenge many AllWide.done)
    (fun _ mem => by rw [nodes, List.mem_singleton] at mem; rw [mem]; exact charge) le

/-- The product point set of Rust's parameters has more than one element. -/
theorem not_subsingleton_productPoints : ¬ Subsingleton ghashParams.productPoints := by
  intro single
  obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.1
    (lt_of_lt_of_le (by norm_num) productPoints_card)
  exact ne (congrArg Subtype.val (single.elim ⟨a, ha⟩ ⟨b, hb⟩))

/-- **The product point costs at most its row.** The GKR charges $46/|S|$, the row
$46/(q - 2^{64})$, and $|S| \ge 2^{128} - 2^{64}$.
`crates/binary-jolt-keccak/src/schedule.rs:70` (`challenge_policy`) -/
theorem productError_le_row :
    ((ghashParams.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (ghashParams.productPoints.card : ℝ≥0∞) ≤
      (Ledger.Full.Charge.subfieldFree 46).error := by
  refine Piop.Keccak.ghash_productError_le.trans (le_of_eq ?_)
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  show _ = (46 : ℕ) / (Ledger.fieldSize - 2 ^ 64)
  rw [Ledger.fieldSize, show Fintype.card BF128Ghash.ConcreteBF128Ghash = 2 ^ 128 from card,
    Piop.Keccak.productPointCount, ENNReal.natCast_sub]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

variable {O : OracleBundle} (keccak : KeccakShape)

/-- **The head costs at most its row**: $(\mathrm{segLog} + 10)/q = 11/q$ against $16/q$. -/
theorem head_errorsBelow :
    ErrorsBelow (Piop.Keccak.headProtocolSpec (gkrShape keccak) F128)
      (fun _ => fieldShare F128 ((gkrShape keccak).segLog + 10)) keccakHeadEvents := by
  have slot := Piop.Keccak.Link.gkrShape_slotLog keccak
  simp only [Piop.Keccak.Shape.slotLog] at slot
  have many : ¬ Subsingleton (Piop.Keccak.HeadChallenges (gkrShape keccak) F128) := by
    intro single
    have lanes := congrArg (fun x : Piop.Keccak.HeadChallenges (gkrShape keccak) F128 => x.2 0)
      (single.elim (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 1))
    exact zero_ne_one lanes
  refine errorsBelow_of_rows (keccakHead_exactlyPricedBy keccak).priced
    (AllWide.challenge many AllWide.done) (c := fieldShare F128 16) ?_
    fun _ => ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _
  intro node mem
  rw [show ledgerNodes keccakHeadEvents = [⟨.draw .keccakInitial, .base (.binary 16)⟩] from rfl,
    List.mem_singleton] at mem
  rw [mem]
  exact fieldShare_le_binary le_rfl

/-- **Each layer costs at most its rows.** The product point, the `yVars` and 11 rounds of one
window, then `β`. -/
theorem layer_errorsBelow (layer : ℕ) :
    ErrorsBelow (Piop.Keccak.layerProtocolSpec ghashParams (gkrShape keccak))
      (layerRoundError ghashParams (gkrShape keccak)) (keccak.layerEvents layer) := by
  have rounds := gkrShape_yVars_add_localVars keccak
  let window := fun n => Ledger.Full.sumcheck ⟨.keccakLayer layer, List.replicate n 3⟩
  have product : PricedByNodeCount 1 (Piop.Keccak.openLayerProtocolSpec ghashParams) :=
    PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge not_subsingleton_productPoints PricedByNodeCount.done
  have pack := rounds_pricedByNodeCount (Fin 2 → F128) (gkrShape keccak).yVars
  have position := rounds_pricedByNodeCount (Fin 3 → F128) Piop.Keccak.localVars
  have split : ErrorsBelow _ (layerRoundError ghashParams (gkrShape keccak))
      (Ledger.Full.keccakProductEvents layer false ++ (window (gkrShape keccak).yVars ++
        (window Piop.Keccak.localVars ++ Ledger.Full.keccakBetaEvents layer))) :=
    ErrorsBelow.append (product _ rfl)
      (messageDraw_errorsBelow not_subsingleton_productPoints rfl (fun _ => le_rfl)
        productError_le_row) fun _ =>
    ErrorsBelow.append (pack _ ((length_ledgerNodes_sumcheck _).trans (List.length_replicate ..)))
      (rounds_errorsBelow _ (List.length_replicate ..)
        (fun _ mem => (List.eq_of_mem_replicate mem).ge) fun _ => le_rfl) fun _ =>
    ErrorsBelow.append
      (position _ ((length_ledgerNodes_sumcheck _).trans (List.length_replicate ..)))
      (rounds_errorsBelow _ (List.length_replicate ..)
        (fun _ mem => (List.eq_of_mem_replicate mem).ge) fun _ => le_rfl) fun _ =>
    messageDraw_errorsBelow (not_subsingleton F128) rfl (fun _ => le_rfl)
      (fieldShare_le_binary le_rfl)
  have halves : List.replicate keccak.layerRounds (Ledger.Full.Charge.base (.binary 3)) =
      List.replicate (gkrShape keccak).yVars (.base (.binary 3)) ++
        List.replicate Piop.Keccak.localVars (.base (.binary 3)) := by
    rw [← rounds, List.replicate_add]
  refine split.of_charges ?_
  simp only [KeccakShape.layerEvents, ledgerNodes_append, List.map_append, window,
    charges_layerWindow]
  rw [halves]
  simp only [List.append_assoc]
  rfl

/-- **The tail costs at most its rows.** The middle slot window, the middle word, then the input
window as 4 low rounds and 6 slot rounds, then `ρ`. Each slot window charges $3/q$ on its last
round where the GKR charges $2/q$. -/
theorem tail_errorsBelow :
    ErrorsBelow (Piop.Keccak.tailProtocolSpec (gkrShape keccak) F128)
      (tailRoundError (gkrShape keccak)) keccakTailEvents := by
  have slot := Piop.Keccak.Link.gkrShape_slotLog keccak
  have middle : (gkrShape keccak).middleRoundCount = 6 := by
    have two : 1 < (gkrShape keccak).segments := by
      show 1 < 24 / 12
      decide
    rw [Piop.Keccak.Shape.middleRoundCount, ite_eq_left two, slot]
  let window := fun (stage : Ledger.Full.Stage) n =>
    Ledger.Full.sumcheck ⟨stage, List.replicate n 2⟩
  have twos : ∀ (stage : Ledger.Full.Stage) n, ∀ x ∈ (⟨stage, List.replicate n 2⟩ :
      Ledger.Full.Window).degrees, 2 ≤ x := fun _ _ _ mem => (List.eq_of_mem_replicate mem).ge
  have count : ∀ (stage : Ledger.Full.Stage) n m, n = m →
      (ledgerNodes (window stage n)).length = m := fun _ _ _ eq =>
    (length_ledgerNodes_sumcheck _).trans ((List.length_replicate ..).trans eq)
  have word : PricedByNodeCount (0 + 0)
      (Piop.Keccak.middleWordProtocolSpec (gkrShape keccak) F128) :=
    PricedByNodeCount.append (values_pricedByNodeCount _) fun _ => PricedByNodeCount.done
  have split : ErrorsBelow _ (tailRoundError (gkrShape keccak))
      (window .keccakMiddle 6 ++ ([.absorb .keccakMiddleWord, .check .keccakMiddle] ++
        (window (.keccakLayer 0) 4 ++ (window .keccakInputs 6 ++
          [.absorb .keccakSlices, .check .keccakInput,
            .row ⟨.keccakSlices, 6, 6, .field⟩])))) :=
    ErrorsBelow.append (rounds_pricedByNodeCount _ _ _ (count _ _ _ middle.symm))
      (rounds_errorsBelow _ ((List.length_replicate ..).trans middle.symm) (twos _ _)
        fun _ => le_rfl) fun _ =>
    ErrorsBelow.append (word _ rfl) (fun _ => zero_le) fun _ =>
    ErrorsBelow.append (rounds_pricedByNodeCount _ _ _ (count _ _ _ rfl))
      (rounds_errorsBelow _ (List.length_replicate ..) (twos _ _) fun _ => le_rfl) fun _ =>
    ErrorsBelow.append (rounds_pricedByNodeCount _ _ _ (count _ _ _ slot.symm))
      (rounds_errorsBelow _ ((List.length_replicate ..).trans slot.symm) (twos _ _)
        fun _ => le_rfl) fun _ =>
    messageDraw_errorsBelow (fun single => absurd ((subsingleton_vector_iff F128 6).1 single)
        (by decide)) rfl (fun _ => le_rfl) (fieldShare_le_binary le_rfl)
  refine split.of_charges ?_
  rfl

/-- **The Keccak GKR's errors are at most its rows' errors**, with Rust's parameters, at every
challenge. -/
theorem keccakGkr_errorsBelow :
    ErrorsBelow (keccakGkrProtocolSpec ghashParams (gkrShape keccak))
      (keccakGkrRoundError ghashParams (gkrShape keccak)) (keccakGkrRows keccak) := by
  have points : 1 < ghashParams.productPoints.card :=
    lt_of_lt_of_le (by norm_num) productPoints_card
  have layers := ErrorsBelow.repeat
    (p := fun _ => Piop.Keccak.layerProtocolSpec ghashParams (gkrShape keccak))
    keccak.layerEvents (keccakLayer_exactlyPricedBy ghashParams points keccak)
    Ledger.Full.keccakDepth (fun _ => layerRoundError ghashParams (gkrShape keccak))
    (fun i => layer_errorsBelow keccak i) (tail_errorsBelow keccak)
  unfold keccakGkrRows keccakGkrRoundError
  rw [List.append_assoc]
  exact ErrorsBelow.append (keccakHead_exactlyPricedBy keccak) (head_errorsBelow keccak) fun _ =>
    ErrorsBelow.append (e₁ := []) (values_pricedByNodeCount _ [] rfl) (fun _ => zero_le)
      fun _ => layers

/-! ### The native chain at the ledger's errors -/

/-- **The native chain's certified errors are at most its rows' errors.** The routing, the
statement and the RAM draw are priced by their own rows, the GKR by `keccakGkr_errorsBelow`, and
the finish draws nothing. The rows are `KeccakParts.nativeEvents`. -/
theorem nativeChain_errorsBelow :
    ErrorsBelow (nativeChainSpec keccak ghashParams)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakRoutingProtocolSpec keccak) _
        (ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakStatementProtocolSpec keccak) _
            (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) fun _ =>
              afterStatementError keccak ghashParams)
      (keccak.nativeEvents ++ keccak.ramEvents) := by
  have points : 1 < ghashParams.productPoints.card :=
    lt_of_lt_of_le (by norm_num) productPoints_card
  rw [nativeEvents_eq]
  simp only [List.append_assoc]
  exact ErrorsBelow.append (keccakRouting_exactlyPricedBy keccak) (fun _ => le_rfl) fun _ =>
    ErrorsBelow.append (keccakStatement_exactlyPricedBy keccak) (fun _ => le_rfl) fun _ =>
      ErrorsBelow.append (keccakGkr_exactlyPricedBy ghashParams points keccak)
        (keccakGkr_errorsBelow keccak) fun _ =>
        ErrorsBelow.append (keccakFinish_exactlyPricedBy keccak) (fun _ => zero_le) fun _ =>
          fun _ => le_rfl

/-- **The native Keccak chain is certified at the ledger's errors.** This is
`nativeChain_checked` with Rust's parameters, its errors raised to the errors of the chain's
ledger rows (`nativeChain_errorsBelow`): the native rows, then the RAM row. No row charges less
than the GKR's own analysis, so nothing is lost but the slack of the head, the product point and
the selector rounds.

The premises are those of `nativeChain_checked`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181` (`read_body`) -/
theorem nativeChain_checked_ledger (hwords : ghashParams.WordsInjective)
    (hcorrect : ghashParams.rmfe.Correct)
    (htail : ghashParams.WordTailDefined) (tables : Fin keccak.partitions.length → RecordTable)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (routedHold : List (RoutedClaim keccak) → Prop) (d : O.Data)
    (bridge : TailCertifiesSegments keccak tables ghashParams routedHold view sources d)
    (output : OutputHalfWritten keccak tables ghashParams routedHold view sources d) :
    Checked (nativeChain keccak ghashParams view tables honestOutputs honestSplit) d
      (Piop.Keccak.Link.WrittenChainHolds keccak (view.f d))
      (fun out _ => RoutedDrawCloses logT sources other routedHold out (d, view.f d))
      (ledgerError (keccak.nativeEvents ++ keccak.ramEvents)
        (nativeChainSpec keccak ghashParams)) :=
  checked_of_errors_le
    (nativeChain_checked keccak tables ghashParams hwords hcorrect htail view honestOutputs
      honestSplit logT sources other routedHold d bridge output)
    (nativeChain_errorsBelow keccak)

/-- **The native Keccak chain is certified from the records at the ledger's errors.** This is
`nativeChain_checked_ledger` on the tables read from the records and the RAM
(`CornerRecords.readView`), with both RAM premises proved from the records
(`TailCertifiesSegments.of_reads`, `OutputHalfWritten.of_tables_ghash`) and every premise on the
field and the packing proved. Its scope is that of `nativeChain_checked_ghash`: an active chain
with at least one occupied partition (`nonempty`) and the corner records `g` taken as inputs,
not recovered from the checkpoint and flag tables. Relative to those records the remaining RAM
condition is `named`: the RAM sources name the records' port words.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`) -/
theorem nativeChain_checked_ledger_of_records {entries : RecordEntries}
    (g : CornerRecords keccak entries) (nonempty : keccak.partitions ≠ [])
    (ramAt : ℕ → Ports.Ram)
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (d : O.Data)
    (named : SourcesName keccak g.tables g.records ramAt sources (d, g.readTables ramAt)) :
    Checked (nativeChain keccak ghashParams (g.readView O ramAt) g.tables honestOutputs
        honestSplit) d
      (WrittenChainHolds keccak (g.readTables ramAt))
      (fun out _ => RoutedDrawCloses logT sources other (RoutedClaimsHold g) out
        (d, g.readTables ramAt))
      (ledgerError (keccak.nativeEvents ++ keccak.ramEvents)
        (nativeChainSpec keccak ghashParams)) :=
  nativeChain_checked_ledger keccak wordsInjective packing_correct wordTailDefined g.tables
    (g.readView O ramAt) honestOutputs honestSplit logT sources other (RoutedClaimsHold g) d
    (TailCertifiesSegments.of_reads g nonempty ramAt (g.readView O ramAt) sources d named rfl)
    (OutputHalfWritten.of_tables_ghash g ramAt (g.readView O ramAt) sources d named
      (g.readTables_written ramAt))

end BinaryJoltQed.Piop.Composition.Full.Spine
