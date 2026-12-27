import BinaryJoltQed.Piop.Composition.Full.Instances.Plain
import BinaryJoltQed.Piop.Composition.Full.HeadlineCorollaries
import BinaryJoltQed.Piop.Composition.Full.PlainShapes
import BinaryJoltQed.Piop.Composition.Epoch1.Path

/-!
# The path bound of today's protocol as full protocol parts

At a plain shape the parts `plainParts` run the epoch-1 wire after the sheet message, priced by
the full ledger at the joint span map `jointSpanFrom 0 J k`. The full ledger is the compressed
ledger of epoch 1 with the family rows of the joint draw put back after the native row
(`PlainLedger.jointRows`): `pre`, the native row, `family`, `post` against `pre`, the native row,
`post`. The joint span map reads exactly that difference. A priced draw at position `i` takes
* row `i` of the full ledger, which is row `i` of the compressed ledger, when `i < J`;
* the native row and the `family` rows when `i = J`: the joint draw;
* row `i + |family|` of the full ledger, which is row `i` of the compressed ledger, when `i > J`.

So each challenge's error at the span map is its epoch-1 error, plus the family rows' errors at
the joint draw (`atNode_le_spanPrice`). The epoch-1 wire fits the compressed ledger
(`compressedNodes_fits`), so every run of rows lies inside the full ledger
(`plainParts_spanPricedBy`), and a path sum is a prefix sum of the full ledger
(`sum_spanLedgerError_le`). That gives the path bound at the full ledger total, which at a plain
shape is the epoch-1 total (`FullProtocolParts.total_of_plain`).

## Main results

* `phasePosition_eq_challengeIndex`: the epoch-1 position of a challenge is its priced-draw index.
* `atNode_le_spanPrice`: the epoch-1 error is at most the error at the joint span map.
* `plainParts_spanPricedBy`: at a plain shape the full ledger prices the parts' wire at their span.
* `plainParts_wire_none`: where the statement map is `none`, the wire has no move.
* `plainParts_pathErrorLeAt`, `plainParts_fullPathErrorLe`: the path bound, with no premise on
  the statement map.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor PFunctor.FreeM Interaction.TwoParty.Lens
open scoped ENNReal
open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open Schedule (PlainShape DerivedFacts Extensions Step fullStep fullWire guardedStep stageStep)
open BinaryJoltQed.Piop.Composition.Epoch1

/-- **The epoch-1 position of a challenge is its priced-draw index**: both count the challenges
with more than one value above it on its path. -/
theorem phasePosition_eq_challengeIndex {p : OracleProtocolSpec}
    (u : Choreo.UniformChallenges p) (c : ChallengeNode oracleRoles p) :
    phasePosition u c = challengeIndex oracleRoles p c.1 := by
  induction u with
  | done => exact c.val.elim
  | message X _ ih =>
    rcases c with ⟨_ | ⟨x, c⟩, h⟩
    · exact nomatch h
    · exact (ih x ⟨c, h⟩).trans (by
        change _ = drawWidth oracleRoles (OraclePos.message X) + _
        rw [drawWidth_message, Nat.zero_add])
  | oracle X J _ ih =>
    rcases c with ⟨_ | ⟨⟨⟩, c⟩, h⟩
    · exact nomatch h
    · exact (ih ⟨c, h⟩).trans (by
        change _ = drawWidth oracleRoles (OraclePos.oracle X J) + _
        rw [drawWidth, ite_eq_right fun sender => nomatch sender.1]
        exact (Nat.zero_add _).symm)
  | challenge X _ ih =>
    rcases c with ⟨_ | ⟨⟨⟩, c⟩, h⟩
    · rfl
    · change _ + _ = drawWidth oracleRoles (OraclePos.challenge X) + _
      rw [drawWidth_challenge, ih ⟨c, h⟩]

/-- A wire that fits a list of rows has each priced draw's index inside the list. -/
theorem challengeIndex_lt_of_fits {p q : OracleProtocolSpec} (same : p = q)
    (u : Choreo.UniformChallenges q) {ns : List Ledger.Epoch1.Node} (fit : PathBudget.Fits u ns)
    (c : ChallengeNode oracleRoles p)
    (priced : ¬ Subsingleton ((challengeSpec oracleRoles p).Range c)) :
    challengeIndex oracleRoles p c.1 < ns.length := by
  subst same
  rw [← phasePosition_eq_challengeIndex u c]
  exact (PathBudget.fits_iff u ns).1 fit c priced

/-- **The epoch-1 wire after the sheet message fits the compressed ledger.** -/
theorem compressedNodes_fits (s : Spec.Epoch1.Shape) :
    PathBudget.Fits (PublicVerifier.restUniform s).uniform (compressedNodes s) := by
  unfold compressedNodes
  split_ifs with off
  · exact PathBound.unreserved_fits off
  · exact PathBound.reserved_public_fits off

/-! ### The joint span map -/

section Span

variable (base J f : ℕ)

/-- Below a move, the joint span map is the joint span map of the child, from the position
after the move. -/
private theorem jointSpanFrom_child {a : OraclePoly.A}
    {next : OraclePoly.B a → OracleProtocolSpec} (b : OraclePoly.B a) (k : ℕ) :
    (fun m => jointSpanFrom base J k (.liftBind a next) (.inr ⟨b, m⟩)) =
      jointSpanFrom (base + drawWidth oracleRoles a) J k (next b) := by
  funext m
  change (if unitSpan oracleRoles (next b) m = 1 ∧
      base + (drawWidth oracleRoles a + challengeIndex oracleRoles (next b) m) = J then k
    else unitSpan oracleRoles (next b) m) = _
  rw [← Nat.add_assoc]
  rfl

/-- A move takes at most one row. -/
private theorem drawWidth_le_one {a : OraclePoly.A} : drawWidth oracleRoles a ≤ 1 := by
  unfold drawWidth
  split_ifs <;> omega

/-- **The rows above a node at the joint span map.** They are the node's index, plus the
`f` extra rows of the joint draw when the joint draw lies above the node. -/
theorem spanOffset_jointSpanFrom :
    ∀ (p : OracleProtocolSpec) (base : ℕ) (n : Interactive.Node p),
      spanOffset p (jointSpanFrom base J (f + 1) p) n = challengeIndex oracleRoles p n +
        if base ≤ J ∧ J < base + challengeIndex oracleRoles p n then f else 0
  | .pure _, _, n => n.elim
  | .liftBind _ _, base, .inl _ => by
    change 0 = 0 + if base ≤ J ∧ J < base + 0 then f else 0
    rw [ite_eq_right (show ¬(base ≤ J ∧ J < base + 0) by omega)]
  | .liftBind a next, base, .inr ⟨b, m⟩ => by
    have ih := spanOffset_jointSpanFrom (next b) (base + drawWidth oracleRoles a) m
    change (if drawWidth oracleRoles a = 1 ∧ base + 0 = J then f + 1
          else drawWidth oracleRoles a) +
        spanOffset (next b) (fun m => jointSpanFrom base J (f + 1) (.liftBind a next)
          (.inr ⟨b, m⟩)) m =
      drawWidth oracleRoles a + challengeIndex oracleRoles (next b) m +
        if base ≤ J ∧
          J < base + (drawWidth oracleRoles a + challengeIndex oracleRoles (next b) m)
        then f else 0
    rw [jointSpanFrom_child, ih]
    have one := drawWidth_le_one (a := a)
    generalize drawWidth oracleRoles a = d at one ⊢
    generalize challengeIndex oracleRoles (next b) m = i
    by_cases root : d = 1 ∧ base + 0 = J
    · rw [ite_eq_left root]
      by_cases below : base + d ≤ J ∧ J < base + d + i
      · omega
      · rw [ite_eq_right below]
        by_cases above : base ≤ J ∧ J < base + (d + i)
        · rw [ite_eq_left above]
          omega
        · omega
    · rw [ite_eq_right root]
      by_cases below : base + d ≤ J ∧ J < base + d + i
      · rw [ite_eq_left below, ite_eq_left (show base ≤ J ∧ J < base + (d + i) by omega)]
        omega
      · rw [ite_eq_right below]
        by_cases above : base ≤ J ∧ J < base + (d + i)
        · omega
        · simp only [ite_eq_right above, Nat.add_zero]

/-- A priced draw takes the joint rows at position `J` and one row elsewhere. -/
theorem jointSpanFrom_of_priced {p : OracleProtocolSpec} (k : ℕ) (c : ChallengeNode oracleRoles p)
    (priced : ¬ Subsingleton ((challengeSpec oracleRoles p).Range c)) :
    jointSpanFrom base J k p c.1 =
      if base + challengeIndex oracleRoles p c.1 = J then k else 1 := by
  unfold jointSpanFrom
  rw [unitSpan_of_priced c priced]
  simp only [true_and]

/-- The joint span map gives a row to the priced draws and to nothing else. -/
theorem validSpan_jointSpanFrom (p : OracleProtocolSpec) {k : ℕ} (hk : k ≠ 0) :
    ValidSpan oracleRoles p (jointSpanFrom base J k p) := fun n => by
  change (if unitSpan oracleRoles p n = 1 ∧ base + challengeIndex oracleRoles p n = J then k
    else unitSpan oracleRoles p n) = 0 ↔ _
  by_cases h : unitSpan oracleRoles p n = 1 ∧ base + challengeIndex oracleRoles p n = J
  · rw [ite_eq_left h, h.1]
    exact ⟨fun zero => absurd zero hk, fun zero => absurd zero one_ne_zero⟩
  · rw [ite_eq_right h]

end Span

/-! ### The compressed ledger against the full ledger -/

section Rows

variable {pre family post : List Ledger.Epoch1.Node} {native : Ledger.Epoch1.Node}

/-- A run of full nodes from epoch-1 nodes costs the errors of the epoch-1 nodes. -/
private theorem spanCost_ofBase (L : List Ledger.Epoch1.Node) (o k : ℕ) :
    spanCost (L.map Ledger.Full.Node.ofBase) o k =
      if o + k ≤ L.length then (((L.drop o).take k).map (·.price.error)).sum else ⊤ := by
  unfold spanCost
  rw [List.length_map, ← List.map_drop, ← List.map_take, List.map_map]
  rfl

/-- Row `i` of a list after `pre` and `l` rows: the head of the rest is row `pre.length`. -/
private theorem getElem?_after (l : List Ledger.Epoch1.Node) (t : ℕ) :
    (pre ++ native :: (family ++ l))[pre.length + 1 + t + family.length]? = l[t]? := by
  rw [List.getElem?_append_right (show pre.length ≤ pre.length + 1 + t + family.length by omega),
    show pre.length + 1 + t + family.length - pre.length = family.length + t + 1 by omega,
    List.getElem?_cons_succ,
    List.getElem?_append_right (show family.length ≤ family.length + t by omega),
    show family.length + t - family.length = t by omega]

/-- **The epoch-1 cost of each position against the full cost at the joint span.** -/
private theorem lookup_le_spanCost (i : ℕ) :
    PathBudget.lookup (pre ++ native :: post) i ≤
      spanCost ((pre ++ native :: (family ++ post)).map Ledger.Full.Node.ofBase)
        (i + if 0 ≤ pre.length ∧ pre.length < 0 + i then family.length else 0)
        (if 0 + i = pre.length then family.length + 1 else 1) := by
  unfold PathBudget.lookup
  rcases lt_trichotomy i pre.length with lt | rfl | gt
  · rw [ite_eq_right (show ¬(0 ≤ pre.length ∧ pre.length < 0 + i) by omega),
      ite_eq_right (show ¬(0 + i = pre.length) by omega), Nat.add_zero, spanCost_one,
      List.getElem?_map,
      List.getElem?_append_left lt, List.getElem?_append_left lt, Option.map_map]
    rfl
  · rw [ite_eq_right (show ¬(0 ≤ pre.length ∧ pre.length < 0 + pre.length) by omega),
      ite_eq_left (show 0 + pre.length = pre.length by omega), Nat.add_zero, spanCost_ofBase,
      ite_eq_left (show pre.length + (family.length + 1) ≤
        (pre ++ native :: (family ++ post)).length by
        simp only [List.length_append, List.length_cons]; omega),
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      List.drop_left, List.take_succ_cons, List.take_left]
    simp only [Option.map_some, Option.getD_some, List.map_cons, List.sum_cons]
    exact le_self_add
  · obtain ⟨t, rfl⟩ : ∃ t, i = pre.length + 1 + t := ⟨i - pre.length - 1, by omega⟩
    rw [ite_eq_left (show 0 ≤ pre.length ∧ pre.length < 0 + (pre.length + 1 + t) by omega),
      ite_eq_right (show ¬(0 + (pre.length + 1 + t) = pre.length) by omega), spanCost_one,
      List.getElem?_map, getElem?_after,
      List.getElem?_append_right (show pre.length ≤ pre.length + 1 + t by omega),
      show pre.length + 1 + t - pre.length = t + 1 by omega, List.getElem?_cons_succ,
      Option.map_map]
    rfl

variable {p : OracleProtocolSpec} {J k : ℕ} {ns : List Ledger.Full.Node}

/-- **The epoch-1 error of each challenge is at most its error at the joint span map.** The full
nodes `ns` are the compressed nodes with the family rows after the native row; the joint draw sits
at the native row's position `J` and takes `k` rows: the native row and the family rows. The two
errors agree everywhere but at the joint draw, where the span error adds the family rows. -/
theorem atNode_le_spanPrice (u : Choreo.UniformChallenges p) (hJ : J = pre.length)
    (hk : k = family.length + 1)
    (hns : ns = (pre ++ native :: (family ++ post)).map Ledger.Full.Node.ofBase)
    (c : ChallengeNode oracleRoles p) :
    PathBudget.atNode u (pre ++ native :: post) c ≤ spanPrice ns p (jointSpanFrom 0 J k p) c := by
  subst hJ hk hns
  unfold PathBudget.atNode PathBudget.onDraw spanPrice
  split_ifs with single
  · exact le_rfl
  · rw [phasePosition_eq_challengeIndex, spanOffset_jointSpanFrom,
      jointSpanFrom_of_priced _ _ _ c single]
    exact lookup_le_spanCost _

/-- **Each priced draw's run of full rows lies inside the full ledger** when its index lies
inside the compressed ledger. -/
theorem jointSpanFrom_fits (hJ : J = pre.length) (hk : k = family.length + 1)
    (hns : ns = (pre ++ native :: (family ++ post)).map Ledger.Full.Node.ofBase)
    (c : ChallengeNode oracleRoles p)
    (priced : ¬ Subsingleton ((challengeSpec oracleRoles p).Range c))
    (lt : challengeIndex oracleRoles p c.1 < (pre ++ native :: post).length) :
    spanOffset p (jointSpanFrom 0 J k p) c.1 + jointSpanFrom 0 J k p c.1 ≤ ns.length := by
  subst hJ hk hns
  rw [spanOffset_jointSpanFrom, jointSpanFrom_of_priced _ _ _ c priced]
  simp only [List.length_map, List.length_append, List.length_cons] at lt ⊢
  split_ifs <;> omega

end Rows

/-! ### The parts -/

variable (toEpoch1 : ∀ s : Shape, Option (PublicStatement s → Spec.Epoch1.Instance s.core))
  (cursor : Integer.LaneCursor) {s : Shape} {f : PublicStatement s → Spec.Epoch1.Instance s.core}

/-- A protocol with no move has no challenge. -/
theorem ChallengeNode.elim_done {p : OracleProtocolSpec} (h : p = OracleProtocolSpec.done)
    (c : ChallengeNode oracleRoles p) : False := by
  subst h
  exact c.val.elim

/-- **Where the statement map is `none`, the parts' body is the empty step.** Every host stage of
`silentBatches` and every extension stage of the plain parts is the empty step, whatever the
stage conditions. -/
theorem fullStep_silent (facts : DerivedFacts)
    (ext : Extensions (PlainRoute × PublicStatement s) (committedBundle s) Unit)
    (empty : ∀ st, ext st = Step.pass) : fullStep facts s (silentBatches s) ext = Step.pass := by
  apply Step.chain_eq_pass
  intro a mem
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 mem
  have pass : stageStep (silentBatches s) ext st = Step.pass := by
    unfold stageStep
    split
    · exact empty st
    · cases st <;> rfl
  rw [guardedStep, pass]
  exact Step.when_pass _

/-- **Where the statement map is `none`, the parts' wire has no move**, at every shape. -/
theorem plainParts_wire_none (hs : toEpoch1 s = none) :
    (plainParts toEpoch1 cursor).wire s = .done := by
  have hb : (plainParts toEpoch1 cursor).batches s = silentBatches s := by
    simp only [plainParts, hs]
  change fullWire s.derivedFacts s ((plainParts toEpoch1 cursor).batches s)
    ((plainParts toEpoch1 cursor).extensions s) = _
  generalize (plainParts toEpoch1 cursor).batches s = B at hb ⊢
  subst hb
  exact congrArg (fun X : Step _ _ _ => X.wire OracleProtocolSpec.done)
    (fullStep_silent s.derivedFacts _ fun _ => rfl)

/-- **Where the statement map is `none`, the full ledger prices the parts' wire**: the wire has
no challenge. -/
theorem plainParts_spanPricedBy_none (hs : toEpoch1 s = none) :
    SpanPricedBy ((plainParts toEpoch1 cursor).ledger s).schedule
      ((plainParts toEpoch1 cursor).wire s)
      ((plainParts toEpoch1 cursor).wireSpan s) :=
  ⟨validSpan_jointSpanFrom _ _ _ (by rw [length_ledgerNodes_reductionLeadEvents]; omega),
    fun c _ => (ChallengeNode.elim_done (plainParts_wire_none toEpoch1 cursor hs) c).elim⟩

/-- **At a plain shape the full ledger prices the parts' wire at their span map**, where the
statement map is `some f`. Every priced
draw's run of rows lies inside the full ledger: its index lies inside the compressed ledger, which
the epoch-1 wire fits (`compressedNodes_fits`), and the full ledger has the family rows besides.
A shape with no admitted epoch-1 instance has no challenge after the message. -/
theorem plainParts_spanPricedBy (plain : PlainShape s) (hs : toEpoch1 s = some f) :
    SpanPricedBy ((plainParts toEpoch1 cursor).ledger s).schedule
      ((plainParts toEpoch1 cursor).wire s)
      ((plainParts toEpoch1 cursor).wireSpan s) := by
  refine ⟨validSpan_jointSpanFrom _ _ _ (by rw [length_ledgerNodes_reductionLeadEvents]; omega),
    fun c priced => ?_⟩
  by_cases h : Nonempty (Spec.Epoch1.Instance s.core)
  · obtain ⟨i⟩ := h
    obtain ⟨pre, family, post, before, lead, nodes, compressed, -⟩ :=
      PlainLedger.jointRows plain i (s.ledgerInputs plainLedgerParts)
    have lt := challengeIndex_lt_of_fits (plainParts_wire toEpoch1 cursor plain hs) _
      (compressedNodes_fits s.core) c priced
    rw [compressed] at lt
    exact jointSpanFrom_fits (by rw [before, List.length_map])
      (by rw [lead, List.length_map, List.length_cons]) nodes c priced lt
  · exact (ChallengeNode.elim_done
      ((plainParts_wire toEpoch1 cursor plain hs).trans (PublicVerifier.rest_empty h)) c).elim

/-- **The path bound of the plain parts at a plain shape**, where the statement map is
`some f`. On every path through the protocol,
the challenge errors at the joint span map sum to at most the full ledger total, which is the
epoch-1 total `Epoch1.binaryJoltError s.core` when the core has an admitted instance
(`FullProtocolParts.total_of_plain`). It needs no admission of the shape.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem plainParts_pathErrorLeAt (plain : PlainShape s) (hs : toEpoch1 s = some f) :
    (plainParts toEpoch1 cursor).PathErrorLeAt s :=
  FullProtocolParts.pathErrorLeAt_of_pricedBy (plainParts_spanPricedBy toEpoch1 cursor plain hs)

/-- **The full path bound of the plain parts at the plain flags**, for every statement map. A
supported shape at the plain flags that passes the plan checks is plain
(`plainShape_of_planLayoutAdmitted`). Where the map is `some f` the bound at a plain shape
applies (`plainParts_pathErrorLeAt`); where it is `none` the wire has no challenge
(`plainParts_wire_none`).

At flags that support a shape that is not plain the statement would need the add-ons' stages and
the ledger parts that Rust computes; the plain parts leave them empty there.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem plainParts_fullPathErrorLe (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) :
    FullPathErrorLe (plainParts toEpoch1 cursor) mirrors SupportFlags.plain :=
  fun s supported checked _ =>
    match hs : toEpoch1 s with
    | some _ =>
      plainParts_pathErrorLeAt toEpoch1 cursor
        (plainShape_of_planLayoutAdmitted supported checked) hs
    | none =>
      FullProtocolParts.pathErrorLeAt_of_pricedBy (plainParts_spanPricedBy_none toEpoch1 cursor hs)

end BinaryJoltQed.Piop.Composition.Full
