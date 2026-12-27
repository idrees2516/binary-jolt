import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets

/-!
# Challenges that take a run of ledger rows

`PricedBy` gives each priced challenge of a protocol one ledger node: the `k`-th priced draw of a
path takes the `k`-th node. Rust sometimes draws several ledger rows in a row with no prover
message between them, and the protocol models them as one challenge whose value is all of them.
The cycle reduction is the example: its member coefficients are the native coefficients and one
coefficient per family claim
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`).

A span map says how many consecutive ledger nodes each node of the protocol takes. A priced
challenge takes the nodes after the spans above it on its path, and its error is the sum of
their errors. At the unit span, which gives each priced challenge one node, every notion here is
the one of `PricedBy`, `ledgerError` and `ExactlyPricedBy`.

## Main definitions

* `SpanMap`: the number of ledger nodes that each node of a protocol takes.
* `unitSpan`: one node at a priced challenge, none elsewhere.
* `ValidSpan`: a priced challenge takes at least one node, and no other node takes any.
* `spanOffset`, `spansOn`: the nodes taken above a node, and along a path.
* `SpanPricedBy`, `spanLedgerError`, `SpanExactlyPricedBy`: pricing at a span map.

## Main results

* `spanPricedBy_unitSpan_iff`, `spanLedgerError_unitSpan`, `spanExactlyPricedBy_unitSpan_iff`:
  at the unit span the span notions are the per-node ones.
-/

noncomputable section

universe uA u

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Router.Slots (Errors)
open scoped ENNReal

/-- **The number of ledger nodes that each node of a protocol takes.** -/
abbrev SpanMap {P : PFunctor.{uA, u}} (p : FreeM P PUnit.{u + 1}) : Type u :=
  Interactive.Node p → ℕ

/-- **One ledger node per priced challenge**: the span map of `PricedBy`. A node takes its
move's `drawWidth`. -/
def unitSpan {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (p : FreeM P PUnit.{u + 1}) : SpanMap p :=
  fun n => drawWidth roles (n.position p)

/-- **A priced challenge takes at least one node, and no other node takes any.** A prover
message and a single-valued challenge draw nothing, so they take no ledger row. -/
def ValidSpan {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (p : FreeM P PUnit.{u + 1}) (w : SpanMap p) : Prop :=
  ∀ n, w n = 0 ↔ unitSpan roles p n = 0

/-- **The ledger nodes taken above a node on its path.** It is the sum of the spans of the
moves strictly above the node. -/
def spanOffset {P : PFunctor.{uA, u}} :
    (p : FreeM P PUnit.{u + 1}) → SpanMap p → Interactive.Node p → ℕ
  | .pure _, _, n => n.elim
  | .liftBind _ _, _, .inl _ => 0
  | .liftBind _ next, w, .inr ⟨b, m⟩ =>
    w (.inl ⟨⟩) + spanOffset (next b) (fun k => w (.inr ⟨b, k⟩)) m

/-- **The ledger nodes taken along a path**: the sum of the spans of its moves. -/
def spansOn {P : PFunctor.{uA, u}} :
    (p : FreeM P PUnit.{u + 1}) → SpanMap p → FreeM.Path p → ℕ
  | .pure _, _, _ => 0
  | .liftBind _ next, w, ⟨b, path⟩ =>
    w (.inl ⟨⟩) + spansOn (next b) (fun k => w (.inr ⟨b, k⟩)) path

section Unit

variable {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})

/-- At the unit span a node's offset is its position among the priced draws. -/
theorem spanOffset_unitSpan :
    (p : FreeM P PUnit.{u + 1}) → (n : Interactive.Node p) →
    spanOffset p (unitSpan roles p) n = challengeIndex roles p n
  | .pure _, n => n.elim
  | .liftBind _ _, .inl _ => rfl
  | .liftBind a next, .inr ⟨b, m⟩ =>
    congrArg (drawWidth roles a + ·) (spanOffset_unitSpan (next b) m)

/-- At the unit span a path takes one node per priced draw. -/
theorem spansOn_unitSpan :
    (p : FreeM P PUnit.{u + 1}) → (path : FreeM.Path p) →
    spansOn p (unitSpan roles p) path = drawsOn roles p path
  | .pure _, _ => rfl
  | .liftBind a next, ⟨b, path⟩ =>
    congrArg (drawWidth roles a + ·) (spansOn_unitSpan (next b) path)

/-- The unit span is valid. -/
theorem validSpan_unitSpan (p : FreeM P PUnit.{u + 1}) : ValidSpan roles p (unitSpan roles p) :=
  fun _ => Iff.rfl

end Unit

/-- A priced challenge has unit span one. -/
theorem unitSpan_of_priced {p : OracleProtocolSpec} (n : ChallengeNode oracleRoles p)
    (priced : ¬ Subsingleton ((challengeSpec oracleRoles p).Range n)) :
    unitSpan oracleRoles p n.1 = 1 :=
  ite_eq_left ⟨n.2, priced⟩

open Classical in
/-- **The error of `k` ledger nodes from position `o`.** It is the sum of their errors when the
list has them, and `⊤` when the run passes the end of the list. -/
def spanCost (ns : List Ledger.Full.Node) (o k : ℕ) : ℝ≥0∞ :=
  if o + k ≤ ns.length then (((ns.drop o).take k).map (·.charge.error)).sum else ⊤

/-- One node from position `o` costs the error of the node there, as `ledgerError` reads it. -/
theorem spanCost_one (ns : List Ledger.Full.Node) (o : ℕ) :
    spanCost ns o 1 = ((ns[o]?).map (·.charge.error)).getD ⊤ := by
  unfold spanCost
  by_cases fits : o + 1 ≤ ns.length
  · rw [ite_eq_left fits, List.drop_eq_getElem_cons fits, List.getElem?_eq_getElem fits]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Option.map_some, Option.getD_some]
  · rw [ite_eq_right fits, List.getElem?_eq_none (by omega)]
    rfl

open Classical in
/-- **The error of each challenge at a span map, read from a list of nodes.** A priced challenge
takes the `spanCost` of its run of nodes. A single-valued challenge costs nothing. -/
def spanPrice (ns : List Ledger.Full.Node) (p : OracleProtocolSpec) (w : SpanMap p) : Errors p :=
  fun n => if Subsingleton ((challengeSpec oracleRoles p).Range n) then 0 else
    spanCost ns (spanOffset p w n.1) (w n.1)

/-- **The error of each challenge at a span map, read from the ledger.** A priced challenge takes
the sum of the errors of its run of ledger nodes, and `⊤` if the run passes the end of the
ledger; `SpanPricedBy` rules that out. A single-valued challenge has error zero.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def spanLedgerError (events : List Ledger.Full.Event) (p : OracleProtocolSpec) (w : SpanMap p) :
    Errors p :=
  spanPrice (ledgerNodes events) p w

/-- **The events price every draw of the protocol at the span map.** The span map is valid, and
every priced challenge's run of nodes lies inside the ledger. -/
structure SpanPricedBy (events : List Ledger.Full.Event) (p : OracleProtocolSpec)
    (w : SpanMap p) : Prop where
  /-- Each priced challenge takes at least one node, and no other node takes any. -/
  valid : ValidSpan oracleRoles p w
  /-- Each priced challenge's run of nodes lies inside the ledger. -/
  fits : ∀ n : ChallengeNode oracleRoles p,
    ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
      spanOffset p w n.1 + w n.1 ≤ (ledgerNodes events).length

/-- **The rows price the protocol at the span map, and every path uses all of them.** This is
exact consumption: a segment followed by others must leave no row unused. -/
structure SpanExactlyPricedBy (events : List Ledger.Full.Event) (p : OracleProtocolSpec)
    (w : SpanMap p) : Prop where
  /-- Each priced challenge's run of nodes lies inside the rows. -/
  priced : SpanPricedBy events p w
  /-- The spans along every path add up to the number of row nodes. -/
  exact : ∀ path : FreeM.Path p, spansOn p w path = (ledgerNodes events).length

section Bridges

variable {events : List Ledger.Full.Event} {p : OracleProtocolSpec}

/-- **At the unit span, span pricing is `PricedBy`.** -/
theorem spanPricedBy_unitSpan_iff :
    SpanPricedBy events p (unitSpan oracleRoles p) ↔ PricedBy events p := by
  refine ⟨fun h n priced => ?_, fun h => ⟨validSpan_unitSpan oracleRoles p, fun n priced => ?_⟩⟩
  · have fits := h.fits n priced
    rw [spanOffset_unitSpan, unitSpan_of_priced n priced] at fits
    exact fits
  · rw [spanOffset_unitSpan, unitSpan_of_priced n priced]
    exact h n priced

/-- **At the unit span, the span error is `ledgerError`.** -/
theorem spanLedgerError_unitSpan :
    spanLedgerError events p (unitSpan oracleRoles p) = ledgerError events p := by
  funext n
  unfold spanLedgerError spanPrice ledgerError
  by_cases single : Subsingleton ((challengeSpec oracleRoles p).Range n)
  · rw [ite_eq_left single, ite_eq_left single]
  · rw [ite_eq_right single, ite_eq_right single, spanOffset_unitSpan, unitSpan_of_priced n single,
      spanCost_one]

/-- **At the unit span, span-exact pricing is `ExactlyPricedBy`.** -/
theorem spanExactlyPricedBy_unitSpan_iff :
    SpanExactlyPricedBy events p (unitSpan oracleRoles p) ↔ ExactlyPricedBy events p := by
  refine ⟨fun h => ⟨spanPricedBy_unitSpan_iff.1 h.priced, fun path => ?_⟩,
    fun h => ⟨spanPricedBy_unitSpan_iff.2 h.priced, fun path => ?_⟩⟩
  · rw [← spansOn_unitSpan]
    exact h.exact path
  · rw [spansOn_unitSpan]
    exact h.exact path

end Bridges

end BinaryJoltQed.Piop.Composition.Full
