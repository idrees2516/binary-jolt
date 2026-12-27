import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Defs
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NodeCounts

/-!
# Span maps of protocols run one after another

A protocol run after another takes the span map of the first at its nodes and the span map of
the protocol that follows at the others (`appendSpan`). Span-exact pricing composes as
`ExactlyPricedBy.append` does: the second segment's runs start right after the first segment's
rows (`SpanExactlyPricedBy.append`). A list of segments, each with its span map, gives the span
map of the segments run in turn (`appendAllSpan`).

## Main definitions

* `appendSpan`: the span map of a protocol run after another.
* `appendAllSpan`: the span map of a list of segments, then a rest.

## Main results

* `spanOffset_appendJoin_left`, `spanOffset_appendJoin_right`: offsets in the composed protocol.
* `spanPricedBy_append`, `SpanExactlyPricedBy.append`, `spanPricedBy_appendAll`: segment prices
  price the whole protocol.
* `appendSpan_unitSpan`, `appendAllSpan_unitSpan`: unit spans compose to the unit span.
-/

noncomputable section

universe uA u

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens

section Append

variable {P : PFunctor.{uA, u}}

/-- **The span map of a protocol run after another.** A node of `p` takes its span in `w₁`; a
node of the protocol `q path` that follows the path `path` takes its span in `w₂ path`. -/
def appendSpan (p : FreeM P PUnit.{u + 1}) (q : FreeM.Path p → FreeM P PUnit.{u + 1})
    (w₁ : SpanMap p) (w₂ : (path : FreeM.Path p) → SpanMap (q path)) : SpanMap (p.append q) :=
  fun n => Sum.elim w₁ (fun x => w₂ x.1 x.2) (Node.appendSplit p q n)

/-- A node of the first protocol keeps its span. -/
theorem appendSpan_appendJoin_left (p : FreeM P PUnit.{u + 1})
    (q : FreeM.Path p → FreeM P PUnit.{u + 1}) (w₁ : SpanMap p)
    (w₂ : (path : FreeM.Path p) → SpanMap (q path)) (n : Interactive.Node p) :
    appendSpan p q w₁ w₂ (Node.appendJoin p q (.inl n)) = w₁ n := by
  rw [appendSpan, Node.appendSplit_appendJoin, Sum.elim_inl]

/-- A node of the second protocol keeps its span. -/
theorem appendSpan_appendJoin_right (p : FreeM P PUnit.{u + 1})
    (q : FreeM.Path p → FreeM P PUnit.{u + 1}) (w₁ : SpanMap p)
    (w₂ : (path : FreeM.Path p) → SpanMap (q path)) (path : FreeM.Path p)
    (n : Interactive.Node (q path)) :
    appendSpan p q w₁ w₂ (Node.appendJoin p q (.inr ⟨path, n⟩)) = w₂ path n := by
  rw [appendSpan, Node.appendSplit_appendJoin, Sum.elim_inr]

/-- Below the first move, the composed span map is the composition of the child span maps. -/
theorem appendSpan_child {a : P.A} {next : P.B a → FreeM P PUnit.{u + 1}}
    (q : FreeM.Path (FreeM.liftBind a next) → FreeM P PUnit.{u + 1})
    (w₁ : SpanMap (FreeM.liftBind a next))
    (w₂ : (path : FreeM.Path (FreeM.liftBind a next)) → SpanMap (q path)) (b : P.B a) :
    (fun k => appendSpan (FreeM.liftBind a next) q w₁ w₂ (.inr ⟨b, k⟩)) =
      appendSpan (next b) (fun path => q ⟨b, path⟩) (fun k => w₁ (.inr ⟨b, k⟩))
        (fun path => w₂ ⟨b, path⟩) := by
  funext k
  unfold appendSpan
  simp only [Node.appendSplit]
  split <;> rename_i split <;> rw [split] <;> rfl

/-- **A node of the first protocol keeps its offset** when another protocol follows. -/
theorem spanOffset_appendJoin_left :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (w₁ : SpanMap p) → (w₂ : (path : FreeM.Path p) → SpanMap (q path)) →
    (n : Interactive.Node p) →
    spanOffset (p.append q) (appendSpan p q w₁ w₂) (Node.appendJoin p q (.inl n)) =
      spanOffset p w₁ n
  | .pure _, _, _, _, n => n.elim
  | .liftBind _ _, _, _, _, .inl _ => rfl
  | .liftBind a next, q, w₁, w₂, .inr ⟨b, m⟩ => by
    show w₁ (.inl ⟨⟩) + spanOffset ((next b).append fun path => q ⟨b, path⟩)
        (fun k => appendSpan (FreeM.liftBind a next) q w₁ w₂ (.inr ⟨b, k⟩))
        (Node.appendJoin (next b) (fun path => q ⟨b, path⟩) (.inl m)) =
      w₁ (.inl ⟨⟩) + spanOffset (next b) (fun k => w₁ (.inr ⟨b, k⟩)) m
    rw [appendSpan_child, spanOffset_appendJoin_left]

/-- **A node of the second protocol moves by the spans of the first.** After the path `path`
of the first protocol, the node's offset is the spans on `path` plus its own offset. -/
theorem spanOffset_appendJoin_right :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (w₁ : SpanMap p) → (w₂ : (path : FreeM.Path p) → SpanMap (q path)) →
    (path : FreeM.Path p) → (n : Interactive.Node (q path)) →
    spanOffset (p.append q) (appendSpan p q w₁ w₂) (Node.appendJoin p q (.inr ⟨path, n⟩)) =
      spansOn p w₁ path + spanOffset (q path) (w₂ path) n
  | .pure _, _, _, _, ⟨⟩, _ => (Nat.zero_add _).symm
  | .liftBind a next, q, w₁, w₂, ⟨b, path⟩, n => by
    show w₁ (.inl ⟨⟩) + spanOffset ((next b).append fun path => q ⟨b, path⟩)
        (fun k => appendSpan (FreeM.liftBind a next) q w₁ w₂ (.inr ⟨b, k⟩))
        (Node.appendJoin (next b) (fun path => q ⟨b, path⟩) (.inr ⟨path, n⟩)) =
      w₁ (.inl ⟨⟩) + spansOn (next b) (fun k => w₁ (.inr ⟨b, k⟩)) path +
        spanOffset (q ⟨b, path⟩) (w₂ ⟨b, path⟩) n
    rw [appendSpan_child, spanOffset_appendJoin_right, Nat.add_assoc]

/-- **The spans on a path of a composed protocol are the spans of its two parts.** -/
theorem spansOn_append :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (w₁ : SpanMap p) → (w₂ : (path : FreeM.Path p) → SpanMap (q path)) →
    (path : FreeM.Path (p.append q)) →
    spansOn (p.append q) (appendSpan p q w₁ w₂) path =
      spansOn p w₁ (FreeM.Path.split p q path).1 +
        spansOn (q (FreeM.Path.split p q path).1) (w₂ _) (FreeM.Path.split p q path).2
  | .pure _, _, _, _, _ => (Nat.zero_add _).symm
  | .liftBind a next, q, w₁, w₂, ⟨b, path⟩ => by
    show w₁ (.inl ⟨⟩) + spansOn ((next b).append fun path => q ⟨b, path⟩)
        (fun k => appendSpan (FreeM.liftBind a next) q w₁ w₂ (.inr ⟨b, k⟩)) path =
      w₁ (.inl ⟨⟩) +
        spansOn (next b) (fun k => w₁ (.inr ⟨b, k⟩))
          (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).1 +
        spansOn (q ⟨b, (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).1⟩)
          (w₂ ⟨b, (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).1⟩)
          (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).2
    rw [appendSpan_child, spansOn_append, Nat.add_assoc]

end Append

/-- **Unit spans compose to the unit span.** -/
theorem appendSpan_unitSpan (p : OracleProtocolSpec) (q : FreeM.Path p → OracleProtocolSpec) :
    appendSpan p q (unitSpan oracleRoles p) (fun path => unitSpan oracleRoles (q path)) =
      unitSpan oracleRoles (p.append q) := by
  funext n
  unfold appendSpan
  rcases split : Node.appendSplit p q n with m | ⟨path, m⟩
  · exact congrArg (drawWidth oracleRoles) (position_of_split_left split).symm
  · exact congrArg (drawWidth oracleRoles) (position_of_split_right split).symm

/-- **Valid spans compose to a valid span.** A node keeps its move in the composed protocol. -/
theorem validSpan_append {p : OracleProtocolSpec} {q : FreeM.Path p → OracleProtocolSpec}
    {w₁ : SpanMap p} {w₂ : ∀ path, SpanMap (q path)} (first : ValidSpan oracleRoles p w₁)
    (second : ∀ path, ValidSpan oracleRoles (q path) (w₂ path)) :
    ValidSpan oracleRoles (p.append q) (appendSpan p q w₁ w₂) := by
  intro n
  rw [← appendSpan_unitSpan]
  unfold appendSpan
  rcases Node.appendSplit p q n with m | ⟨path, m⟩
  · exact first m
  · exact second path m


/-- **Span-exact pricing of a first protocol and span pricing of what follows price the
protocols run one after another** at the composed span map. The second protocol's runs start
right after the first protocol's rows. At unit spans this is `pricedBy_append`. -/
theorem spanPricedBy_append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} {w₁ : SpanMap p} {w₂ : ∀ path, SpanMap (q path)}
    (first : SpanExactlyPricedBy e₁ p w₁) (rest : ∀ path, SpanPricedBy e₂ (q path) (w₂ path)) :
    SpanPricedBy (e₁ ++ e₂) (p.append q) (appendSpan p q w₁ w₂) := by
  refine ⟨validSpan_append first.priced.valid fun path => (rest path).valid,
    fun n draw => ?_⟩
  rw [ledgerNodes_append, List.length_append]
  rcases split : Node.appendSplit p q n.1 with m | ⟨path, m⟩
  · have joined : n.1 = Node.appendJoin p q (.inl m) := by
      rw [← split, Node.appendJoin_appendSplit]
    have bound := first.priced.fits ⟨m, owner_of_split_left n split⟩
      (by change ¬ Subsingleton (Move oracleRoles _); rwa [← position_of_split_left split])
    rw [joined, spanOffset_appendJoin_left, appendSpan_appendJoin_left]
    dsimp only at bound
    omega
  · have joined : n.1 = Node.appendJoin p q (.inr ⟨path, m⟩) := by
      rw [← split, Node.appendJoin_appendSplit]
    have bound := (rest path).fits ⟨m, owner_of_split_right n split⟩
      (by change ¬ Subsingleton (Move oracleRoles _); rwa [← position_of_split_right split])
    rw [joined, spanOffset_appendJoin_right, appendSpan_appendJoin_right, first.exact path]
    dsimp only at bound
    omega

/-- **Span-exact parts price the protocols run one after another exactly.** The rows `e₁` price
`p` exactly at `w₁`, and the rows `e₂` price every protocol `q path` that may follow exactly at
`w₂ path`. Then `e₁ ++ e₂` price `p` followed by `q` exactly at the composed span map. At unit
spans this is `ExactlyPricedBy.append`. -/
theorem SpanExactlyPricedBy.append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} {w₁ : SpanMap p} {w₂ : ∀ path, SpanMap (q path)}
    (first : SpanExactlyPricedBy e₁ p w₁)
    (rest : ∀ path, SpanExactlyPricedBy e₂ (q path) (w₂ path)) :
    SpanExactlyPricedBy (e₁ ++ e₂) (p.append q) (appendSpan p q w₁ w₂) where
  priced := spanPricedBy_append first fun path => (rest path).priced
  exact path := by
    rw [spansOn_append, first.exact, (rest _).exact, ledgerNodes_append, List.length_append]

/-! ### A list of segments -/

/-- **The span map of segments run one after another, then a rest.** Each segment is a protocol
spec with its span map. -/
def appendAllSpan :
    (segs : List (Σ p : OracleProtocolSpec, SpanMap p)) → {rest : OracleProtocolSpec} →
    SpanMap rest → SpanMap (appendAll (segs.map Sigma.fst) rest)
  | [], _, w => w
  | x :: xs, _, w => appendSpan x.1 (fun _ => appendAll (xs.map Sigma.fst) _) x.2
    fun _ => appendAllSpan xs w

/-- **Unit spans of the segments give the unit span of the whole protocol.** -/
theorem appendAllSpan_unitSpan (rest : OracleProtocolSpec) :
    (segs : List (Σ p : OracleProtocolSpec, SpanMap p)) →
    (∀ x ∈ segs, x.2 = unitSpan oracleRoles x.1) →
    appendAllSpan segs (unitSpan oracleRoles rest) =
      unitSpan oracleRoles (appendAll (segs.map Sigma.fst) rest)
  | [], _ => rfl
  | ⟨p, w⟩ :: xs, unit => by
    obtain rfl : w = unitSpan oracleRoles p := unit _ (List.mem_cons_self ..)
    change appendSpan p _ (unitSpan oracleRoles p) (fun _ => appendAllSpan xs _) = _
    rw [appendAllSpan_unitSpan rest xs fun x mem => unit x (List.mem_cons_of_mem _ mem)]
    exact appendSpan_unitSpan p _

/-- **Span-exact segments price the whole protocol** at their composed span map, by their rows in
order. Each segment uses exactly its own rows, and the rest is priced by the rows after them. -/
theorem spanPricedBy_appendAll {rest : OracleProtocolSpec} {tail : List Ledger.Full.Event}
    {restSpan : SpanMap rest} (priced : SpanPricedBy tail rest restSpan) :
    ∀ segs : List (List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p),
      (∀ x ∈ segs, SpanExactlyPricedBy x.1 x.2.1 x.2.2) →
      SpanPricedBy (segs.flatMap Prod.fst ++ tail)
        (appendAll ((segs.map Prod.snd).map Sigma.fst) rest)
        (appendAllSpan (segs.map Prod.snd) restSpan)
  | [], _ => priced
  | x :: xs, exact => by
    rw [List.flatMap_cons, List.append_assoc]
    exact spanPricedBy_append (exact x (List.mem_cons_self ..))
      fun _ => spanPricedBy_appendAll priced xs fun y mem => exact y (List.mem_cons_of_mem _ mem)

end BinaryJoltQed.Piop.Composition.Full
