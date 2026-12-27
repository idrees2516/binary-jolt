import BinaryJoltQed.Piop.Composition.Full.KeccakLink.OneHotDraws

/-!
# The Keccak link block, parsed

Each occupied Keccak partition draws its early parameter block as one challenge vector. Rust
reads it in order: the two scalars $\rho$, the `GroupFlags` coefficient, then for each chunk of
the cycle pointer its mirror coefficient $\beta_u$ when the chunk needs a mirror, followed by its
padding coefficient
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`;
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:266-291`, `MirrorCoefficients::split`). The
block has $3 + \sum_u (1 + [u \text{ needs a mirror}])$ entries
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_draws`).
Rust rejects a block of another length; here the length is in the type, so the parse cannot fail.

The `OneHot` member's sum is linear in the mirror and padding coefficients, plus a term with no
block coefficient (`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618-639`,
`residual`). `linkOneHotForm` is that shape. Over the parsed block it is an affine form of the
block (`linkOneHotForm_parse`) whose coefficient at chunk `u`'s mirror entry is the chunk's own
coefficient (`linkOneHotWeights_mirrorSlot`). These are the premises `affine` and `coefficient`
of `cornerMirrorBlock_checked`.

## Main definitions

* `LinkDraw`, `parseLinkDraws`: the parsed block.
* `linkMirrorSlot`, `linkPaddingSlot`: the entries of a chunk's coefficients.
* `linkOneHotForm`, `linkOneHotWeights`: the `OneHot` sum as a function of the parsed block, and
  its weights on the block.

## Main statements

* `linkOneHotForm_parse`, `linkOneHotWeights_mirrorSlot`: the two premises of the block step.
* `cornerMirrorBlock_checked_parsed`: the block step for any sum that is `linkOneHotForm` of the
  parsed block. `MemberSum.lean` proves this of the `OneHot` member
  (`cornerMirrorBlock_checked_member`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open scoped ENNReal
open Interactive Interaction MvPolynomial
open Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)

variable {m : ℕ} (needs : Fin m → Bool)

/-- The number of block entries of chunk `j`: two with a mirror, one without, none past the
last chunk. -/
def linkChunkDraws (j : ℕ) : ℕ :=
  if h : j < m then (if needs ⟨j, h⟩ then 2 else 1) else 0

/-- The block entry where chunk `j`'s coefficients start: after the three scalars and the
entries of the chunks before it. -/
def linkChunkOffset (j : ℕ) : ℕ :=
  3 + ∑ i ∈ Finset.range j, linkChunkDraws needs i

/-- **The length of the link block**: three scalars and the entries of every chunk.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_draws` -/
def linkBlockLength : ℕ := linkChunkOffset needs m

/-- A later chunk starts after every entry of an earlier one. -/
theorem linkChunkOffset_add_le {u v : ℕ} (lt : u < v) :
    linkChunkOffset needs u + linkChunkDraws needs u ≤ linkChunkOffset needs v := by
  unfold linkChunkOffset
  rw [Nat.add_assoc, ← Finset.sum_range_succ]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr lt)) 3

/-- A chunk's mirror entry, then its padding entry, lie inside its entries. -/
theorem linkChunk_slot_lt (u : Fin m) :
    linkChunkOffset needs u + (if needs u then 1 else 0) <
      linkChunkOffset needs u + linkChunkDraws needs u := by
  simp only [linkChunkDraws, u.isLt, ↓reduceDIte]
  split <;> omega

/-- **The entry of chunk `u`'s mirror coefficient** $\beta_u$, when it has one. -/
def linkMirrorSlot (u : Fin m) : Fin (linkBlockLength needs) :=
  ⟨linkChunkOffset needs u, lt_of_le_of_lt (Nat.le_add_right _ _)
    ((linkChunk_slot_lt needs u).trans_le (linkChunkOffset_add_le needs u.isLt))⟩

/-- **The entry of chunk `u`'s padding coefficient**, after its mirror coefficient. -/
def linkPaddingSlot (u : Fin m) : Fin (linkBlockLength needs) :=
  ⟨linkChunkOffset needs u + (if needs u then 1 else 0),
    (linkChunk_slot_lt needs u).trans_le (linkChunkOffset_add_le needs u.isLt)⟩

/-- **A parsed link block**: the two scalars $\rho$, the `GroupFlags` coefficient, and per chunk
its mirror coefficient, if it needs one, and its padding coefficient.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw` -/
structure LinkDraw (m : ℕ) where
  /-- The two scalars $\rho$. -/
  rho : Fin 2 → F128
  /-- The `GroupFlags` coefficient. -/
  groupCoefficient : F128
  /-- Chunk `u`'s mirror coefficient $\beta_u$, present when the chunk needs a mirror. -/
  mirror : Fin m → Option F128
  /-- Chunk `u`'s padding coefficient. -/
  padding : Fin m → F128

/-- **Rust's parse of the link block.** The entries in order: $\rho_0$, $\rho_1$, the `GroupFlags`
coefficient, then for each chunk its mirror coefficient when it needs one and its padding
coefficient.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:266-291` (`MirrorCoefficients::split`) -/
def parseLinkDraws (values : Fin (linkBlockLength needs) → F128) : LinkDraw m where
  rho i := values ⟨i, i.isLt.trans_le (by unfold linkBlockLength linkChunkOffset; omega)⟩
  groupCoefficient := values ⟨2, by unfold linkBlockLength linkChunkOffset; omega⟩
  mirror u := if needs u then some (values (linkMirrorSlot needs u)) else none
  padding u := values (linkPaddingSlot needs u)

/-- **The `OneHot` sum as a function of the link draw.** The constant `a`, chunk `u`'s mirror
coefficient times `A u` and its padding coefficient times `B u`. `A u` is chunk `u`'s
combination at the record and cycle points. `B u` and `a` are the rest of the residual.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618-639` (`residual`) -/
def linkOneHotForm (a : F128) (A B : Fin m → F128) (draw : LinkDraw m) : F128 :=
  a + ∑ u, (((draw.mirror u).map (· * A u)).getD 0 + draw.padding u * B u)

/-- **The weights of `linkOneHotForm` on the block**: `A u` at chunk `u`'s mirror entry when it
has one, `B u` at its padding entry, zero at the three scalars. -/
def linkOneHotWeights (A B : Fin m → F128) (i : Fin (linkBlockLength needs)) : F128 :=
  ∑ u, ((if needs u then (if i = linkMirrorSlot needs u then A u else 0) else 0) +
    (if i = linkPaddingSlot needs u then B u else 0))

/-- One chunk's part of the dot product with the weights. -/
private theorem chunk_dotProduct (A B : Fin m → F128) (values : Fin (linkBlockLength needs) → F128)
    (u : Fin m) :
    ∑ i, values i * ((if needs u then (if i = linkMirrorSlot needs u then A u else 0) else 0) +
        (if i = linkPaddingSlot needs u then B u else 0)) =
      (((if needs u then some (values (linkMirrorSlot needs u)) else none).map
        (· * A u)).getD 0 + values (linkPaddingSlot needs u) * B u) := by
  cases needs u <;>
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
      Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]

/-- **Over the parsed block, the `OneHot` sum is an affine form of the block.** -/
theorem linkOneHotForm_parse (a : F128) (A B : Fin m → F128)
    (values : Fin (linkBlockLength needs) → F128) :
    linkOneHotForm a A B (parseLinkDraws needs values) =
      values ⬝ᵥ linkOneHotWeights needs A B + a := by
  rw [linkOneHotForm, add_comm a]
  congr 1
  simp only [dotProduct, linkOneHotWeights, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => (chunk_dotProduct needs A B values u).symm

/-- **The weight at a chunk's mirror entry is that chunk's coefficient.** Distinct chunks use
distinct entries, and a chunk's padding entry follows its mirror entry. -/
theorem linkOneHotWeights_mirrorSlot (A B : Fin m → F128) {k : Fin m} (hk : needs k = true) :
    linkOneHotWeights needs A B (linkMirrorSlot needs k) = A k := by
  have padding : ∀ u, linkPaddingSlot needs u ≠ linkMirrorSlot needs k := by
    intro u same
    have eq := congrArg Fin.val same
    simp only [linkPaddingSlot, linkMirrorSlot] at eq
    rcases lt_trichotomy (u : ℕ) k with lt | eq' | gt
    · have := linkChunkOffset_add_le needs lt
      have := linkChunk_slot_lt needs u
      omega
    · rw [Fin.ext eq', hk] at eq
      simp only [↓reduceIte] at eq
      omega
    · have := linkChunkOffset_add_le needs gt
      have := linkChunk_slot_lt needs k
      split at eq <;> omega
  have mirror : ∀ u, u ≠ k → linkMirrorSlot needs k ≠ linkMirrorSlot needs u := by
    intro u ne same
    have eq := congrArg Fin.val same
    simp only [linkMirrorSlot] at eq
    rcases lt_trichotomy (u : ℕ) k with lt | eq' | gt
    · have := linkChunkOffset_add_le needs lt
      have := linkChunk_slot_lt needs u
      omega
    · exact ne (Fin.ext eq')
    · have := linkChunkOffset_add_le needs gt
      have := linkChunk_slot_lt needs k
      omega
  rw [linkOneHotWeights, Finset.sum_eq_single k]
  · simp only [hk, ↓reduceIte, (padding k).symm, add_zero]
  · intro u _ ne
    simp only [(padding u).symm, mirror u ne, ↓reduceIte, add_zero, ite_self]
  · exact fun absent => absurd (Finset.mem_univ k) absent

/-! ### The block step of the Keccak cycle pointer -/

variable {logT : ℕ} (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s)) (data : (committedBundle s).Data)

/-- **The cycle pointer's chunks that need a mirror**: those wider than one bit.
`crates/binary-jolt-arith/src/mirror.rs:34` (`DigitZero::needs_mirror`) -/
def keccakNeedsMirror (logT : ℕ) (u : Fin (keccakCycleWidths logT).length) : Bool :=
  decide ((keccakCycleWidths logT)[u] ≠ 1)

/-- A certified chunk needs a mirror. -/
theorem keccakCycleCertified_needs (k : Fin (keccakCycleCertified logT).length) :
    keccakNeedsMirror logT (keccakCycleCertified logT)[k] = true :=
  (List.mem_filter.mp (List.getElem_mem k.isLt)).2

/-- **The link block step over the parsed block.** This is `cornerMirrorBlock_checked`, with its
premises `affine` and `coefficient` discharged by the parse. It takes any sum that is
`linkOneHotForm` of the parsed block, with each certified chunk's combination at `(r, point)` as
its mirror coefficient's factor (`form`, `combination`). `keccakOneHotSum_parse` proves both for
the `OneHot` member as Rust builds it.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:245-258` (the
`OneHot` member),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws` -/
theorem cornerMirrorBlock_checked_parsed {O M : OracleBundle} {A : Type}
    {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p] {n : ℕ} (r : Fin n → F128)
    (point : Fin logT → F128)
    (sum : (Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) → F128) (a : F128)
    (mirrorFactor padFactor : Fin (keccakCycleWidths logT).length → F128)
    (form : ∀ values, sum values =
      linkOneHotForm a mirrorFactor padFactor (parseLinkDraws (keccakNeedsMirror logT) values))
    (combination : ∀ u, keccakNeedsMirror logT u = true →
      mirrorFactor u = eval point (cornerMirrorCombination s keccak c view data r u))
    {k : (Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) →
      Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge
      (Fin (linkBlockLength (keccakNeedsMirror logT)) → F128) p)}
    (price : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ values, Checked (k values) d (sum values = 0) post
      (errChild oracleRoles err values)) :
    Checked (.challenge _ k) d (CornerMirrorsVanish s keccak c view data r point) post err :=
  cornerMirrorBlock_checked s keccak c view data r point
    (fun j => linkMirrorSlot (keccakNeedsMirror logT) (keccakCycleCertified logT)[j]) sum
    (linkOneHotWeights (keccakNeedsMirror logT) mirrorFactor padFactor) a
    (fun values => by rw [form, linkOneHotForm_parse])
    (fun j => by
      rw [linkOneHotWeights_mirrorSlot _ _ _ (keccakCycleCertified_needs j),
        combination _ (keccakCycleCertified_needs j)])
    price branches

end BinaryJoltQed.Piop.Reduce.Ports.Ported
