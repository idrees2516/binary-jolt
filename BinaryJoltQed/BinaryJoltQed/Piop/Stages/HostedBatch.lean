import BinaryJoltQed.Piop.Stages.BatchSide

/-!
# A batch extended by hosted members

Some stages run, in one batch, the Sum-checks of a native batch and those of *hosted* members,
members that the stage adds for a part of the protocol outside the native batch, such as the
straddle and port families of misaligned access or the sparse members of integer multiplication.
Rust's verifier merges them as follows
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule`).

* The merged batch has `N = max(n, n_h)` rounds, where `n` is the number of native rounds and
  `n_h` the largest number of rounds of a hosted member (`HostSchedule::rounds`, lines 156-158).
* Every block is *tail-aligned*: it ends at the last round. The native block starts at the
  *native offset* `N − n` (`HostSchedule::native_offset`, lines 160-163), and the native window
  `(s, ℓ)` of a member becomes `(s + N − n, ℓ)`
  (`crates/binary-jolt-verifier/src/stages/engine.rs::Instance::new`, lines 598-606). A hosted
  member of `ℓ` rounds starts at `N − ℓ` (`HostSchedule::member_offsets`, lines 165-169).
* The degree of round `j` is the largest degree of a block active in it, and `1`, the degree of an
  idle factor, where no block is (`HostSchedule::merge_widths`, lines 95-119).
* The input claims, the coefficients and the output values of the hosted members follow the
  native ones (`hosted.rs:4-8`; `engine.rs::verify`, lines 711-713 and 723-728). Each
  member's weight is its coefficient times its idle factor over all `N` rounds (`engine.rs::verify`,
  lines 748-753), and at most one hosted member defers its terminal (lines 766-778).

Here the hosted members of a stage form a *hosted group* (`HostedGroup`): a batch of `n_h` rounds
whose terms and output claims read its own point, the last `n_h` coordinates of the merged batch
point. `hostExtend base G` is the merged batch. Its members are those of `base` and those of `G`,
its rounds `max n n_h`, and each block sits at the tail. Its input claims, sent values and output
claims are the pairs of those of `base` and of `G`. A stage with several hosted groups applies
`hostExtend` once per group. Within the group, `HostedGroup` admits any window and any degree
schedule that bounds the members; Rust's tail-aligned hosted members are the groups that satisfy
`HostedGroup.TailAligned`, and the correspondence with Rust's endpoints holds for them.

The idle factor of a member over all `N` rounds is the idle factor of its block, `∏ (1 − r_j)`
over the rounds `j < N − n` before the block, times its idle factor within the block
(`MemberWindow.idleScale_comp`). `hostExtend` passes to the output claims of each block the
coefficients `β_m` times the block's factor, so that a deferred member's output claim reads its
full weight, the weight Rust writes to its endpoint (`engine.rs::verify`, lines 779-783 and
793).

## Main definitions

* `MemberWindow.comp`, `MemberWindow.last`, `MemberWindow.shiftRight`: a window inside a block of
  rounds, the block of the last `n` of `N` rounds, and a window moved into that block.
* `paddedDegree`: the degree schedule of a tail-aligned block over all `N` rounds, `1` before it.
* `HostedGroup`: a group of hosted members, with its own rounds, windows, degrees and claims.
* `HostedGroup.toBatch`: the group as a batch on its own, Rust's standalone hosted batch.
* `HostedGroup.TailAligned`: a group of Rust's shape, whose members' windows are suffixes of its
  rounds.
* `hostExtend`: a batch extended by a hosted group, both tail-aligned.
* `hostExtendSide`: a side family of the native batch as a side family of the extended batch.
* `hostExtendGroupSide`: a side family of the hosted group as a side family of the extended batch.

## Main statements

* `MemberWindow.idleScale_comp`: the idle factor of a window inside a block is the block's idle
  factor times the window's idle factor at the block's point.
* `MemberWindow.mem_idle_last`: the idle rounds of the block of the last `n` rounds are the rounds
  before the native offset `N − n`.
* `hostExtend_coords_inl`, `hostExtend_coords_inr`: a native variable is bound in the round of its
  native window plus the native offset `N − n`, a hosted one in its group round plus `N − n_h`.
* `hostExtend_point_inr`, `hostExtend_idleScale_inr`: a hosted member's point and idle factor over
  all rounds. For a tail-aligned group they are the point and the idle factor of Rust's endpoint
  of a deferred member; Rust's weight is that factor times the member's coefficient.
* `paddedDegree_paddedDegree`: padding twice is padding once, so two groups hosted in turn give
  the merged schedule of one.

`HostedBatchCert.lean` proves the member facts and the certificates of the extended batch.

## References

* `crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule` (lines 42-176): the merged
  schedule; the test `per_round_member_degrees_keep_tail_windows` (lines 192-200) has a hosted
  member of 5 rounds over a native batch of 3, with native offset 2.
* `crates/binary-jolt-verifier/src/stages/engine.rs::Instance::new` (lines 581-641) and
  `engine.rs::verify` (lines 684-810): the windows and the run of the merged batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open Verifier.Transcript (F128)

namespace MemberWindow

variable {N : ℕ}

/-- **A window inside a block of rounds**: the block `T` is a window of the `N` rounds, and `w` a
window of the block's own rounds. The composite binds variable `k` of `w` in the round of `N` that
binds the block's variable `w.coords k`. -/
def comp (T : MemberWindow N) (w : MemberWindow T.len) : MemberWindow N where
  len := w.len
  coords := T.coords ∘ w.coords
  injective := T.injective.comp w.injective

/-- **The block of the last `n` of `N` rounds**: its variable `k` is bound in round `N − n + k`.
It is the window of a tail-aligned block, and `N − n` is its offset. -/
def last (n : ℕ) (h : n ≤ N) : MemberWindow N :=
  range (N - n) n (by omega)

/-- **A window moved to the tail of `N` rounds**: the window `w` of `n` rounds, with every round
moved right by `N − n`. It is the window of a member of a tail-aligned block of `n` rounds. -/
def shiftRight {n : ℕ} (N : ℕ) (h : n ≤ N) (w : MemberWindow n) : MemberWindow N :=
  (last n h).comp w

/-- The idle rounds of a window inside a block: the rounds outside the block, and the rounds of
the block that are idle in the window. -/
theorem idle_comp (T : MemberWindow N) (w : MemberWindow T.len) :
    (T.comp w).idle = T.idle ∪ w.idle.image T.coords := by
  ext j
  simp only [Finset.mem_union, Finset.mem_image, mem_idle, comp, Function.comp_apply]
  constructor
  · intro h
    by_cases hj : ∃ i, T.coords i = j
    · obtain ⟨i, rfl⟩ := hj
      exact .inr ⟨i, fun k hk => h k (congrArg T.coords hk), rfl⟩
    · exact .inl fun i hi => hj ⟨i, hi⟩
  · rintro (h | ⟨i, hi, rfl⟩) k hk
    · exact h _ hk
    · exact hi k (T.injective hk)

/-- **The idle factor of a window inside a block** is the block's idle factor times the window's
idle factor at the block's point: `s_{T∘w}(r) = s_T(r) · s_w(r|_T)`. For a tail-aligned block,
`s_T(r) = ∏_{j < N − n} (1 − r_j)`. -/
theorem idleScale_comp (T : MemberWindow N) (w : MemberWindow T.len) (r : Fin N → F128) :
    (T.comp w).idleScale r = T.idleScale r * w.idleScale (T.point r) := by
  have disjoint : Disjoint T.idle (w.idle.image T.coords) :=
    Finset.disjoint_left.mpr fun j hj hj' => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj'
      exact (T.mem_idle.mp hj) i rfl
  rw [idleScale, idle_comp, Finset.prod_union disjoint, Finset.prod_image T.injective.injOn]
  rfl

/-- **The idle rounds of the block of the last `n` rounds** are the rounds before its offset
`N − n`. -/
theorem mem_idle_last {n : ℕ} {h : n ≤ N} {j : Fin N} : j ∈ (last n h).idle ↔ j.val < N - n := by
  rw [last, mem_idle_range]
  have := j.isLt
  omega

end MemberWindow

/-- **The degree of round `j` of a tail-aligned block**, over all `N` rounds: the block's degree
`deg (j − (N − n))` in the rounds `j ≥ N − n` of the block, and `1`, the degree of an idle factor,
in the rounds before it. -/
def paddedDegree {n : ℕ} (N : ℕ) (deg : Fin n → ℕ) (j : Fin N) : ℕ :=
  if h : N - n ≤ j.val then deg ⟨j.val - (N - n), by have := j.isLt; omega⟩ else 1

/-- The padded degree in the round that binds variable `k` of the block is the block's degree. -/
theorem paddedDegree_last {n N : ℕ} (deg : Fin n → ℕ) (h : n ≤ N) (k : Fin n) :
    paddedDegree N deg ((MemberWindow.last n h).coords k) = deg k := by
  unfold paddedDegree
  split
  · exact congrArg deg (Fin.ext (Nat.add_sub_cancel_left ..))
  · exact absurd (Nat.le_add_right _ _) ‹_›

/-- Every padded round has degree at least one when the block's rounds have. -/
theorem paddedDegree_pos {n N : ℕ} {deg : Fin n → ℕ} (pos : ∀ j, 1 ≤ deg j) (j : Fin N) :
    1 ≤ paddedDegree N deg j := by
  unfold paddedDegree
  split
  · exact pos _
  · exact le_rfl

/-- **Padding a merged schedule is padding each block**: the padded degree of the pointwise larger
of two schedules is the larger of their padded degrees, since both are `1` before the block. -/
theorem paddedDegree_max {n N : ℕ} (deg deg' : Fin n → ℕ) (j : Fin N) :
    paddedDegree N (fun i => max (deg i) (deg' i)) j =
      max (paddedDegree N deg j) (paddedDegree N deg' j) := by
  unfold paddedDegree
  split
  · rfl
  · exact (max_self 1).symm

/-- **Padding twice is padding once**: a block of the last `n` of `M` rounds, padded to the last
`M` of `N` rounds, is the block of the last `n` of `N` rounds. A batch extended by two hosted
groups in turn thus has each block tail-aligned in all `N` rounds, as Rust's one merged schedule
has it (`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths`). -/
theorem paddedDegree_paddedDegree {n M N : ℕ} (deg : Fin n → ℕ) (hn : n ≤ M) (hM : M ≤ N)
    (j : Fin N) : paddedDegree N (paddedDegree M deg) j = paddedDegree N deg j := by
  have := j.isLt
  unfold paddedDegree
  split_ifs with h₁ h₂ h₃ h₃
  · exact congrArg deg (Fin.ext (show (j.val - (N - M)) - (M - n) = j.val - (N - n) by omega))
  · have h : M - n ≤ j.val - (N - M) := h₂
    omega
  · exact absurd (show M - n ≤ j.val - (N - M) by omega) h₂
  · rfl
  · omega
  · rfl

/-- **A group of hosted members**, from input claims of type `In` to output claims of type `Out`:
a batch of `rounds` rounds whose terms and output claims read its own point, the last `rounds`
coordinates of the batch point of the batch that hosts it. The fields are those of `Batch` with
the group's point for `Points`.

The type does not force Rust's shape: `window` may be any injection of a member's variables into
the rounds, `rounds` any number, and `degree` any positive schedule that bounds the members
(`Batch.MemberFacts`). Rust's groups satisfy `HostedGroup.TailAligned`: every member's window is
the suffix of the group's rounds, and the group has the most rounds of a member. Rust's `degree`
is the merged schedule of `HostSchedule::merge_widths`
(`crates/binary-jolt-verifier/src/stages/hosted.rs:95-119`): in each round, the largest degree
of a member active in it, and `1` where no member is. A member with no variables has the empty
window `MemberWindow.range rounds 0`, and a group of such members only has `rounds = 0`. The
claims of a hosted member are Rust's `Hosted::input`, its term `Hosted::terminal`
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 711-713 and 768). -/
structure HostedGroup (O : OracleBundle) (In Out : Type) where
  /-- The hosted members. -/
  Member : Type
  /-- The members are finitely many. -/
  [fintype : Fintype Member]
  /-- Members can be compared. -/
  [decEq : DecidableEq Member]
  /-- The number of rounds of the group; for a Rust group, the most rounds of a member
  (`HostedGroup.TailAligned`). -/
  rounds : ℕ
  /-- The window of each member in the group's rounds. -/
  window : Member → MemberWindow rounds
  /-- The degree of each round of the group. -/
  degree : Fin rounds → ℕ
  /-- Every round has degree at least one. -/
  degree_pos : ∀ j, 1 ≤ degree j
  /-- The member whose terminal is deferred, if any. -/
  deferred : Option Member
  /-- The values the prover sends for the group after the rounds. -/
  SentOut : Type
  /-- The input claim of each member. -/
  claim : In → Member → F128
  /-- The term of each member at the group's point, unweighted. -/
  term : In → (Fin rounds → F128) → SentOut → Member → F128
  /-- The output claims, from the group's point, the coefficients, the sent values and the
  residual of the deferred member. -/
  makeOutput : In → (Fin rounds → F128) → (Member → F128) → SentOut → Option F128 → Out
  /-- The polynomial of each member in its own variables. -/
  summand : In → O.Data → (m : Member) → MvPolynomial (Fin (window m).len) F128
  /-- The values the honest prover sends, from the group's point. -/
  honestSent : In → (Fin rounds → F128) → O.Data → SentOut
  /-- The input claims are true of the committed data. -/
  Pre : In → O.Data → Prop
  /-- The output claims are true of the committed data. -/
  Post : Out → O.Data → Prop

attribute [instance] HostedGroup.fintype HostedGroup.decEq

namespace HostedGroup

variable {O : OracleBundle} {In Out : Type} (G : HostedGroup O In Out)

/-- **The group as a batch on its own**, whose points are the batch point. It is Rust's
standalone batch of hosted members with no native member
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::standalone`), and it
states what the group's members must satisfy: `G.toBatch.MemberFacts`. -/
def toBatch : Batch O In Out where
  Member := G.Member
  rounds := G.rounds
  window := G.window
  degree := G.degree
  degree_pos := G.degree_pos
  deferred := G.deferred
  Points := Fin G.rounds → F128
  SentOut := G.SentOut
  points _ r := r
  claim := G.claim
  term := G.term
  makeOutput := G.makeOutput
  summand := G.summand
  honestSent := G.honestSent
  Pre := G.Pre
  Post := G.Post

/-- **A group of Rust's shape**: every member's window is the suffix of the group's rounds, so
that its variable `k` is bound in round `rounds − len + k`, and the group has the most rounds of a
member. Rust places each hosted member's window at the High end of the group
(`crates/binary-jolt-verifier/src/stages/hosted.rs:99-110`). For such a group,
`hostExtend_point_inr` gives Rust's endpoint point and `hostExtend_idleScale_inr` its idle factor,
which Rust multiplies by the member's coefficient to get the weight
(`crates/binary-jolt-verifier/src/stages/engine.rs:748-753`). The certificates do not need this
predicate. -/
structure TailAligned : Prop where
  /-- Each member binds its variable `k` in round `rounds − len + k`. -/
  suffix : ∀ m k, ((G.window m).coords k).val + (G.window m).len = G.rounds + k.val
  /-- The group has the most rounds of a member. -/
  longest : G.rounds = Finset.univ.sup fun m => (G.window m).len

/-- **What the group proves about its members**: the member facts of the group as a batch. -/
abbrev MemberFacts : Prop :=
  G.toBatch.MemberFacts

end HostedGroup

variable {O : OracleBundle} {In₀ Out₀ In₁ Out₁ : Type}

/-- **A batch extended by a hosted group.** The members are those of `base`, then those of `G`;
the rounds are `N = max n n_h`, for `n` native rounds and `n_h` rounds of the group. Both blocks
are tail-aligned: a native window is moved right by the native offset `N − n`, a window of the
group by `N − n_h`, as Rust's `Instance::new` places them
(`crates/binary-jolt-verifier/src/stages/engine.rs:598-628`). The degree of round `j` is
the larger of the two blocks' padded degrees, as `HostSchedule::merge_widths` computes it
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths`).

The input claims, sent values and output claims are pairs. The points are the native points of
the last `n` coordinates of the batch point `r`, Rust's `batch.points(point[native_offset..])`
(`engine.rs::verify`, line 740), with `r` itself, from which the group reads its point. Each
block's output claims receive the coefficients times the block's idle factor, so that the weight
of a deferred member they read is its weight over all `N` rounds, and the residual when the
deferred member is the block's. A native member that defers stays deferred; a member of the group
defers when no native member does, and `hostExtend_memberFacts` asks that at most one does, as
Rust rejects a second deferral (`engine.rs::verify`, lines 766-778). -/
def hostExtend (base : Batch O In₀ Out₀) (G : HostedGroup O In₁ Out₁) :
    Batch O (In₀ × In₁) (Out₀ × Out₁) where
  Member := base.Member ⊕ G.Member
  rounds := max base.rounds G.rounds
  window := Sum.elim (fun m => (base.window m).shiftRight _ (le_max_left _ _))
    fun m => (G.window m).shiftRight _ (le_max_right _ _)
  degree j := max (paddedDegree _ base.degree j) (paddedDegree _ G.degree j)
  degree_pos j := (paddedDegree_pos base.degree_pos j).trans (le_max_left _ _)
  deferred := base.deferred.elim (G.deferred.map .inr) (some ∘ .inl)
  Points := base.Points × (Fin (max base.rounds G.rounds) → F128)
  SentOut := base.SentOut × G.SentOut
  points x r := (base.points x.1 ((MemberWindow.last _ (le_max_left _ G.rounds)).point r), r)
  claim x := Sum.elim (base.claim x.1) (G.claim x.2)
  term x p sent := Sum.elim (base.term x.1 p.1 sent.1)
    (G.term x.2 ((MemberWindow.last _ (le_max_right base.rounds _)).point p.2) sent.2)
  makeOutput x p β sent residual :=
    (base.makeOutput x.1 p.1
        (fun m => β (.inl m) * (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale p.2)
        sent.1 (base.deferred.bind fun _ => residual),
      G.makeOutput x.2 ((MemberWindow.last _ (le_max_right base.rounds _)).point p.2)
        (fun m => β (.inr m) * (MemberWindow.last _ (le_max_right base.rounds _)).idleScale p.2)
        sent.2 (G.deferred.bind fun _ => residual))
  summand x d
    | .inl m => base.summand x.1 d m
    | .inr m => G.summand x.2 d m
  honestSent x p d := (base.honestSent x.1 p.1 d,
    G.honestSent x.2 ((MemberWindow.last _ (le_max_right base.rounds _)).point p.2) d)
  Pre x d := base.Pre x.1 d ∧ G.Pre x.2 d
  Post y d := base.Post y.1 d ∧ G.Post y.2 d

section

variable (base : Batch O In₀ Out₀) (G : HostedGroup O In₁ Out₁)

/-- **A native variable is bound at the native offset**: variable `k` of native member `m` is
bound in round `N − n + c`, where `c` is its round in the native batch, `N = max n n_h` and `n`
the number of native rounds. This is Rust's native window moved by `native_offset`
(`crates/binary-jolt-verifier/src/stages/engine.rs::Instance::new`, lines 598-606). -/
theorem hostExtend_coords_inl (m : base.Member) (k : Fin (base.window m).len) :
    (((hostExtend base G).window (.inl m)).coords k).val =
      max base.rounds G.rounds - base.rounds + ((base.window m).coords k).val :=
  rfl

/-- **A hosted variable is bound at the group's offset**: variable `k` of member `m` of the group
is bound in round `N − n_h + c`, where `c` is its round in the group. A member of `ℓ` rounds,
tail-aligned in the group, is thus at offset `N − ℓ`, Rust's
`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::member_offsets`. -/
theorem hostExtend_coords_inr (m : G.Member) (k : Fin (G.window m).len) :
    (((hostExtend base G).window (.inr m)).coords k).val =
      max base.rounds G.rounds - G.rounds + ((G.window m).coords k).val :=
  rfl

/-- **The member that the extended batch defers**: the native one if any, else the group's. -/
theorem hostExtend_deferred :
    (hostExtend base G).deferred = base.deferred.elim (G.deferred.map .inr) (some ∘ .inl) :=
  rfl

/-- **The extended batch defers no member** exactly when neither block does. -/
theorem hostExtend_deferred_eq_none :
    (hostExtend base G).deferred = none ↔ base.deferred = none ∧ G.deferred = none := by
  rw [hostExtend_deferred]
  rcases base.deferred with _ | m
  · rcases G.deferred with _ | g
    · exact iff_of_true rfl ⟨rfl, rfl⟩
    · exact iff_of_false (fun h => by cases h) fun h => by cases h.2
  · exact iff_of_false (fun h => by cases h) fun h => by cases h.1

/-- **The point of a hosted member** in the extended batch is its point in the group, at the
group's point. For a group of Rust's shape (`HostedGroup.TailAligned`) these are the coordinates
of the batch point `r` from the member's offset on, Rust's endpoint point `point[start..]`
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 766-767 and 779-783). -/
theorem hostExtend_point_inr (m : G.Member) (r : Fin (max base.rounds G.rounds) → F128) :
    ((hostExtend base G).window (.inr m)).point r =
      (G.window m).point ((MemberWindow.last _ (le_max_right base.rounds _)).point r) :=
  rfl

/-- **The weight of a hosted member over all rounds** is its idle factor in the group, at the
group's point, times the idle factor `∏_{j < N − n_h} (1 − r_j)` of the group's block. For a
group of Rust's shape (`HostedGroup.TailAligned`), its coefficient times this factor is Rust's
endpoint weight, the coefficient times the member's output scale
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 748-753 and 779-783). -/
theorem hostExtend_idleScale_inr (m : G.Member) (r : Fin (max base.rounds G.rounds) → F128) :
    ((hostExtend base G).window (.inr m)).idleScale r =
      (MemberWindow.last _ (le_max_right base.rounds _)).idleScale r *
        (G.window m).idleScale ((MemberWindow.last _ (le_max_right base.rounds _)).point r) :=
  MemberWindow.idleScale_comp _ _ _

/-- **The weight of a native member over all rounds**, as for `hostExtend_idleScale_inr`, with
the native block's idle factor `∏_{j < N − n} (1 − r_j)`. -/
theorem hostExtend_idleScale_inl (m : base.Member) (r : Fin (max base.rounds G.rounds) → F128) :
    ((hostExtend base G).window (.inl m)).idleScale r =
      (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale r *
        (base.window m).idleScale ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) :=
  MemberWindow.idleScale_comp _ _ _

end

/-- The degree of a polynomial renamed along an injective map `f` of variables: at most `deg j`
in every variable `j`, if the polynomial has degree at most `deg (f k)` in each variable `k`. -/
theorem degreeOf_rename_le {n N : ℕ} {f : Fin n → Fin N} (inj : Function.Injective f)
    {deg : Fin N → ℕ} {p : MvPolynomial (Fin n) F128} (h : ∀ k, p.degreeOf k ≤ deg (f k))
    (j : Fin N) : (MvPolynomial.rename f p).degreeOf j ≤ deg j := by
  by_cases hj : ∃ k, f k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [MvPolynomial.degreeOf_rename_of_injective inj k]
    exact h k
  · have zero : (MvPolynomial.rename f p).degreeOf j = 0 := by
      by_contra hne
      obtain ⟨k, -, hk⟩ := MvPolynomial.mem_vars_rename _ _
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
      exact hj ⟨k, hk⟩
    rw [zero]
    exact Nat.zero_le _

/-- **A side family of the native batch, in the extended batch.** Each side polynomial `h_i` of
`base`, in the native rounds, becomes the polynomial in all `N` rounds that reads its variable
`k` in round `N − n + k`; its side output claim is the native one, which says that `h_i` vanishes
at the native point, the last `n` coordinates of the batch point. -/
def hostExtendSide {base : Batch O In₀ Out₀} {G : HostedGroup O In₁ Out₁} {ι : Type}
    (S : base.Side ι) : (hostExtend base G).Side ι where
  poly x d i := MvPolynomial.rename (MemberWindow.last _ (le_max_left _ G.rounds)).coords
    (S.poly x.1 d i)
  degree_le x d i := degreeOf_rename_le (MemberWindow.last _ _).injective fun k =>
    (S.degree_le x.1 d i k).trans
      ((paddedDegree_last base.degree (le_max_left _ G.rounds) k).symm.trans_le
        (le_max_left _ _))
  post y d := S.post y.1 d
  post_iff x d r _ _ _ :=
    (S.post_iff _ _ _ _ _ _).trans <| forall_congr' fun i => Eq.to_iff <| congrArg (· = 0)
      (MvPolynomial.eval_rename (MemberWindow.last _ (le_max_left _ G.rounds)).coords r
        (S.poly x.1 d i)).symm

/-- **A side family of the hosted group, in the extended batch.** Each side polynomial `h_i` of
the group, in the group's rounds, becomes the polynomial in all `N` rounds that reads its variable
`k` in round `N − n_h + k`; its side output claim is the group's, which says that `h_i` vanishes
at the group's point, the last `n_h` coordinates of the batch point. Such a family is an identity
that the hosted rounds reduce beside the group's sums, as the address mirrors and the port
overlap of misaligned access do on `router.cycles`. -/
def hostExtendGroupSide {base : Batch O In₀ Out₀} {G : HostedGroup O In₁ Out₁} {ι : Type}
    (S : G.toBatch.Side ι) : (hostExtend base G).Side ι where
  poly x d i := MvPolynomial.rename (MemberWindow.last _ (le_max_right base.rounds _)).coords
    (S.poly x.2 d i)
  degree_le x d i := degreeOf_rename_le (MemberWindow.last _ _).injective fun k =>
    (S.degree_le x.2 d i k).trans
      ((paddedDegree_last G.degree (le_max_right base.rounds _) k).symm.trans_le
        (le_max_right _ _))
  post y d := S.post y.2 d
  post_iff x d r _ _ _ :=
    (S.post_iff _ _ _ _ _ _).trans <| forall_congr' fun i => Eq.to_iff <| congrArg (· = 0)
      (MvPolynomial.eval_rename (MemberWindow.last _ (le_max_right base.rounds _)).coords r
        (S.poly x.2 d i)).symm

end BinaryJoltQed.Piop.Stages
