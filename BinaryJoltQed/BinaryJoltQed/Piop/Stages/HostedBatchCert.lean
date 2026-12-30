import BinaryJoltQed.Piop.Stages.HostedBatch

/-!
# A batch extended by hosted members is certified

This file proves that a native batch extended by a hosted group (`hostExtend`) is a certified
stage when the native members and the group's members satisfy their member facts and at most one
of the two blocks defers a member. Its error is the error of a batch over the merged schedule,
`(1 + ∑_j deg_j) / |F|`, where `deg_j` is the larger of the two blocks' padded degrees in round
`j`; a block contributes `1` to this maximum in a round before it starts.

The member facts carry over block by block. A member's polynomial, window and point in the
extended batch are those of its block, moved to the tail, and its idle factor over all `N` rounds
is the block's idle factor times its own (`MemberWindow.idleScale_comp`). The extended batch hands
each block its coefficients times the block's idle factor, so the residual of a deferred member,
which the extended batch's verifier computes with the member's weight over all rounds, is the
residual the block's own facts describe.

## Main statements

* `hostExtendOn_memberFacts`: the member facts of a batch extended by a group that reads the
  native block, from those of the native batch and of the group, when at most one of them defers
  a member. A term of the group may use the native output claims.
* `hostExtendOn_stage_cert`, `hostExtendOn_stageWithSide_cert`: that batch is certified.
* `hostExtend_memberFacts`: the same for a group that ignores the native block.
* `hostExtendOn_errBound`, `hostExtend_errBound`: the error of the extended batch in closed form.
* `hostExtend_stage_cert`, `hostExtend_stageWithSide_cert`: the extended batch is certified, also
  with a side family of the native batch.
* `hostExtend_stageWithGroupSide_cert`, `hostExtend_stageWithSides_cert`: the same with a side
  family of the group, or of both blocks, at no extra error (`hostExtend_stageWithSides_errBound`).
* `hostExtend_residual_inr`: the residual of a deferred hosted member, with its weight and point
  over all rounds, Rust's endpoint.
* `hostExtend_hostExtend_errBound`, `hostExtend_hostExtend_stage_cert`: a batch extended by two
  groups in turn has the error of the one merged schedule and is certified when at most one of
  the three blocks defers a member.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810): the run of the merged
  batch; the rejection of a second deferral (lines 766-778) and the endpoints (lines 779-793).
* `crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths` (lines 95-119):
  the merged degrees.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open Verifier.Transcript (F128)
open scoped ENNReal NNReal

variable {O : OracleBundle} {In₀ Out₀ In₁ Out₁ : Type} {base : Batch O In₀ Out₀}

section On

variable {G : HostedGroupOn base In₁ Out₁}

/-- The extended batch defers a native member exactly when the native batch defers it. -/
private theorem deferred_inl {m : base.Member} :
    (hostExtendOn base G).deferred = some (.inl m) ↔ base.deferred = some m := by
  change base.deferred.elim (G.deferred.map Sum.inr) (some ∘ Sum.inl) = _ ↔ _
  rcases base.deferred with _ | m₀
  · rcases G.deferred with _ | g
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩

/-- The extended batch defers a member of the group exactly when the group defers it, when at
most one of the two defers a member. -/
private theorem deferred_inr (hDef : base.deferred = none ∨ G.deferred = none) {m : G.Member} :
    (hostExtendOn base G).deferred = some (.inr m) ↔ G.deferred = some m := by
  change base.deferred.elim (G.deferred.map Sum.inr) (some ∘ Sum.inl) = _ ↔ _
  rcases hb : base.deferred with _ | m₀
  · rcases G.deferred with _ | g
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩
  · rw [hDef.resolve_left fun h => by cases hb.symm.trans h]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- The weighted value of a native member in the extended batch: its coefficient times the native
block's idle factor, times its idle factor and its value at the native point. -/
private theorem weight_inl (x : In₀ × In₁) (d : O.Data)
    (r : Fin (hostExtendOn base G).rounds → F128) (β : (hostExtendOn base G).Member → F128)
    (m : base.Member) :
    β (.inl m) * ((hostExtendOn base G).window (.inl m)).idleScale r *
        (hostExtendOn base G).memberValue x d r (.inl m) =
      β (.inl m) * (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale r *
        (base.window m).idleScale ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) *
        base.memberValue x.1 d ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) m := by
  have scale : ((hostExtendOn base G).window (.inl m)).idleScale r =
      (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale r *
        (base.window m).idleScale ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) :=
    MemberWindow.idleScale_comp _ _ _
  rw [scale, ← mul_assoc]
  rfl

/-- The weighted value of a member of the group in the extended batch, as for `weight_inl`. -/
private theorem weight_inr (x : In₀ × In₁) (d : O.Data)
    (r : Fin (hostExtendOn base G).rounds → F128) (β : (hostExtendOn base G).Member → F128)
    (m : G.Member) :
    β (.inr m) * ((hostExtendOn base G).window (.inr m)).idleScale r *
        (hostExtendOn base G).memberValue x d r (.inr m) =
      β (.inr m) * (MemberWindow.last _ (le_max_right base.rounds _)).idleScale r *
        (G.window m).idleScale ((MemberWindow.last _ (le_max_right base.rounds _)).point r) *
        G.memberValue x d ((MemberWindow.last _ (le_max_right base.rounds _)).point r)
          m := by
  have scale : ((hostExtendOn base G).window (.inr m)).idleScale r =
      (MemberWindow.last _ (le_max_right base.rounds _)).idleScale r *
        (G.window m).idleScale ((MemberWindow.last _ (le_max_right base.rounds _)).point r) :=
    MemberWindow.idleScale_comp _ _ _
  rw [scale, ← mul_assoc]
  rfl

/-- The honest residual that the native block receives is the one its own facts describe. -/
private theorem bind_inl (x : In₀ × In₁) (d : O.Data)
    (r : Fin (hostExtendOn base G).rounds → F128) (β : (hostExtendOn base G).Member → F128) :
    (base.deferred.bind fun _ => (hostExtendOn base G).deferred.map fun m =>
        β m * ((hostExtendOn base G).window m).idleScale r *
          (hostExtendOn base G).memberValue x d r m) =
      base.deferred.map fun m =>
        β (.inl m) * (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale r *
          (base.window m).idleScale ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) *
          base.memberValue x.1 d ((MemberWindow.last _ (le_max_left _ G.rounds)).point r) m := by
  rcases hb : base.deferred with _ | m
  · rfl
  · rw [deferred_inl.mpr hb]
    exact congrArg some (weight_inl x d r β m)

/-- The honest residual that the group receives is the one its own facts describe. -/
private theorem bind_inr (hDef : base.deferred = none ∨ G.deferred = none) (x : In₀ × In₁)
    (d : O.Data) (r : Fin (hostExtendOn base G).rounds → F128)
    (β : (hostExtendOn base G).Member → F128) :
    (G.deferred.bind fun _ => (hostExtendOn base G).deferred.map fun m =>
        β m * ((hostExtendOn base G).window m).idleScale r *
          (hostExtendOn base G).memberValue x d r m) =
      G.deferred.map fun m =>
        β (.inr m) * (MemberWindow.last _ (le_max_right base.rounds _)).idleScale r *
          (G.window m).idleScale
            ((MemberWindow.last _ (le_max_right base.rounds _)).point r) *
          G.memberValue x d
            ((MemberWindow.last _ (le_max_right base.rounds _)).point r) m := by
  rcases hg : G.deferred with _ | m
  · rfl
  · rw [(deferred_inr hDef).mpr hg]
    exact congrArg some (weight_inr x d r β m)

/-- **The member facts of a batch extended by a group that reads the native block.** If the
native members satisfy `Batch.MemberFacts`, the group's members satisfy
`HostedGroupOn.MemberFacts`, and at most one of the two blocks defers a member, then the members
of the extended batch satisfy `Batch.MemberFacts`. The last premise is Rust's rule that a batch
defers at most one terminal (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines
766-778); without it the extended batch would defer only the native member and read the group's
deferred term, which its facts do not describe. -/
theorem hostExtendOn_memberFacts (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) : (hostExtendOn base G).MemberFacts where
  degree_le x d
    | .inl m, k => (hB.degree_le x.1 d m k).trans <|
        (paddedDegree_last base.degree (le_max_left _ G.rounds) _).symm.trans_le (le_max_left _ _)
    | .inr m, k => (hE.degree_le x d m k).trans <|
        (paddedDegree_last G.degree (le_max_right base.rounds _) _).symm.trans_le
          (le_max_right _ _)
  claim_of_pre x d pre
    | .inl m => hB.claim_of_pre x.1 d pre.1 m
    | .inr m => hE.claim_of_pre x d pre.2 m
  pre_of_claim x d h :=
    ⟨hB.pre_of_claim x.1 d fun m => h (.inl m), hE.pre_of_claim x d fun m => h (.inr m)⟩
  honest_term x d r m pre ndef := match m with
    | .inl m => hB.honest_term x.1 d _ m pre.1 fun h => ndef (deferred_inl.mpr h)
    | .inr m => hE.honest_term x d r m pre.1 pre.2 fun h => ndef ((deferred_inr hDef).mpr h)
  honest_post x d r β pre := by
    refine ⟨?_, ?_⟩
    · have post := hB.honest_post x.1 d
        ((MemberWindow.last _ (le_max_left _ G.rounds)).point r)
        (fun m => β (.inl m) * (MemberWindow.last _ (le_max_left _ G.rounds)).idleScale r) pre.1
      rw [← bind_inl] at post
      exact post
    · have post := hE.honest_post x d
        ((MemberWindow.last _ (le_max_right base.rounds _)).point r)
        (fun m => β (.inr m) * (MemberWindow.last _ (le_max_right base.rounds _)).idleScale r)
        pre.2
      rw [← bind_inr hDef] at post
      exact post
  term_of_post x d r β sent residual post m ndef := match m with
    | .inl m => hB.term_of_post x.1 d _ _ sent.1 _ post.1 m fun h => ndef (deferred_inl.mpr h)
    | .inr m => hE.term_of_post x d r _ sent.1 _ _ sent.2 _ post.1 post.2 m fun h =>
        ndef ((deferred_inr hDef).mpr h)
  residual_of_post x d r β sent residual post m hm := match m with
    | .inl m => by
      have hb := deferred_inl.mp hm
      have native := hB.residual_of_post x.1 d _ _ sent.1 _ post.1 m hb
      rw [hb] at native
      exact native.trans (congrArg some (weight_inl x d r β m).symm)
    | .inr m => by
      have hg := (deferred_inr hDef).mp hm
      have group := hE.residual_of_post x d _ _ sent.2 _ post.2 m hg
      rw [hg] at group
      exact group.trans (congrArg some (weight_inr x d r β m).symm)

/-- **A batch extended by a group that reads the native block is certified** when the native
members and the group's members satisfy their member facts and at most one of the two blocks
defers a member. -/
theorem hostExtendOn_stage_cert (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) : (hostExtendOn base G).stage.Cert :=
  (hostExtendOn base G).stage_cert (hostExtendOn_memberFacts hB hE hDef)

/-- **The same with a side family of the native batch**, moved to the native rounds at the tail
(`hostExtendOnSide`). -/
theorem hostExtendOn_stageWithSide_cert {ι : Type} (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) (S : base.Side ι) :
    ((hostExtendOn base G).stageWithSide (hostExtendOnSide S)).Cert :=
  Batch.stageWithSide_cert (hostExtendOn_memberFacts hB hE hDef) _

end On

variable {G : HostedGroup O In₁ Out₁}

/-- **The member facts of a batch extended by a hosted group.** If the native members satisfy
`Batch.MemberFacts`, the group's members satisfy `HostedGroup.MemberFacts`, and at most one of the
two blocks defers a member, then the members of the extended batch satisfy `Batch.MemberFacts`:
`hostExtendOn_memberFacts` at the group that ignores the native block. -/
theorem hostExtend_memberFacts (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) : (hostExtend base G).MemberFacts :=
  hostExtendOn_memberFacts hB (hE.on base) hDef

/-- **The error of a batch extended by a group that reads the native block** is
`(1 + ∑_j deg_j) / |F|` over the `N = max n n_h` rounds, where `deg_j` is the larger of the
native and the group's padded degrees in round `j`: `1 / |F|` at the coefficients and
`deg_j / |F|` at round `j`. -/
theorem hostExtendOn_errBound (base : Batch O In₀ Out₀) (G : HostedGroupOn base In₁ Out₁) :
    (hostExtendOn base G).errBound =
      (1 + ∑ j : Fin (max base.rounds G.rounds),
        ((max (paddedDegree _ base.degree j) (paddedDegree _ G.degree j) : ℕ) : ℝ≥0∞)) /
        Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [BatchSpec.errBound]
  simp only [ENNReal.coe_div q, ENNReal.coe_natCast]
  simp only [div_eq_mul_inv, add_mul, one_mul, Finset.sum_mul]
  rfl

variable (base G) in
/-- **The error of a batch extended by a hosted group**: `hostExtendOn_errBound` at the group
that ignores the native block. -/
theorem hostExtend_errBound : (hostExtend base G).errBound =
    (1 + ∑ j : Fin (max base.rounds G.rounds),
      ((max (paddedDegree _ base.degree j) (paddedDegree _ G.degree j) : ℕ) : ℝ≥0∞)) /
      Fintype.card F128 :=
  hostExtendOn_errBound base (G.on base)

/-- **A batch extended by a hosted group is certified** when the native members and the group's
members satisfy their member facts and at most one of the two blocks defers a member, at the
error `hostExtend_errBound`. -/
theorem hostExtend_stage_cert (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) : (hostExtend base G).stage.Cert :=
  (hostExtend base G).stage_cert (hostExtend_memberFacts hB hE hDef)

/-- **A batch extended by a hosted group, with a side family of the native batch, is certified**,
at the extended batch's errors: the side polynomials, moved to the native rounds at the tail
(`hostExtendSide`), have at most the merged degree in each round. -/
theorem hostExtend_stageWithSide_cert {ι : Type} (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hDef : base.deferred = none ∨ G.deferred = none) (S : base.Side ι) :
    ((hostExtend base G).stageWithSide (hostExtendSide S)).Cert :=
  Batch.stageWithSide_cert (hostExtend_memberFacts hB hE hDef) _

/-- **A batch extended by a hosted group, with a side family of the group, is certified**, at the
extended batch's errors: the group's side polynomials, moved to the group's rounds at the tail
(`hostExtendGroupSide`), have at most the merged degree in each round. -/
theorem hostExtend_stageWithGroupSide_cert {ι : Type} (hB : base.MemberFacts)
    (hE : G.MemberFacts) (hDef : base.deferred = none ∨ G.deferred = none)
    (S : G.toBatch.Side ι) :
    ((hostExtend base G).stageWithSide (hostExtendGroupSide (base := base) S)).Cert :=
  Batch.stageWithSide_cert (hostExtend_memberFacts hB hE hDef) _

/-- **A batch extended by a hosted group, with side families of both blocks, is certified**: the
native family and the group's, as one family (`Batch.Side.prod`), whose side claim is both side
claims and whose side output claim is both side output claims. Its error is the extended batch's
error (`hostExtend_stageWithSides_errBound`): the side families add no error. -/
theorem hostExtend_stageWithSides_cert {ι₀ ι₁ : Type} (hB : base.MemberFacts)
    (hE : G.MemberFacts) (hDef : base.deferred = none ∨ G.deferred = none) (S₀ : base.Side ι₀)
    (S₁ : G.toBatch.Side ι₁) :
    ((hostExtend base G).stageWithSide
      ((hostExtendSide S₀).prod (hostExtendGroupSide (base := base) S₁))).Cert :=
  Batch.stageWithSide_cert (hostExtend_memberFacts hB hE hDef) _

/-- **The side families add no error**: the extended batch with side families of both blocks has
the error of the extended batch, `hostExtend_errBound`. -/
theorem hostExtend_stageWithSides_errBound {ι₀ ι₁ : Type} (S₀ : base.Side ι₀)
    (S₁ : G.toBatch.Side ι₁) :
    ((hostExtend base G).stageWithSide
      ((hostExtendSide S₀).prod (hostExtendGroupSide (base := base) S₁))).errBound =
      (hostExtend base G).errBound :=
  rfl

/-! ### A deferred hosted member

In Rust's verifier only hosted members defer. `native_terminal` gives a term for every native
member (`crates/binary-jolt-verifier/src/stages/engine.rs:552-558`, called at `engine.rs:754`),
and `verify` defers a hosted member whose `terminal` returns `None` (lines 766-777). The deferring
member's endpoint carries its point `point[start..]`, its weight, the coefficient times its output
scale, and the residual, the final value minus the expected sum of the other members (lines
779-793). A native block that defers arises when the native block is itself an extended batch
whose group defers, as in a batch extended by two groups in turn. -/

/-- **The extended batch defers the group's deferred member** when no native member defers. -/
theorem hostExtend_deferred_inr (hb : base.deferred = none) {m : G.Member}
    (hm : G.deferred = some m) : (hostExtend base G).deferred = some (.inr m) := by
  rw [hostExtend_deferred, hb, hm]
  rfl

/-- **The endpoint of a deferred hosted member.** If the group defers member `m`, true output
claims of the group give the residual that the extended batch passes it as `β_m s_m(r) f_m(r_m)`,
with `s_m` the member's idle factor over all `N` rounds (`hostExtend_idleScale_inr`) and `r_m`
its point (`hostExtend_point_inr`). When no native member defers, the extended batch defers `m`
(`hostExtend_deferred_inr`) and that residual is `v' − ∑_{m' ≠ m} β_{m'} s_{m'}(r) t_{m'}`. These
are the weight, the point and the residual of Rust's endpoint
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 779-793), and only the group's
facts are used. -/
theorem hostExtend_residual_inr (hE : G.MemberFacts) {m : G.Member} (hm : G.deferred = some m)
    (x : In₀ × In₁) (d : O.Data)
    (r : Fin (hostExtend base G).rounds → F128) (β : (hostExtend base G).Member → F128)
    (sent : (hostExtend base G).SentOut) (residual : Option F128)
    (post : G.Post ((hostExtend base G).makeOutput x ((hostExtend base G).points x r) β sent
      residual).2 d) :
    residual = some (β (.inr m) * ((hostExtend base G).window (.inr m)).idleScale r *
      (hostExtend base G).memberValue x d r (.inr m)) := by
  have group := hE.residual_of_post x.2 d _ _ sent.2 _ post m hm
  have bind : ((G.on base).deferred.bind fun _ => residual) = residual := by
    show (G.deferred.bind fun _ => residual) = residual
    rw [hm]; rfl
  rw [bind] at group
  exact group.trans (congrArg some (weight_inr (G := G.on base) x d r β m).symm)

/-! ### A batch extended by two hosted groups in turn

A stage that hosts two groups, such as `memory.bytecode` with a record reduction and a port group,
is `hostExtend (hostExtend base G₁) G₂`. Rust's verifier merges all hosted members into one list
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 711-713 and 766-786), with one
schedule over `N = max n n₁ n₂` rounds
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths`). The iterated
extension is not equal to one extension by a merged group: its input claims are
`(In₀ × In₁) × In₂`, not `In₀ × (In₁ × In₂)`, and its native points pass through the first
extension's batch point. It has the merged schedule, though: each block is tail-aligned in all
`N` rounds, the degree of round `j` is the largest of the three padded degrees, so its error is
that of the one merged schedule, and it is certified when at most one of the three blocks defers
a member. -/

section Twice

variable {In₂ Out₂ : Type} (base G) (G₂ : HostedGroup O In₂ Out₂)

/-- **The merged degrees of two groups hosted in turn**: the degree of round `j` is the largest
of the three blocks' degrees padded to all `N` rounds. -/
theorem hostExtend_hostExtend_degree (j : Fin (max (max base.rounds G.rounds) G₂.rounds)) :
    (hostExtend (hostExtend base G) G₂).degree j =
      max (max (paddedDegree _ base.degree j) (paddedDegree _ G.degree j))
        (paddedDegree _ G₂.degree j) := by
  show max (paddedDegree _ (fun i => max (paddedDegree _ base.degree i)
    (paddedDegree _ G.degree i)) j) _ = _
  rw [paddedDegree_max]
  exact congrArg₂ max (congrArg₂ max
    (paddedDegree_paddedDegree base.degree (le_max_left _ _) (le_max_left _ _) j)
    (paddedDegree_paddedDegree G.degree (le_max_right _ _) (le_max_left _ _) j)) rfl

/-- **A native variable of a batch with two hosted groups** is bound in round `N − n + c`, where
`c` is its round in the native batch: the native offset of the one merged schedule. -/
theorem hostExtend_hostExtend_coords_native (m : base.Member) (k : Fin (base.window m).len) :
    (((hostExtend (hostExtend base G) G₂).window (.inl (.inl m))).coords k).val =
      max (max base.rounds G.rounds) G₂.rounds - base.rounds + ((base.window m).coords k).val := by
  show max (max base.rounds G.rounds) G₂.rounds - max base.rounds G.rounds +
    (max base.rounds G.rounds - base.rounds + ((base.window m).coords k).val) = _
  have := ((base.window m).coords k).isLt
  omega

/-- **A variable of the first group** is bound in round `N − n₁ + c`, where `c` is its round in
the group: the group's offset in the one merged schedule. -/
theorem hostExtend_hostExtend_coords_first (m : G.Member) (k : Fin (G.window m).len) :
    (((hostExtend (hostExtend base G) G₂).window (.inl (.inr m))).coords k).val =
      max (max base.rounds G.rounds) G₂.rounds - G.rounds + ((G.window m).coords k).val := by
  show max (max base.rounds G.rounds) G₂.rounds - max base.rounds G.rounds +
    (max base.rounds G.rounds - G.rounds + ((G.window m).coords k).val) = _
  have := ((G.window m).coords k).isLt
  omega

/-- **The error of a batch extended by two groups in turn** is the error of the one merged
schedule, `(1 + ∑_j deg_j) / |F|` over `N = max n n₁ n₂` rounds, where `deg_j` is the largest of
the three blocks' padded degrees in round `j`. -/
theorem hostExtend_hostExtend_errBound : (hostExtend (hostExtend base G) G₂).errBound =
    (1 + ∑ j : Fin (max (max base.rounds G.rounds) G₂.rounds),
      ((max (max (paddedDegree _ base.degree j) (paddedDegree _ G.degree j))
        (paddedDegree _ G₂.degree j) : ℕ) : ℝ≥0∞)) / Fintype.card F128 := by
  rw [hostExtend_errBound]
  congr 2
  exact Finset.sum_congr rfl fun j _ =>
    congrArg Nat.cast (hostExtend_hostExtend_degree base G G₂ j)

variable {base G G₂}

/-- **A batch extended by two groups in turn is certified** when the three blocks satisfy their
member facts and at most one of them defers a member, at the error
`hostExtend_hostExtend_errBound`. The first deferral premise says that the native block and the
first group do not both defer, the second that the second group does not defer beside either. If
the first group defers, the outer extension's native block defers, the case Rust reaches with a
deferred member listed before another hosted group
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`, lines 766-778). -/
theorem hostExtend_hostExtend_stage_cert (hB : base.MemberFacts) (hE : G.MemberFacts)
    (hE₂ : G₂.MemberFacts) (hDef : base.deferred = none ∨ G.deferred = none)
    (hDef₂ : (base.deferred = none ∧ G.deferred = none) ∨ G₂.deferred = none) :
    (hostExtend (hostExtend base G) G₂).stage.Cert :=
  hostExtend_stage_cert (hostExtend_memberFacts hB hE hDef) hE₂
    (hDef₂.imp_left (hostExtend_deferred_eq_none _ _).mpr)

/-- **A batch extended by two groups in turn, with a side family of each block, is certified**,
at the error `hostExtend_hostExtend_errBound`: the native family moved twice to the tail, the
first group's family moved to the tail of the first extension and then again, and the second
group's family. -/
theorem hostExtend_hostExtend_stageWithSides_cert {ι₀ ι₁ ι₂ : Type} (hB : base.MemberFacts)
    (hE : G.MemberFacts) (hE₂ : G₂.MemberFacts) (hDef : base.deferred = none ∨ G.deferred = none)
    (hDef₂ : (base.deferred = none ∧ G.deferred = none) ∨ G₂.deferred = none)
    (S₀ : base.Side ι₀) (S₁ : G.toBatch.Side ι₁) (S₂ : G₂.toBatch.Side ι₂) :
    ((hostExtend (hostExtend base G) G₂).stageWithSide
      ((hostExtendSide ((hostExtendSide S₀).prod (hostExtendGroupSide (base := base) S₁))).prod
        (hostExtendGroupSide (base := hostExtend base G) S₂))).Cert :=
  Batch.stageWithSide_cert (hostExtend_memberFacts (hostExtend_memberFacts hB hE hDef) hE₂
    (hDef₂.imp_left (hostExtend_deferred_eq_none _ _).mpr)) _

end Twice

end BinaryJoltQed.Piop.Stages
