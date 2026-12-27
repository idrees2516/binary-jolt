import BinaryJoltQed.Piop.Chains.Defs.MergedTick
import BinaryJoltQed.Piop.Chains.Proofs.Tick

/-!
# Security of the shared tick with a merged draw

A draw from `C₁` and a following draw from `C₂`, with no message between, can be one draw from
`C₁ × C₂`. Its round-by-round error is the sum of the two errors (`drawThen_merge_secure`). The
merged tick uses this for the last draw of the second opening and the batching coefficients. It
is complete and round-by-round sound with the error `mergedTickError` (`mergedTick_secure`).

## Main statements

* `prob_prod_le_add`: two uniform draws as one, at the sum of the two bounds.
* `drawThen_secure`: one draw, then a map, is secure from a bound on the draw.
* `drawThen_merge_secure`: two draws merged into one, at the sum of the two errors.
* `mergedTick_secure`: the merged tick is complete and sound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### Two draws as one -/

/-- **Two uniform draws as one, at the sum of the two bounds.** Draw `a` from `A` and `b` from
`B`. Suppose the event `G` on `a` has probability at most `ε₁`. Suppose that, for each `a`
outside `G`, the event `E` on `(a, b)` has probability at most `ε₂`. Then `E` on a uniform pair
has probability at most `ε₁ + ε₂`. A uniform pair is a uniform `a`, then an independent `b`. -/
theorem prob_prod_le_add {A B : Type} [SampleableType A] [SampleableType B] {G : A → Prop}
    {E : A × B → Prop} {ε₁ ε₂ : ℝ≥0∞} (first : Pr{let a ← $ᵗ A}[G a] ≤ ε₁)
    (second : ∀ a, ¬ G a → Pr{let b ← $ᵗ B}[E (a, b)] ≤ ε₂) :
    Pr{let ab ← $ᵗ (A × B)}[E ab] ≤ ε₁ + ε₂ := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  refine (prEvent_bind_le_prEvent_add ($ᵗ A) (fun a => $ᵗ B >>= fun b => pure (a, b)) G E
    fun a ha => ?_).trans (add_le_add first le_rfl)
  simpa only [bind_pure_comp, prEvent_map, Function.comp_def] using second a ha

/-- **One draw, then a map, is secure.** The step draws `c` from `C` and outputs `f x c`.
* Completeness: from `L`, every draw lands in `M`.
* Soundness: from outside `L`, a uniform draw lands in `M` with probability at most `ε`.
The step has no check, so the verifier accepts exactly when the output lies in `M`. -/
theorem drawThen_secure {C : Type} [SampleableType C] (f : X → C → Y)
    {L : Set (X × O.Data)} {M : Set (Y × O.Data)} {ε : ℝ≥0∞}
    (complete : ∀ x d, (x, d) ∈ L → ∀ c, (f x c, d) ∈ M)
    (sound : ∀ x d, (x, d) ∉ L → Pr{let c ← $ᵗ C}[(f x c, d) ∈ M] ≤ ε) :
    Secure True (drawThen (O := O) f) L M M (fun _ => ε) where
  complete _ := by
    rintro ⟨x, d⟩ w hx obs hobs
    simp only [Choreo.jointRun, drawThen, Choreo.withInputOracles] at hobs
    rw [Choreo.jointRunAux_challenge] at hobs
    simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
    obtain ⟨c, -, _, rfl, rfl⟩ := hobs
    exact ⟨rfl, complete x d hx c⟩
  sound := RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨x, d⟩ hx =>
    .oracleChallenge (fun c => (f x c, d) ∈ M) (fun _ => sound x d hx) fun _ =>
      .done fun bad acc => bad ((Choreo.oracleVerifier_validAcceptance_iff _ _ _ _ _).mp acc).2

/-- **Two draws merged into one, at the sum of the two errors.** The first draw maps `x` to
`f x c₁`; it is secure from `L` to `M` with error `ε₁`. The second maps `y` to `g y c₂`; it is
secure from `M` to `N` with error `ε₂`. Then one draw of the pair `(c₁, c₂)` is secure from `L`
to `N` with error `ε₁ + ε₂`.

Each draw is given by its completeness and its bound, as in `drawThen_secure`. Rust's Keccak
opening ends with the product point, and the batching coefficients follow with no message. So
the point's draw and the coefficients' draw merge this way. -/
theorem drawThen_merge_secure {Z C₁ C₂ : Type} [SampleableType C₁] [SampleableType C₂]
    (f : X → C₁ → Y) (g : Y → C₂ → Z) {L : Set (X × O.Data)} {M : Set (Y × O.Data)}
    {N : Set (Z × O.Data)} {ε₁ ε₂ : ℝ≥0∞}
    (completeFirst : ∀ x d, (x, d) ∈ L → ∀ c, (f x c, d) ∈ M)
    (soundFirst : ∀ x d, (x, d) ∉ L → Pr{let c ← $ᵗ C₁}[(f x c, d) ∈ M] ≤ ε₁)
    (completeSecond : ∀ y d, (y, d) ∈ M → ∀ c, (g y c, d) ∈ N)
    (soundSecond : ∀ y d, (y, d) ∉ M → Pr{let c ← $ᵗ C₂}[(g y c, d) ∈ N] ≤ ε₂) :
    Secure True (drawThen (O := O) fun x (c : C₁ × C₂) => g (f x c.1) c.2) L N N
      (fun _ => ε₁ + ε₂) :=
  drawThen_secure _ (fun x d hx c => completeSecond _ d (completeFirst x d hx c.1) c.2)
    fun x d hx => prob_prod_le_add (G := fun c₁ => (f x c₁, d) ∈ M) (soundFirst x d hx)
      fun _ h => soundSecond _ d h

/-! ### The pieces of the merged tick -/

/-- The combined claim is right: the coefficients against the two claimed sums give the
coefficients against the two sums over the cube. -/
def combinedLanguage (u : Layer O X) (v : Layer O Y) :
    Set ((u.Claim × v.Claim × Combined) × O.Data) :=
  {z | z.1.2.2.1 = z.1.2.2.2.1 ⬝ᵥ
    ![cubeSum (u.summand z.1.1 z.2), cubeSum (v.summand z.1.2.1 z.2)]}

/-- The coefficients against two claims, as the merged draw forms them. -/
private def combineWith (u : Layer O X) (v : Layer O Y) (c : u.Claim × v.Claim)
    (coefficients : Fin 2 → F128) : u.Claim × v.Claim × Combined :=
  (c.1, c.2, coefficients ⬝ᵥ ![u.claimedSum c.1, v.claimedSum c.2], coefficients, fun _ => ())

/-- The coefficients turn a pair with a false claim into a right combined claim with
probability at most $1/|\mathbb{F}|$. A nonzero linear form vanishes on that share. -/
private theorem combineWith_le (u : Layer O X) (v : Layer O Y) (c : u.Claim × v.Claim)
    (d : O.Data) (hc : (c, d) ∉ pairLanguage u.claimLanguage v.claimLanguage) :
    Pr{let r ← $ᵗ (Fin 2 → F128)}[(combineWith u v c r, d) ∈ combinedLanguage u v] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let S : Fin 2 → F128 := ![u.claimedSum c.1, v.claimedSum c.2]
  let T : Fin 2 → F128 := ![cubeSum (u.summand c.1 d), cubeSum (v.summand c.2 d)]
  have hne : S - T ≠ 0 := by
    intro h
    have h' : S = T := sub_eq_zero.mp h
    exact hc ⟨congrFun h' 0, congrFun h' 1⟩
  have event : (fun r : Fin 2 → F128 => (combineWith u v c r, d) ∈ combinedLanguage u v) =
      fun r => ∑ j, (S - T) j * r j = 0 := by
    funext r
    refine propext ?_
    change r ⬝ᵥ S = r ⬝ᵥ T ↔ (S - T) ⬝ᵥ r = 0
    rw [sub_dotProduct, sub_eq_zero, dotProduct_comm S, dotProduct_comm T]
  rw [event]
  exact Probability.prob_dotProduct_eq_zero_le (S - T) hne

/-- **The merged draw is secure.** From a true first claim and a body output in `mid`, every draw
gives a right combined claim. Otherwise the error is the point's error plus $1/|\mathbb{F}|$. -/
private theorem mergedDrawSecure {u : Layer O X} {v : Layer O Y} {w : SplitOpening O Y v.Claim}
    {inY : Set (Y × O.Data)} {mid : Set (w.Mid × O.Data)}
    (hw : w.Sound inY mid v.claimLanguage) :
    Secure True (mergedDraw u v w) (pairLanguage u.claimLanguage mid) (combinedLanguage u v)
      (combinedLanguage u v) (fun _ => w.pointError + (Fintype.card F128 : ℝ≥0∞)⁻¹) := by
  refine drawThen_merge_secure (fun (c : u.Claim × w.Mid) (s : w.Point) => (c.1, w.finish c.2 s))
    (combineWith u v)
    (M := pairLanguage u.claimLanguage v.claimLanguage) ?_ ?_ ?_ ?_
  · exact fun c d hc s => ⟨hc.1, hw.finish_mem c.2 d hc.2 s⟩
  · intro c d hc
    by_cases first : (c.1, d) ∈ u.claimLanguage
    · refine le_trans (prEvent_mono_of_support _ _
        (fun s => (w.finish c.2 s, d) ∈ v.claimLanguage) fun _ _ h => h.2) ?_
      exact hw.point_le c.2 d fun h => hc ⟨first, h⟩
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => first h.1).trans_le
        (by simp)
  · intro c d hc r
    change r ⬝ᵥ _ = r ⬝ᵥ _
    rw [show u.claimedSum c.1 = _ from hc.1, show v.claimedSum c.2 = _ from hc.2]
    exact rfl
  · exact fun c d hc => combineWith_le u v c d hc

/-- The batched rounds, the reports and the closings, from a right combined claim. -/
private theorem tailSecure {u : Layer O X} {v : Layer O Y} {outX : Set (X × O.Data)}
    {outY : Set (Y × O.Data)} (hu : u.TailSound outX) (hv : v.TailSound outY) :
    Secure True (fun z : u.Claim × v.Claim × Combined => tickSumcheck u v z.1 z.2.1 z.2.2)
      (combinedLanguage u v) (pairLanguage outX outY) (pairLanguage outX outY)
      (tickSumcheckError u v) :=
  Secure.specialize (s := fun z : u.Claim × v.Claim × Combined => tickSumcheck u v z.1 z.2.1)
    (mid := fun z => {x | x.1.1 = x.1.2.1 ⬝ᵥ
      ![cubeSum (u.summand z.1 x.2), cubeSum (v.summand z.2.1 x.2)]})
    (fun z => z.2.2) (fun _ _ => Iff.rfl) fun z => tickSumcheck_secure hu hv z.1 z.2.1

/-- The merged draw and everything after it. -/
private theorem mergedBatchSecure {u : Layer O X} {v : Layer O Y} {w : SplitOpening O Y v.Claim}
    {outX : Set (X × O.Data)} {inY outY : Set (Y × O.Data)} {mid : Set (w.Mid × O.Data)}
    (hu : u.TailSound outX) (hv : v.TailSound outY) (hw : w.Sound inY mid v.claimLanguage) :
    Secure True (mergedBatch u v w) (pairLanguage u.claimLanguage mid)
      (pairLanguage outX outY) (pairLanguage outX outY)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (oneDrawSpec (MergedChallenge w))
        (fun _ => tickSumcheckSpec u v)
        (fun _ => w.pointError + (Fintype.card F128 : ℝ≥0∞)⁻¹) fun _ =>
          tickSumcheckError u v) :=
  (mergedDrawSecure hw).bind (tailSecure hu hv)

/-- **The merged tick is complete and round-by-round sound.** The first layer is sound from `inX`
to `outX`. The second layer's opening is replaced by the split opening `w`. The body of `w`
reduces `inY` to `mid`, and its point reaches true claims with error `pointError`. After its
opening, the second layer reaches `outY` (`Layer.TailSound`). Then the merged tick reduces `inX`
and `inY` to `outX` and `outY` with the error `mergedTickError`.

The premises say nothing of the second layer's own opening or lone form. A sound layer gives
`hv` through `Layer.Sound.tail`. -/
theorem mergedTick_secure {u : Layer O X} {v : Layer O Y} {w : SplitOpening O Y v.Claim}
    {inX outX : Set (X × O.Data)} {inY outY : Set (Y × O.Data)} {mid : Set (w.Mid × O.Data)}
    (hu : u.Sound inX outX) (hv : v.TailSound outY) (hw : w.Sound inY mid v.claimLanguage) :
    Secure True (mergedTick u v w) (pairLanguage inX inY) (pairLanguage outX outY)
      (pairLanguage outX outY) (mergedTickError u v w) :=
  secureSeqFirst
    (t := fun z : u.Claim × Y => (w.body z.2).bind fun m => mergedBatch u v w (z.1, m))
    hu.opening (secureSeqSecond hw.body (mergedBatchSecure hu.tail hv hw))

end BinaryJoltQed.Piop.Chains
