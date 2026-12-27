import BinaryJoltQed.Piop.Stages.M.Front.Cert

/-!
# The soundness error of the exponent checks in closed form

The exponent checks of the RV64IM integer front
(`crates/binary-jolt-verifier/src/bitz/front.rs:440-447` and `verify_exponent`, `front.rs:456`)
charge each challenge a fixed error over $\mathbb{F}_{2^{128}}$ (`IntegerStage.openingError`):

* the column point $\kappa \in \mathbb{F}_{2^{128}}^C$: $C/2^{128}$;
* the slot point $\sigma \in \mathbb{F}_{2^{128}}^s$: $s/2^{128}$;
* each of the $C + 2j + s$ rounds of layer $j$, of degree four: $4/2^{128}$, and the
  two-coordinate selector of the layer: $2/2^{128}$;
* the coefficients of the bit equations, on which the discrepancy is linear: $1/2^{128}$.

The terminal partials, the roots, the leaf values and the splits draw nothing. Every run meets
every challenge once, so along every run the errors add up to
$$\Big(C + s + \sum_{j < J} \big(4 (C + 2j + s) + 2\big) + 1\Big) / 2^{128}
  = \big(C + s + J (4 (C + s) + 2) + 4 J (J - 1) + 1\big) / 2^{128},$$
with $C = \max_k (n_k - r_k)$ over the levels $k$, $s$ the bit width of $2L - 2$ for $L$ levels,
and $J = D/2$ arity-four layers for the even row logarithm $D$ of the forest. The verifier fixes
these parameters in `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::new`
and `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::layers`. It grinds before
these challenges except the last: it draws the coefficients of the bit equations without a grind
(`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::grind_sites`). The auxiliary
commitment of this PIOP draws nothing, with one level or more. Rust's check of the commitment
(`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:204-221`) reads the commitment samples of
the polynomial commitment, which the PIOP does not model.

## Main definitions

* `exponentAtoms`: the number of field atoms $1/2^{128}$ that the exponent checks charge.

## Main statements

* `exponentAtoms_eq`: the atom count in closed form.
* `Rv64imContext.sum_openingError_path`: along every run the errors add up to the atom count.
* `nonempty_logicalArgumentPath`: the exponent checks have a run.
* `Rv64imContext.exponentErrorBound_eq`: the bound of the exponent stage is that total.
* `Rv64imContext.bitzFrontOStage_errBound_eq`: the soundness error of the whole front.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction PFunctor FreeM
open BinaryJoltQed.Piop.Integer
open BF128Ghash (ConcreteBF128Ghash)
open scoped BigOperators ENNReal NNReal

/-! ### Errors that add up to the same total on every run -/

/-- The errors `ε` add up to `total` along every run of `p`. -/
private abbrev PathTotal (p : OracleProtocolSpec) (ε : ChallengeNode oracleRoles p → ℝ≥0∞)
    (total : ℝ≥0∞) : Prop :=
  ∀ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c = total

/-- A protocol charged nothing has total zero. -/
private theorem pathTotal_zero (p : OracleProtocolSpec) : PathTotal p (fun _ => 0) 0 :=
  fun _ => Finset.sum_const_zero

/-- Two protocols in sequence add their totals. -/
private theorem pathTotal_append {p q : OracleProtocolSpec}
    {ε₁ : ChallengeNode oracleRoles p → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles q → ℝ≥0∞} {a b : ℝ≥0∞}
    (h₁ : PathTotal p ε₁ a) (h₂ : PathTotal q ε₂ b) :
    PathTotal (FreeM.append p fun _ => q)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) ε₁ fun _ => ε₂) (a + b) :=
  fun path => (sum_challengeNodesOn_combineDraw _ _ _ _ path).trans (congrArg₂ (· + ·)
    (h₁ _) (h₂ _))

/-- **A loop of rounds adds the totals of its rounds** and of its tail. -/
private theorem pathTotal_repeat {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → (q : OracleProtocolSpec) →
    (ε : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞) →
    (εTail : ChallengeNode oracleRoles q → ℝ≥0∞) → (e : Fin n → ℝ≥0∞) → (eTail : ℝ≥0∞) →
    (∀ i : Fin n, PathTotal (p i) (ε i) (e i)) → PathTotal q εTail eTail →
    PathTotal (Choreo.repeatProtocolSpec p n q)
      (Choreo.repeatNodes (M := fun _ => ℝ≥0∞) n q ε εTail) (∑ i, e i + eTail)
  | 0, _, _, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, ε, εTail, e, eTail, hbody, htail, path => by
      have h := pathTotal_repeat n (FreeM.append (p n) fun _ => q) (fun i => ε i.castSucc)
        (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (p n) (fun _ => q) (ε (Fin.last n))
          fun _ => εTail)
        (fun i => e i.castSucc) (e (Fin.last n) + eTail) (fun i => hbody i.castSucc)
        (pathTotal_append (hbody (Fin.last n)) htail) path
      rw [Fin.sum_univ_castSucc, add_assoc]
      exact h

/-- **A loop that counts down adds the totals of its rounds** and of its tail. -/
private theorem pathTotal_repeatDown {p : ℕ → OracleProtocolSpec} :
    (n : ℕ) → (q : OracleProtocolSpec) →
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞) →
    (εTail : ChallengeNode oracleRoles q → ℝ≥0∞) → (e : Fin n → ℝ≥0∞) → (eTail : ℝ≥0∞) →
    (∀ k : Fin n, PathTotal (p k) (ε k) (e k)) → PathTotal q εTail eTail →
    PathTotal (Choreo.repeatDownProtocolSpec p n q)
      (Choreo.repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) (∑ k, e k + eTail)
  | 0, _, _, _, _, _, _, htail, path => by simpa using htail path
  | n + 1, q, ε, εTail, e, eTail, hbody, htail, path => by
      have h := pathTotal_repeatDown n q (fun k => ε k.castSucc) εTail (fun k => e k.castSucc)
        eTail (fun k => hbody k.castSucc) htail
      refine (pathTotal_append (hbody (Fin.last n)) h path).trans ?_
      rw [Fin.sum_univ_castSucc]
      ring

/-- A single challenge charged `x` has total `x`. -/
private theorem pathTotal_challenge (C : Type) (x : ℝ≥0∞) :
    PathTotal (OracleProtocolSpec.challenge C OracleProtocolSpec.done) (fun _ => x) x := by
  rintro ⟨_, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
    add_zero]

/-- A point of dimension `n` charged `n` atoms has total `n` atoms; in dimension zero it is not
drawn and charges nothing. -/
private theorem pathTotal_point (n : ℕ) :
    PathTotal (pointProtocolSpec n) (fun _ => (n : ℝ≥0∞) * fieldAtom) ((n : ℝ≥0∞) * fieldAtom) := by
  cases n with
  | zero =>
    intro path
    rw [Nat.cast_zero, zero_mul]
    exact Finset.sum_const_zero
  | succ n => exact pathTotal_challenge (Fin (n + 1) → ConcreteBF128Ghash) _

/-- **The rounds of a Sum-check with a codec** charge `deg / |R|` each, `n` times in all. -/
private theorem pathTotal_sumcheck {R : Type} [CommSemiring R] [Fintype R] {deg : ℕ}
    (C : Sumcheck.Codec R deg) (n : ℕ) :
    PathTotal (C.sumcheckProtocolSpec n) (C.sumcheckRbrError n)
      ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have round : PathTotal C.roundProtocolSpec
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
      (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨_, _, ⟨⟩⟩
    rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
      challengeNodesOn_pure, Finset.sum_empty, add_zero]
  intro path
  refine (pathTotal_repeatDown n OracleProtocolSpec.done _ _ _ 0 (fun _ => round)
    (pathTotal_zero _) path).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]

/-- A round of degree four over $\mathbb{F}_{2^{128}}$ costs four atoms. -/
private theorem four_div_card :
    ((((4 : ℕ) : ℝ≥0) / Fintype.card ConcreteBF128Ghash : ℝ≥0) : ℝ≥0∞) = 4 * fieldAtom := by
  have card : Fintype.card ConcreteBF128Ghash = 2 ^ 128 := field_card_eq_two_pow_128
  have pos : (Fintype.card ConcreteBF128Ghash : ℝ≥0) ≠ 0 := by simp
  rw [ENNReal.coe_div pos, ENNReal.coe_natCast, ENNReal.coe_natCast, card, fieldAtom,
    div_eq_mul_inv]
  norm_num

/-! ### Every protocol of the exponent checks has a run -/

/-- Two protocols in sequence have a run when each has one. -/
private theorem nonempty_append {p : OracleProtocolSpec} {q : Path p → OracleProtocolSpec}
    (hp : Nonempty (Path p)) (hq : ∀ x, Nonempty (Path (q x))) :
    Nonempty (Path (FreeM.append p q)) :=
  let ⟨x⟩ := hp
  let ⟨y⟩ := hq x
  ⟨Path.append p q x y⟩

/-- A loop has a run when its rounds and its tail have one. -/
private theorem nonempty_repeat {p : ℕ → OracleProtocolSpec} (hp : ∀ i, Nonempty (Path (p i))) :
    (n : ℕ) → (q : OracleProtocolSpec) → Nonempty (Path q) →
    Nonempty (Path (Choreo.repeatProtocolSpec p n q))
  | 0, _, h => h
  | n + 1, _, h => nonempty_repeat hp n _ (nonempty_append (hp n) fun _ => h)

/-- A loop that counts down has a run when its rounds and its tail have one. -/
private theorem nonempty_repeatDown {p : ℕ → OracleProtocolSpec}
    (hp : ∀ i, Nonempty (Path (p i))) : (n : ℕ) → (q : OracleProtocolSpec) → Nonempty (Path q) →
    Nonempty (Path (Choreo.repeatDownProtocolSpec p n q))
  | 0, _, h => h
  | n + 1, q, h => nonempty_append (hp n) fun _ => nonempty_repeatDown hp n q h

/-- One message of a nonempty type has a run. -/
private theorem nonempty_message (X : Type) [h : Nonempty X] :
    Nonempty (Path (OracleProtocolSpec.message X fun _ => OracleProtocolSpec.done)) :=
  let ⟨x⟩ := h
  ⟨⟨x, ⟨⟩⟩⟩

/-- One challenge has a run: the rest of the protocol does not branch on it. -/
private theorem nonempty_challenge (C : Type) :
    Nonempty (Path (OracleProtocolSpec.challenge C OracleProtocolSpec.done)) :=
  ⟨⟨(), ⟨⟩⟩⟩

/-- The empty protocol has a run. -/
private theorem nonempty_done : Nonempty (Path OracleProtocolSpec.done) :=
  ⟨⟨⟩⟩

/-- A point of any dimension has a run. -/
private theorem nonempty_point : (n : ℕ) → Nonempty (Path (pointProtocolSpec n))
  | 0 => nonempty_done
  | _ + 1 => nonempty_challenge _

/-- A vector of field elements has a run. -/
private theorem nonempty_fieldValues : (n : ℕ) → Nonempty (Path (fieldValuesProtocolSpec n))
  | 0 => nonempty_done
  | _ + 1 => nonempty_message _

variable {logBits : ℕ} (levels : ExponentSchedule logBits) (sources : LogicalSources logBits)

/-- **Layer `j` costs $4 (C + 2j + s) + 2$ atoms**: four per round and two for the selector. -/
private theorem pathTotal_layer (layer : ℕ) :
    PathTotal (layerProtocolSpec levels layer) (layerRoundError levels layer)
      (((4 * levels.parentVars layer + 2 : ℕ) : ℝ≥0∞) * fieldAtom) := by
  have total := pathTotal_append (pathTotal_sumcheck layerCodec (levels.parentVars layer))
    (pathTotal_append (pathTotal_zero layerChildrenProtocolSpec)
      (pathTotal_challenge (Fin 2 → ConcreteBF128Ghash) (2 * fieldAtom)))
  rw [four_div_card] at total
  intro path
  refine (total path).trans ?_
  push_cast
  ring

/-- After the layers only the equation coefficients cost an atom. -/
private theorem pathTotal_leaf :
    PathTotal (logicalLeafProtocolSpec levels sources) (logicalLeafError levels sources)
      (0 + (fieldAtom + 0)) :=
  pathTotal_append (pathTotal_zero _)
    (pathTotal_append (pathTotal_challenge _ fieldAtom) (pathTotal_zero _))

/-- A round of a layer has a run. -/
private theorem nonempty_round : Nonempty (Path layerCodec.roundProtocolSpec) :=
  ⟨⟨fun _ => 0, (), ⟨⟩⟩⟩

/-- The exponent checks have a run: every message and challenge type has a value. -/
theorem nonempty_logicalArgumentPath :
    Nonempty (Path (logicalArgumentProtocolSpec levels sources)) :=
  haveI : Nonempty Word := ⟨⟨0, Nat.two_pow_pos 128⟩⟩
  nonempty_append (nonempty_message _) fun _ =>
    nonempty_append (nonempty_point _) fun _ =>
      nonempty_append (nonempty_fieldValues _) fun _ =>
        nonempty_append (nonempty_point _) fun _ =>
          nonempty_repeat (fun _ => nonempty_append
              (nonempty_repeatDown (fun _ => nonempty_round) _ _ nonempty_done) fun _ =>
            nonempty_append (nonempty_message _) fun _ => nonempty_challenge _) _ _
          (nonempty_append (nonempty_message _) fun _ =>
            nonempty_append (nonempty_challenge _) fun _ =>
              nonempty_append (nonempty_fieldValues _) fun _ => nonempty_done)

/-- **The number of field atoms that the exponent checks charge**:
$C + s + \sum_{j < J} (4 (C + 2j + s) + 2) + 1$, for the column point, the slot point, the rounds
and selector of each layer and the equation coefficients. -/
def exponentAtoms : ℕ :=
  levels.maxColumnLog + levels.slotLog +
    ∑ layer ∈ Finset.range levels.layerCount, (4 * levels.parentVars layer + 2) + 1

/-- **The atom count in closed form**: $C + s + J (4 (C + s) + 2) + 4 J (J - 1) + 1$. -/
theorem exponentAtoms_eq : exponentAtoms levels =
    levels.maxColumnLog + levels.slotLog +
      levels.layerCount * (4 * (levels.maxColumnLog + levels.slotLog) + 2) +
      4 * (levels.layerCount * (levels.layerCount - 1)) + 1 := by
  have layers : ∑ layer ∈ Finset.range levels.layerCount, (4 * levels.parentVars layer + 2) =
      levels.layerCount * (4 * (levels.maxColumnLog + levels.slotLog) + 2) +
        4 * ((∑ layer ∈ Finset.range levels.layerCount, layer) * 2) := by
    rw [Finset.sum_congr rfl fun layer _ => show 4 * levels.parentVars layer + 2 =
      (4 * (levels.maxColumnLog + levels.slotLog) + 2) + 8 * layer by
        unfold ExponentSchedule.parentVars; ring]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [exponentAtoms, layers, Finset.sum_range_id_mul_two]
  ring

/-- Along every run the exponent checks charge `exponentAtoms` field atoms. -/
theorem sum_checksError_path
    (path : Path (logicalArgumentProtocolSpec levels sources)) :
    ∑ c ∈ challengeNodesOn oracleRoles (logicalArgumentProtocolSpec levels sources) path,
      checksError levels sources c = (exponentAtoms levels : ℝ≥0∞) * fieldAtom := by
  have total := pathTotal_append (pathTotal_zero (terminalPartialsProtocolSpec levels))
    (pathTotal_append (pathTotal_point levels.maxColumnLog)
      (pathTotal_append (pathTotal_zero (assertedRootsProtocolSpec levels))
        (pathTotal_append (pathTotal_point levels.slotLog)
          (pathTotal_repeat levels.layerCount (logicalLeafProtocolSpec levels sources) _ _ _ _
            (fun layer => pathTotal_layer levels layer) (pathTotal_leaf levels sources)))))
  refine (total path).trans ?_
  rw [exponentAtoms, Fin.sum_univ_eq_sum_range
    (fun layer => ((4 * levels.parentVars layer + 2 : ℕ) : ℝ≥0∞) * fieldAtom)]
  push_cast
  rw [← Finset.sum_mul]
  ring

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **Along every run of the exponent stage the errors add up to `exponentAtoms` atoms**
$1/2^{128}$: every run meets each point, round, selector and the equation coefficients once. -/
theorem sum_openingError_path
    (path : Path (logicalArgumentProtocolSpec ctx.front.levels ctx.front.sources)) :
    ∑ c ∈ challengeNodesOn oracleRoles
        (logicalArgumentProtocolSpec ctx.front.levels ctx.front.sources) path,
      ctx.front.openingError c = (exponentAtoms ctx.front.levels : ℝ≥0∞) * fieldAtom :=
  sum_checksError_path ctx.front.levels ctx.front.sources path

/-- **The soundness bound of the exponent checks in closed form**:
$(C + s + \sum_{j < J} (4 (C + 2j + s) + 2) + 1) / 2^{128}$, the same on every run
(`sum_openingError_path`); `exponentAtoms_eq` gives the sum in closed form. -/
theorem exponentErrorBound_eq :
    ctx.exponentErrorBound = (exponentAtoms ctx.front.levels : ℝ≥0∞) * fieldAtom :=
  haveI := nonempty_logicalArgumentPath ctx.front.levels ctx.front.sources
  (iSup_congr ctx.sum_openingError_path).trans iSup_const

/-- **The soundness error of the RV64IM integer front in closed form**: the prefix's
`prefixErrorBound` (the prime's share and the atoms of the PIOP over $\mathbb{F}_q$) plus the
`exponentAtoms` atoms $1/2^{128}$ of the exponent checks. -/
theorem bitzFrontOStage_errBound_eq :
    ctx.bitzFrontOStage.errBound =
      ctx.prefixErrorBound + (exponentAtoms ctx.front.levels : ℝ≥0∞) * fieldAtom := by
  rw [ctx.bitzFrontOStage_errBound, ctx.exponentErrorBound_eq]

end Rv64imContext

end BinaryJoltQed.Piop.Stages
