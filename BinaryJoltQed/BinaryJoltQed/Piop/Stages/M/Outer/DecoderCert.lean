import BinaryJoltQed.Piop.Integer.Records.Proofs.Sparse.Claims
import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.M.Outer.Decoder
import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The certificates of the sparse decoder member

The draw of the two decoder coefficients is certified with error `1 / |F|`, and the decoder
member satisfies the member facts of a hosted group, so that `hostExtend` fuses it into the outer
batch of RV64IM with the certificates of `HostedBatchCert.lean`.

## Main statements

* `DecoderBlock.cubeSum_poly`: the member's polynomial sums over the cube to
  `c_Q p_Q + c_G p_G`, the coefficient-weighted true projections, whatever the claimed values
  (`Records.SparseProof.decoder_sum`).
* `decoderDrawStage_cert`: the draw is certified with error `1 / |F|`.
* `decoderMemberFacts`: the decoder group satisfies its member facts, with the degree schedule
  `[2; log w] ++ [2; 6] ++ [4; ℓ]`.
* `decoderGroup_tailAligned`, `decoderGroup_degree_sum`: the group has Rust's tail-aligned shape,
  and its round degrees sum to `2 (log w + 6) + 4 ℓ`.
* `decoderHandoff_holds`: under `DecoderHandoff`, the front's true output claims give each
  block's true pieces.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open MvPolynomial (eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (decoderMember decoderProjection decoderBitVariables)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **The sum over the cube of a polynomial is the records layer's sum of its values**, when the
polynomial takes the values of `f` at every point: both sum over the `2 ^ n` vertices, read low
bit first. -/
private theorem cubeSum_eq_records {n : ℕ} (p : MvPolynomial (Fin n) F128)
    (f : (Fin n → F128) → F128) (h : ∀ x, eval x p = f x) :
    Hosted.cubeSum p = Records.cubeSum f := by
  unfold Hosted.cubeSum Records.cubeSum
  rw [← finFunctionFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h]
  congr 1
  funext j
  have digit := Exec.bits_finFunctionFinEquiv (F := F128) v j
  change (![0, 1] : Fin 2 → F128) (v j) = (bits (finFunctionFinEquiv v) : Fin n → F128) j
  rw [digit]
  generalize v j = b
  fin_cases b <;> simp

variable {O : OracleBundle} (B : DecoderBlock O)

namespace DecoderBlock

/-- The member's polynomial takes the value of the summand of `decoderMember` at every point. -/
theorem eval_poly (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data)
    (r : Fin B.rounds → F128) : eval r (B.poly x d) = (B.member x d).summand r :=
  (Classical.choose_spec (Records.SparseProof.decoder_bound B.op B.logCapacity (B.records d)
    (2 ^ B.logCapacity) (B.pieces x))).2 r

/-- The member's polynomial has degree at most `degree j` in variable `j`. -/
theorem degreeOf_poly_le (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data)
    (j : Fin B.rounds) : (B.poly x d).degreeOf j ≤ B.degree j :=
  (Classical.choose_spec (Records.SparseProof.decoder_bound B.op B.logCapacity (B.records d)
    (2 ^ B.logCapacity) (B.pieces x))).1 j

/-- **The member's polynomial sums over the cube to the coefficient-weighted true projections**
`c_Q p_Q + c_G p_G`, whatever the claimed values: the position chunks select the column
`k = k_i` of the kernel, and the kernel then reads the quotient bits above the position and the
gap bits below it (`Records.SparseProof.decoder_sum`). -/
theorem cubeSum_poly (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) :
    Hosted.cubeSum (B.poly x d) = ((B.pieces x).map fun p =>
      p.2.1 * decoderProjection B.op B.logCapacity (B.records d) p.1).sum := by
  rw [cubeSum_eq_records _ _ (B.eval_poly x d)]
  refine Records.SparseProof.decoder_sum B.op B.rem B.logCapacity (B.records d) (B.pieces x)
    fun p hp => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  rfl

/-- The member's input claim is true exactly when `c_Q v_Q + c_G v_G = c_Q p_Q + c_G p_G`. -/
theorem sumHolds_iff (x : WithValue DecoderInput (Fin 2 → F128)) (d : O.Data) :
    B.SumHolds x d ↔ x.value 0 * x.claims.value 0 + x.value 1 * x.claims.value 1 =
      x.value 0 * decoderProjection B.op B.logCapacity (B.records d) (B.piece x.claims 0) +
        x.value 1 * decoderProjection B.op B.logCapacity (B.records d) (B.piece x.claims 1) := by
  simp only [SumHolds, claim, pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]

end DecoderBlock

/-- One false piece makes the member's input claim true with probability at most `1 / |F|`: the
gap `∑_j c_j (v_j − p_j)` is affine in `c`, and `c = 1_j` shows that it is not identically
zero. -/
private theorem decoderDraw_bound (x : DecoderInput) (d : O.Data) (bad : ¬ x.Holds B d) :
    Pr{let c ← $ᵗ (Fin 2 → F128)}[B.SumHolds ⟨x, c⟩ d] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let gap := fun c : Fin 2 → F128 => ∑ j, c j *
    (x.value j - decoderProjection B.op B.logCapacity (B.records d) (B.piece x j))
  have single (j : Fin 2) : gap (Pi.single j 1) =
      x.value j - decoderProjection B.op B.logCapacity (B.records d) (B.piece x j) := by
    simp only [gap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (prEvent_mono _ _ _ fun c (h : B.SumHolds ⟨x, c⟩ d) =>
    (?_ : gap c = 0)).trans (prob_affine_zero gap (fun u v t => ?_) fun zero => bad fun j => ?_)
  · rw [B.sumHolds_iff] at h
    simp only [gap, Fin.sum_univ_two]
    linear_combination h
  · simp only [gap, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero, sub_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · exact sub_eq_zero.mp ((single j).symm.trans (zero _))

/-- **The draw of the decoder coefficients is certified** with error `1 / |F|`: true pieces give
the member's true input claim at every draw (`DecoderBlock.sumHolds_iff`), and from false pieces
the draw makes it true with probability at most `1 / |F|`. The claims `Q` do not depend on the
draw. Rust draws `c_Q`, then `c_G`, from the transcript
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:776-789`). -/
theorem decoderDrawStage_cert {I : Type} (proj : I → DecoderInput) (Q : I → O.Data → Prop) :
    (decoderDrawStage B proj Q).Cert := by
  refine drawStage_cert (fun x d c ⟨h, q⟩ => ⟨?_, q⟩) fun x d bad => ?_
  · rw [B.sumHolds_iff]
    change c 0 * (proj x).value 0 + c 1 * (proj x).value 1 = _
    rw [h 0, h 1]
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
    (prEvent_mono _ _ _ fun _ h => h.1).trans (decoderDraw_bound B _ _ h)

/-- **The decoder member satisfies its member facts**: its polynomial has degree at most `2` in
each bit and position variable and `4` in each record variable; its input claim is true exactly
when it is the polynomial's sum over the cube (`DecoderBlock.cubeSum_poly`); its term at the
honest endpoint values is the polynomial's value; and its output claim holds exactly when the
sent values are the honest ones. -/
theorem decoderMemberFacts : (decoderGroup B).MemberFacts :=
  Batch.MemberFacts.ofHonest (decoderGroup B).toBatch rfl
    (fun x d => by
      change B.SumHolds x d ↔ ∀ _ : Unit, B.claim x = Hosted.cubeSum (B.poly x d)
      rw [B.cubeSum_poly]
      exact ⟨fun h _ => h, fun h => h ()⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun x d _ k => B.degreeOf_poly_le x d k)
    fun x d r _ => (B.eval_poly x d r).symm

/-- **The decoder group has Rust's shape**: its one member's window is all of its rounds, so the
member is tail-aligned in the outer batch, and the group has the member's number of rounds
(`crates/binary-jolt-verifier/src/stages/hosted.rs:99-110`). -/
theorem decoderGroup_tailAligned : (decoderGroup B).TailAligned where
  suffix _ k := Nat.add_comm _ _
  longest := by
    change B.rounds = (Finset.univ : Finset Unit).sup fun _ => B.rounds
    rw [Finset.univ_unique, Finset.sup_singleton]

/-- **The round degrees of the decoder group sum to `2 (log w + 6) + 4 ℓ`**, the member's share of
the outer batch's error before the merge with the native rounds. -/
theorem decoderGroup_degree_sum :
    ∑ j, (decoderGroup B).degree j = 2 * (decoderBitVariables B.op + 6) + 4 * B.logCapacity := by
  change ∑ j : Fin (decoderBitVariables B.op + 6 + B.logCapacity), B.degree j = _
  rw [Fin.sum_univ_add]
  simp only [DecoderBlock.degree, Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd,
    add_lt_iff_neg_left, not_lt_zero, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **The front's true output claims give each block's true pieces**, under the handoff of the
decoder claims (`DecoderHandoff`): the output language of the front asserts every decoder claim
on the logical record bits. -/
theorem decoderHandoff_holds {ctx : Rv64imContext} {ι : Type}
    {blocks : ι → DecoderBlock ctx.front.extended} {inputOf : ι → ctx.front.Split → DecoderInput}
    (handoff : DecoderHandoff ctx blocks inputOf)
    {y : (ctx.front.Stage × ctx.front.Split) × ctx.front.extended.Data}
    (hy : y ∈ ctx.front.outputLanguage) (i : ι) : (inputOf i y.1.2).Holds (blocks i) y.2 :=
  (handoff y.1.2 y.2).mp hy.2.1 i

end BinaryJoltQed.Piop.Stages
