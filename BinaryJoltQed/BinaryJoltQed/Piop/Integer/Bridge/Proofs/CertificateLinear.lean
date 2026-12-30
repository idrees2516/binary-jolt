import BinaryJoltQed.Piop.Integer.Bridge.Defs.Certificate

/-!
# The M certificate residual is linear in the mirror coefficients

The M table's pointer certificate residual of one record is
$(1 + \ell)\,P + \sum_u \beta_u (c_u + D_u M_u)$
(`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618`, `MirrorCertificate::residual`).
The mirror coefficients $\beta_u$ and the padding coefficients enter only as factors: each
$\beta_u$ multiplies a term that reads no coefficient, and the padding read $P$ weighs each
stored indicator by one padding coefficient
(`crates/binary-jolt-verifier/src/stages/link/pointer.rs:54`, `AuxRead::digit`). The direct and
reflected reads $D_u$ and $M_u$ use no coefficient. So the residual is a dot product of the
coefficient vector with a vector that depends on the record, the data and the cycle point only.
The draw of the coefficients in the pointer certificate phase relies on this
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:189-190`).

## Main results

* `pointerResidual_linear`: the residual of each record is linear in the mirror coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open Interactive Verifier.Transcript

namespace CertificateLinear

/-- A value that is a dot product of the coefficient vector with a fixed vector. -/
def Linear {N : ℕ} (f : (Fin N → F128) → F128) : Prop :=
  ∃ b : Fin N → F128, ∀ m, f m = ∑ k, b k * m k

variable {N : ℕ}

theorem zero : Linear (N := N) fun _ => 0 :=
  ⟨0, fun _ => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]⟩

theorem coord (k : Fin N) : Linear fun m => m k :=
  ⟨Pi.single k 1, fun m => by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]⟩

theorem congr {f g : (Fin N → F128) → F128} (h : ∀ m, f m = g m) (hg : Linear g) : Linear f :=
  let ⟨b, hb⟩ := hg
  ⟨b, fun m => (h m).trans (hb m)⟩

theorem add {f g : (Fin N → F128) → F128} (hf : Linear f) (hg : Linear g) :
    Linear fun m => f m + g m :=
  let ⟨a, ha⟩ := hf
  let ⟨b, hb⟩ := hg
  ⟨a + b, fun m => by simp only [ha, hb, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

/-- A linear value times a value that does not depend on the coefficients. -/
theorem mul_const {f g : (Fin N → F128) → F128} (hf : Linear f) (hg : ∀ m, g m = g 0) :
    Linear fun m => f m * g m :=
  let ⟨a, ha⟩ := hf
  ⟨fun k => a k * g 0, fun m => by
    dsimp only
    rw [hg m, ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _⟩

theorem const_mul (c : F128) {f : (Fin N → F128) → F128} (hf : Linear f) :
    Linear fun m => c * f m :=
  congr (fun m => mul_comm c (f m)) (mul_const hf fun _ => rfl)

theorem sum {ι : Type} [Fintype ι] {f : ι → (Fin N → F128) → F128} (hf : ∀ i, Linear (f i)) :
    Linear fun m => ∑ i, f i m := by
  choose b hb using hf
  refine ⟨fun k => ∑ i, b i k, fun m => ?_⟩
  dsimp only
  rw [Finset.sum_congr rfl fun i _ => hb i m, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm

theorem ite (p : Prop) [Decidable p] {f : (Fin N → F128) → F128} (hf : Linear f) :
    Linear fun m => if p then f m else 0 := by
  by_cases h : p
  · exact congr (fun m => ite_eq_left h) hf
  · exact congr (fun m => ite_eq_right h) zero

end CertificateLinear

open CertificateLinear

namespace PointerLayout

variable {O : OracleBundle} {logT logRecords : ℕ} (layout : PointerLayout O logT logRecords)
  (data : O.Data) (point : Fin logT → F128)

/-- A coefficient by digit and kind is one coordinate of the coefficient vector. -/
private theorem coefficient_linear (index : Fin layout.digitCount) (padding : Bool) :
    Linear fun m => layout.coefficient m index padding :=
  sum fun _ => ite _ (coord _)

/-- The padding read weighs a nonzero digit value by the digit's padding coefficient. -/
private theorem valueWeight_padding (m : Fin layout.mirrorCount → F128)
    (index : Fin layout.digitCount) (v : ℕ) :
    layout.valueWeight point m (Fin.last layout.mirrorCount) index v =
      if v = 0 then 0 else layout.coefficient m index true :=
  ite_eq_left rfl

/-- **A read other than the padding read uses no coefficient**: its weights are the cube weights
of the digit's coordinates. -/
private theorem readTable_coefficients {read : Fin layout.readCount}
    (h : read ≠ Fin.last layout.mirrorCount) (m : Fin layout.mirrorCount → F128)
    (record : Fin (2 ^ logRecords)) :
    layout.readTable data point m read record = layout.readTable data point 0 read record := by
  simp only [PointerLayout.readTable, PointerLayout.readConstant, PointerLayout.readWeight,
    PointerLayout.valueWeight, ite_eq_right h]

/-- **The padding read is linear in the coefficients.** -/
private theorem readTable_padding_linear (record : Fin (2 ^ logRecords)) :
    Linear fun m => layout.readTable data point m (Fin.last layout.mirrorCount) record := by
  have value (index : Fin layout.digitCount) (v : ℕ) :
      Linear fun m => layout.valueWeight point m (Fin.last layout.mirrorCount) index v := by
    refine congr (layout.valueWeight_padding point · index v) ?_
    by_cases hv : v = 0
    · exact congr (fun m => ite_eq_left hv) zero
    · exact congr (fun m => ite_eq_right hv) (layout.coefficient_linear index true)
  exact add (sum fun index => value index 0) (sum fun index => sum fun entry =>
    mul_const (add (value index _) (value index 0)) fun _ => rfl)

private theorem digit_ne_last (index : Fin layout.digitCount) :
    layout.digit index ≠ Fin.last layout.mirrorCount :=
  Fin.ne_of_lt (Fin.castAdd_lt _ _)

private theorem reflected_ne_last (index : Fin layout.mirrored.length) :
    layout.reflected index ≠ Fin.last layout.mirrorCount :=
  Fin.ne_of_lt (Fin.castAdd_lt _ _)

/-- The residual of a record is linear in the coefficients. -/
private theorem residualAt_dot (live : ℕ) (record : Fin (2 ^ logRecords)) :
    Linear fun m => layout.residualAt live data point m record := by
  have expand (m : Fin layout.mirrorCount → F128) :
      layout.residualAt live data point m record =
        (1 + if record.val < live then 1 else 0) *
            layout.readTable data point m (Fin.last layout.mirrorCount) record +
          ∑ j : Fin layout.mirrored.length,
            layout.coefficient m (layout.mirrored.get j) false *
              (Protocol.mirrorTarget (layout.chunkPoint point (layout.mirrored.get j)) +
                layout.readTable data point m (layout.digit (layout.mirrored.get j)) record *
                  layout.readTable data point m (layout.reflected j) record) := by
    simp only [PointerLayout.residualAt, PointerLayout.residual, map_add, map_mul, map_sum,
      map_one, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim]
  refine congr expand (add (const_mul _ (layout.readTable_padding_linear data point record))
    (sum fun j => mul_const (layout.coefficient_linear _ false) fun m => ?_))
  rw [layout.readTable_coefficients data point (layout.digit_ne_last _) m,
    layout.readTable_coefficients data point (layout.reflected_ne_last _) m]

end PointerLayout

variable {O : OracleBundle} {view : BridgeView O} (certificate : PointerCertificateView view)
  (data : O.Data) (point : Fin view.logT → F128)

/-- **The M certificate residual of a record is linear in the mirror coefficients**: there is a
vector `b` with $\mathrm{res}_\mu(i) = \sum_k b_k \mu_k$ for every coefficient vector $\mu$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
theorem pointerResidual_linear (record : Fin (2 ^ view.logRecords)) :
    ∃ b : Fin certificate.mirrorCount → F128, ∀ mirror,
      pointerResidual certificate data point mirror record = ∑ k, b k * mirror k :=
  view.pointer.residualAt_dot data point view.live record

end BinaryJoltQed.Piop.Integer.Bridge
