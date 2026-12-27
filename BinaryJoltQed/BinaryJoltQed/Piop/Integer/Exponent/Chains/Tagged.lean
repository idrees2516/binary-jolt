import BinaryJoltQed.Piop.Chains.Indexed
import BinaryJoltQed.Piop.Integer.Exponent.Chains.Stream
import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Layer.Member
import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.Eval
import BinaryJoltQed.Piop.Integer.Proofs.Stage.Widen

/-!
# The BitZ stream on a larger oracle bundle

This file builds the BitZ layers as a `Chains.LayerStream` and proves every layer sound. The
chain runs the BitZ stream beside the Keccak stream, so the BitZ steps read a larger bundle `J`.
Each step answers its oracle queries through a map `route` to the integer protocol's bundle.

The statement of layer `l` has type `LayerState a l`, which changes with `l`. The stream uses the
tagged type `Σ l, LayerState a l` (`TaggedLayerState`). Each step runs on statements tagged with
its own layer (`Chains.atIndex`).

* The lone form is the integer protocol's layer `exponentLayer`.
* The opening reads the statement of its layer and sends nothing. A statement with another tag
  gives no claim (`none`), whose claimed sum `1` differs from the sum `0` of its summand.
* The summand, report and term are `memberSummand`, `memberReport` and `memberTerm`.
* The closing is `memberClosing`, which draws the two-coordinate child selector.

The claims are about the bit tables of the prover, `bitTable`.

## Main definitions

* `TaggedLayerState`, `bitTable`, `taggedLanguage`.
* `taggedLayerSteps`: the steps of one BitZ layer.
* `taggedBitzStream`: the BitZ layers as a stream.

## Main statements

* `keeps_exponentLayer`, `keeps_memberClosing`: the steps return their input data.
* `exponentLayer_secure`: the integer protocol's layer is secure on the bit tables.
* `taggedLayer_sound`: each BitZ layer is sound between the claims before and after it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open scoped ENNReal
open Interactive Interaction MvPolynomial BF128Ghash ExponentModel LayerProof
open BinaryJoltQed.Piop.Hosted (Step Secure)
open BinaryJoltQed.Piop.Chains (Layer LayerStream restrict statementAt indexedLanguage)
open BinaryJoltQed.Piop.Integer.StageProof (Keeps widenStep pullLanguage)

local notation "F" => ConcreteBF128Ghash

variable {J : OracleBundle} (s : SplitSources) (a : ExponentSchedule s.system.logBits) {q : ℕ}
  (p : Fin s.system.logBits → ZMod q) (route : OracleMap J (exponentOracles s a))

/-! ### Statements, tables and languages -/

/-- **A BitZ statement tagged with its layer**: a layer `l` and a claim `LayerState a l` about
the parent table of that layer. -/
abbrev TaggedLayerState : Type := Σ l, LayerState a l

/-- **The prover's bit tables as field elements**: entry `j` of table `i` is one or zero. -/
def bitTable (d : (exponentOracles s a).Data) : ℕ → ℕ → F :=
  fun i j => bitValue (frontTables s a d i j)

/-- The statement a BitZ step runs on when its input has another tag: point and claim zero. -/
def fallbackState (l : ℕ) : LayerState a l := ⟨0, 0⟩

/-- **The true claims before BitZ layer `l`**, on the larger bundle: the statement is tagged `l`,
and its claim is the parent table's extension at its point, on the bit tables of the mapped data.
-/
def taggedLanguage (l : ℕ) : Set (TaggedLayerState s a × J.Data) :=
  indexedLanguage l (pullLanguage route (correct s a p (bitTable s a) l))

/-! ### The steps of one layer -/

/-- The claimed sum after the opening: the claim, or `1` when the input had another tag. -/
def taggedClaimedSum (l : ℕ) : Option (LayerState a l) → F
  | some st => st.claim
  | none => 1

/-- The summand after the opening: `memberSummand` at the claim's point, or `0` when the input
had another tag. -/
def taggedSummand (l : ℕ) :
    Option (LayerState a l) → J.Data → MvPolynomial (Fin (a.parentVars l)) F
  | some st, d => memberSummand a p l (bitTable s a (route.f d)) st.point
  | none, _ => 0

/-- The verifier's term: `memberTerm` at the claim's point, or `0` when the input had another
tag. -/
def taggedTerm (l : ℕ) :
    Option (LayerState a l) → (Fin (a.parentVars l) → F) → (Fin 4 → F) → F
  | some st, r, v => memberTerm st.point r v
  | none, _, _ => 0

/-- **The steps of BitZ layer `l`** on the larger bundle, with the integer protocol's messages.

* `alone` is `exponentLayer` on statements tagged `l`.
* `opening` reads the statement of layer `l`. It sends and draws nothing.
* `report` is the four children at the round point. `term` is `eq(ζ, r) · ∏_h v_h`.
* `closing` is `memberClosing`, with its output tagged `l + 1`.

`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:261` (`verify_layer`) -/
def taggedLayerSteps (l : ℕ) : BitzLayerSteps J (TaggedLayerState s a) a l where
  alone := Chains.atIndex l (fallbackState s a l) (widenStep route (exponentLayer s a p l))
  Claim := Option (LayerState a l)
  opening := fun x => Choreo.done (Q := Unit) (statementAt l x) (OracleMap.id J)
  claimedSum := taggedClaimedSum s a l
  summand := taggedSummand s a p route l
  report := fun _ r d => memberReport a p l (bitTable s a (route.f d)) r
  term := taggedTerm s a l
  closing := fun e =>
    (widenStep route (memberClosing l s a) ((e.1.getD (fallbackState s a l)), e.2)).mapStmt
      fun y => (⟨l + 1, y⟩ : TaggedLayerState s a)

/-! ### Security of one layer -/

/-- **The integer protocol's layer returns its input data** on every transcript. -/
theorem keeps_exponentLayer (l : ℕ) (x : LayerState a l) : Keeps (exponentLayer s a p l x) :=
  fun d tr => (FullFront.layer_keeps s a p l x d tr).1

/-- **The closing returns its input data** on every transcript. -/
theorem keeps_memberClosing (l : ℕ)
    (x : LayerState a l × (Fin (a.parentVars l) → F) × (Fin 4 → F)) :
    Keeps (memberClosing l s a x) :=
  fun _ _ => rfl

/-- **The integer protocol's layer is secure on the bit tables**, from true claims before layer
`l` to true claims after it, with error `layerRoundError a l`. The premise `hl` says the layer
lies inside the forest. -/
theorem exponentLayer_secure (l : ℕ) (hl : l < a.layerCount) :
    Secure True (exponentLayer s a p l) (correct s a p (bitTable s a) l)
      (correct s a p (bitTable s a) (l + 1)) (correct s a p (bitTable s a) (l + 1))
      (layerRoundError a l) := by
  have hset (k : ℕ) : honest s a p (fun _ => True) k =
      {x | x.1 ∈ correct s a p (bitTable s a) k} := by
    ext x
    simp only [honest, correct, Set.mem_ofPred_eq, true_and]
    rw [show bitTable s a x.1.2 = fun i j => bitValue (frontTables s a x.1.2 i j) from rfl,
      nodeTable_bits]
  refine ⟨fun _ => ?_, layer_sound s a p l hl (bitTable s a)⟩
  have h := layer_complete s a p l hl (fun _ => True)
  rwa [hset, hset] at h

/-- **Each BitZ layer is sound** between the true claims before and after it, as the chain asks
(`Chains.Layer.Sound`). The premise `hl` says the layer lies inside the forest. -/
theorem taggedLayer_sound (l : ℕ) (hl : l < a.layerCount) :
    (bitzLayer a (taggedLayerSteps s a p route l)).Sound (taggedLanguage s a p route l)
      (taggedLanguage s a p route (l + 1)) := by
  refine
    { alone := fun extra => ?_
      opening := fun extra => ?_
      degrees_pos := fun _ => by simp [bitzLayer, bitzTickDegree]
      degreeOf_summand_le := fun c d j => ?_
      report_term := fun c r d => ?_
      closing := fun extra => ?_ }
  · simp only [taggedLanguage, Chains.restrict_indexedLanguage]
    exact Chains.secureAtIndex l (fallbackState s a l) (StageProof.Secure.widen route
      (keeps_exponentLayer s a p l) (exponentLayer_secure s a p l hl) extra)
  · refine Chains.secureDoneMap (statementAt l) fun x d => ?_
    cases h : statementAt l x with
    | none =>
      constructor
      · rintro ⟨hc, -⟩
        change (1 : F) = Hosted.cubeSum (0 : MvPolynomial (Fin (a.parentVars l)) F) at hc
        simp [Hosted.cubeSum] at hc
      · rintro ⟨⟨st, hst, -⟩, -⟩
        simp [h] at hst
    | some st =>
      obtain rfl := Chains.statementAt_eq_some.mp h
      change (st.claim = Hosted.cubeSum (memberSummand a p l (bitTable s a (route.f d)) st.point)
          ∧ extra d) ↔ (((⟨l, st⟩ : TaggedLayerState s a), d) ∈
            indexedLanguage l (pullLanguage route (correct s a p (bitTable s a) l)) ∧ extra d)
      rw [Chains.mk_mem_indexedLanguage, cubeSum_memberSummand a p l hl]
      exact Iff.rfl
  · cases c with
    | none => exact (MvPolynomial.degreeOf_zero j).trans_le (Nat.zero_le _)
    | some st => exact degreeOf_memberSummand_le a p l _ _ j
  · cases c with
    | none => exact (map_zero (eval r)).symm
    | some st => exact memberReport_term a p l _ st.point r
  · simp only [taggedLanguage, Chains.restrict_indexedLanguage]
    refine Hosted.Secure.specialize
      (s := fun _ z => (widenStep route (memberClosing l s a) z).mapStmt
        fun y => (⟨l + 1, y⟩ : TaggedLayerState s a))
      (mid := fun _ => restrict (pullLanguage route
        (restrict (honestReports l s a p (bitTable s a)) fun _ => True)) extra)
      (fun e : Option (LayerState a l) × (Fin (a.parentVars l) → F) × (Fin 4 → F) =>
        (e.1.getD (fallbackState s a l), e.2)) (fun e d => ?_) fun _ => ?_
    · constructor
      · rintro ⟨⟨h₁, -⟩, h₂⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, trivial⟩, h₂⟩
    · refine Chains.secureMapStmt ?_ ?_ (StageProof.Secure.widen route
        (keeps_memberClosing s a l)
        (memberClosing_secure l s a p (bitTable s a) fun _ => True) extra)
      · rintro y d ⟨⟨h₁, -⟩, h₂⟩
        exact Chains.mk_mem_indexedLanguage.mpr ⟨h₁, h₂⟩
      · intro y d h
        obtain ⟨h₁, h₂⟩ := Chains.mk_mem_indexedLanguage.mp h
        exact ⟨⟨h₁, trivial⟩, h₂⟩

/-! ### The stream -/

/-- **The BitZ layers as a stream** on the larger bundle `J`, for the integer sources `s`, the
schedule `a` and the query point `p`. Layer `l` has the steps `taggedLayerSteps` and the claims
`taggedLanguage l` before it.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:290` (`verify_chains`) -/
def taggedBitzStream : LayerStream J (TaggedLayerState s a) :=
  bitzStream a (taggedLayerSteps s a p route) (taggedLanguage s a p route)
    fun l hl => taggedLayer_sound s a p route l hl

end BinaryJoltQed.Piop.Integer
