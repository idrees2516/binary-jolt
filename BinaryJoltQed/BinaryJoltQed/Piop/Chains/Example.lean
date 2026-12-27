import BinaryJoltQed.Piop.Chains.Proofs.Composition

/-!
# Example: a product layer

A small layer shows that `Layer.Sound` can be met by a layer whose term forgets information. The
oracle data holds four values, the *children*. The statement is four claimed values. Before the
layer, only their product is claimed. After it, the values themselves are claimed.

The term of a report is the product of its four values (`fourProduct`). Different reports can
have the same product, for example $(1,0,0,0)$ and $(0,0,0,0)$, as with the children of a BitZ
layer. The closing outputs the reported values as the next claim, so only an honest report leads
to a true next claim. This is why `Layer.Sound` asks the closing to start from honest reports.

The layer has no Sum-check rounds and no challenges. Its errors are zero. The lone form and its
lemmas are stated over any field, and the layer uses them over $F_{2^{128}}$.

## Main definitions

* `productLayer`: the layer.
* `productLanguage`, `childrenLanguage`: the claims before and after it.
* `productStream`: a stream of this one layer.

## Main statements

* `productLayer_sound`: the layer meets `Layer.Sound`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains.Example

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains

variable {O : OracleBundle}

section Lone

variable {F : Type} [Field F] [DecidableEq F] (children : O.Data → Fin 4 → F)

/-- The product of four values. -/
def fourProduct (values : Fin 4 → F) : F :=
  ∏ i, values i

/-- **The claim before the layer**: the four claimed values have the children's product. -/
def productLanguage : Set ((Fin 4 → F) × O.Data) :=
  {x | fourProduct x.1 = fourProduct (children x.2)}

/-- **The claim after the layer**: the four claimed values are the children. -/
def childrenLanguage : Set ((Fin 4 → F) × O.Data) :=
  {x | x.1 = children x.2}

/-- The messages of the lone form: the prover sends four values. -/
abbrev productAloneSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin 4 → F) fun _ => OracleProtocolSpec.done

/-- **The lone form**: the prover sends the children. The verifier checks that their product is
the claimed product, and outputs them as the new claim. -/
def productAlone : Step O (Fin 4 → F) (Fin 4 → F) (productAloneSpec F) :=
  protocol
    input claimed, oracles data
    prover sends values : Fin 4 → F := children data
    verifier checks "product" : fourProduct values = fourProduct claimed
    output values, oracles data

/-- The lone form is complete: honest children pass the product check. -/
theorem productAlone_complete (extra : O.Data → Prop) :
    Choreo.PerfectlyComplete (productAlone children)
      {x | x.1 ∈ restrict (productLanguage children) extra}
      {y | y.1 ∈ restrict (childrenLanguage children) extra} := by
  rintro ⟨x, d⟩ w ⟨hx, hExtra⟩ obs hobs
  simp only [Choreo.jointRun, productAlone, Choreo.withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_finish, mem_support_bind_iff, Choreo.support_liftUnif,
    Choreo.support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hobs
  refine ⟨?_, rfl, hExtra⟩
  have hCheck : fourProduct (children d) = fourProduct x := hx.symm
  simp only [Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure, OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp,
    OracleMap.id, Function.comp_apply, hCheck, decide_true, List.append_nil,
    List.all_cons, List.all_nil, Bool.and_true, ite_true]

/-- **Evaluating the lone form.** On the message `values`, every check passes exactly when the
values have the claimed product. The output is the values, with the oracle data unchanged. -/
theorem eval_productAlone (claimed : Fin 4 → F) (data : O.Data) (values : Fin 4 → F) :
    ((∀ check ∈ ((productAlone children claimed).eval data ⟨values, ⟨⟩⟩).1,
        check.holds = true) ↔ fourProduct values = fourProduct claimed) ∧
      ((productAlone children claimed).eval data ⟨values, ⟨⟩⟩).2 = (values, data) := by
  refine ⟨?_, rfl⟩
  exact ⟨fun hChecks => of_decide_eq_true (hChecks _ List.mem_cons_self),
    fun hEquation check hMember => by
      obtain rfl := List.mem_singleton.mp hMember
      exact decide_eq_true hEquation⟩

/-- The lone form is sound with no error: children that pass the product check and are the true
children prove the product claim. -/
theorem productAlone_sound (extra : O.Data → Prop) :
    (Choreo.oracleVerifier (productAlone children)).rbrSoundnessUsing
      (restrict (productLanguage children) extra) (restrict (childrenLanguage children) extra)
      ⟨Choreo.uniformDraw _⟩ (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
    fun ⟨claimed, data⟩ hFalse => ?_
  refine .messageKeep fun values => .done fun _ hAccept => hFalse ?_
  have hVerified := (Choreo.oracleVerifier_validAcceptance_iff (productAlone children)
    claimed data ⟨values, ⟨⟩⟩ (restrict (childrenLanguage children) extra)).mp hAccept
  have hEval := eval_productAlone children claimed data values
  have hCheck : fourProduct values = fourProduct claimed := hEval.1.mp hVerified.1
  have hOutput := hVerified.2
  rw [hEval.2] at hOutput
  obtain ⟨hValues, hExtra⟩ := hOutput
  refine ⟨?_, hExtra⟩
  change fourProduct claimed = fourProduct (children data)
  rw [← hCheck]
  exact congrArg fourProduct hValues

end Lone

variable (children : O.Data → Fin 4 → F128)

/-- A Sum-check claim with no rounds is its summand's constant. -/
theorem cubeSum_C_of_zero (a : F128) : cubeSum (C a : MvPolynomial (Fin 0) F128) = a := by
  simp [cubeSum]

/-- The step that passes its statement through, with no messages. -/
def passThrough (S : Type) : Step O S S OracleProtocolSpec.done :=
  fun x => Choreo.done x (OracleMap.id O)

/-- **The product layer.** Its opening turns the claimed values into their product, a Sum-check
claim with no rounds. The report is the four children, and its term is their product. The
closing outputs the report as the next claim. -/
def productLayer : Layer O (Fin 4 → F128) where
  aloneSpec := productAloneSpec F128
  alone := productAlone children
  aloneError := fun _ => 0
  Claim := F128
  openSpec := OracleProtocolSpec.done
  opening := fun x => (passThrough _ x).mapStmt fourProduct
  openError := fun _ => 0
  claimedSum := id
  rounds := 0
  degrees := Fin.elim0
  summand := fun _ data => C (fourProduct (children data))
  Report := Fin 4 → F128
  report := fun _ _ data => children data
  term := fun _ _ values => fourProduct values
  closeSpec := OracleProtocolSpec.done
  closing := fun z => (passThrough _ z).mapStmt fun z => z.2.2
  closeError := fun _ => 0

/-- **The product layer meets `Layer.Sound`** from the product claim to the children claim. -/
theorem productLayer_sound :
    (productLayer children).Sound (productLanguage children) (childrenLanguage children) where
  alone extra := ⟨fun _ => productAlone_complete children extra,
    productAlone_sound children extra⟩
  opening extra := by
    refine secureMapStmt ?_ ?_ (doneSecure (restrict (productLanguage children) extra))
    · rintro x d ⟨hx, hExtra⟩
      exact ⟨hx.trans (cubeSum_C_of_zero _).symm, hExtra⟩
    · rintro x d ⟨hx, hExtra⟩
      exact ⟨hx.trans (cubeSum_C_of_zero _), hExtra⟩
  degrees_pos j := j.elim0
  degreeOf_summand_le _ _ j := j.elim0
  report_term _ _ _ := (eval_C _).symm
  closing extra := by
    refine secureMapStmt ?_ ?_ (doneSecure (restrict (productLayer children).reportLanguage extra))
    · rintro z d ⟨hz, hExtra⟩
      exact ⟨hz, hExtra⟩
    · rintro z d ⟨hz, hExtra⟩
      exact ⟨hz, hExtra⟩

/-- **A stream of one product layer**: the product claim before it, the children claim after. -/
def productStream : LayerStream O (Fin 4 → F128) where
  layers := [productLayer children]
  language := fun i => if i = 0 then productLanguage children else childrenLanguage children
  sound := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using productLayer_sound children

end BinaryJoltQed.Piop.Chains.Example
