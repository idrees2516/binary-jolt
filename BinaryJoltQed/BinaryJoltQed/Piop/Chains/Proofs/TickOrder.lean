import BinaryJoltQed.Piop.Chains.Defs

/-!
# The chain with merged ticks, tick by tick

`mergedChainsSpec` builds the protocol of two end-aligned streams from their reversed lists: the
last tick is appended last. A front that runs the chain inside a longer protocol lists the ticks
from the first on, as `Choreo.repeatProtocolSpec`. This file shows that the two agree: the chain
followed by `q` is the repetition of its ticks followed by `q`, when tick `n - 1 - j` is the
tick of the layers `j` from the end of both streams.

## Main definitions

* `tickSpecOf`: the protocol of one tick of two optional layers.

## Main results

* `aloneSpecRev_append`, `mergedAlignedSpecRev_append`: the reversed lists, tick by tick.
* `mergedChainsSpec_append`: the chain of two streams, tick by tick.
* `append_done`: a protocol followed by nothing is itself.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open Interactive Interaction PFunctor

variable {O : OracleBundle} {X Y : Type}

/-- **The protocol of one tick** of two optional layers: the merged tick when both are present,
the lone layer when one is, and nothing when neither is.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
def tickSpecOf : Option (Layer O X) → Option (SplitLayer O Y) → OracleProtocolSpec
  | some u, some v => mergedTickSpec u v.layer v.split
  | some u, none => u.aloneSpec
  | none, some v => v.layer.aloneSpec
  | none, none => OracleProtocolSpec.done

/-- **A protocol followed by nothing is itself.** -/
theorem append_done :
    (p : OracleProtocolSpec) → FreeM.append p (fun _ => OracleProtocolSpec.done) = p
  | .pure () => rfl
  | .liftBind a rest => congrArg (FreeM.liftBind a) (funext fun b => append_done (rest b))

/-- **Lone layers in reverse order, tick by tick.** Layer `j` from the end of `us` is tick
`length - 1 - j` of `p`. -/
theorem aloneSpecRev_append (p : ℕ → OracleProtocolSpec) :
    (us : List (Layer O X)) → (q : OracleProtocolSpec) →
      (∀ j (h : j < us.length), p (us.length - 1 - j) = us[j].aloneSpec) →
      FreeM.append (aloneSpecRev us) (fun _ => q) = Choreo.repeatProtocolSpec p us.length q
  | [], _, _ => rfl
  | u :: us, q, each => by
    have last : p us.length = u.aloneSpec := each 0 (by simp)
    have rest := aloneSpecRev_append p us (FreeM.append u.aloneSpec fun _ => q) fun j h => by
      have e : (u :: us).length - 1 - (j + 1) = us.length - 1 - j := by
        simp only [List.length_cons]
        omega
      have this := each (j + 1) (by simp only [List.length_cons]; omega)
      rwa [e, List.getElem_cons_succ] at this
    rw [List.length_cons, Choreo.repeatProtocolSpec_succ, last]
    exact (FreeM.append_assoc (aloneSpecRev us) (fun _ => u.aloneSpec) fun _ => q).trans rest

/-- **Two end-aligned lists in reverse order, tick by tick.** The layers `j` from the end of `us`
and of `vs` make tick `max - 1 - j` of `p` (`tickSpecOf`). -/
theorem mergedAlignedSpecRev_append (p : ℕ → OracleProtocolSpec) :
    (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) → (q : OracleProtocolSpec) →
      (∀ j < max us.length vs.length,
        p (max us.length vs.length - 1 - j) = tickSpecOf us[j]? vs[j]?) →
      FreeM.append (mergedAlignedSpecRev us vs) (fun _ => q) =
        Choreo.repeatProtocolSpec p (max us.length vs.length) q
  | [], [], _, _ => rfl
  | u :: us, [], q, each => by
    have len : max (u :: us).length ([] : List (SplitLayer O Y)).length = (u :: us).length :=
      Nat.max_zero _
    rw [len] at each ⊢
    exact aloneSpecRev_append p (u :: us) q fun j h => by
      simpa [List.getElem?_eq_getElem h, tickSpecOf] using each j h
  | [], v :: vs, q, each => by
    have len : max ([] : List (Layer O X)).length (v :: vs).length =
        ((v :: vs).map SplitLayer.layer).length := by
      rw [List.length_map]
      exact Nat.zero_max _
    rw [len] at each ⊢
    exact aloneSpecRev_append p ((v :: vs).map SplitLayer.layer) q fun j h => by
      have h' : j < (v :: vs).length := by simpa using h
      have this := each j h
      rw [List.getElem?_nil, List.getElem?_eq_getElem h'] at this
      rw [List.getElem_map]
      exact this
  | u :: us, v :: vs, q, each => by
    have len : max (u :: us).length (v :: vs).length = max us.length vs.length + 1 := by
      simp only [List.length_cons]
      omega
    rw [len] at each ⊢
    have last : p (max us.length vs.length) = mergedTickSpec u v.layer v.split := by
      simpa [tickSpecOf] using each 0 (Nat.succ_pos _)
    have rest := mergedAlignedSpecRev_append p us vs
      (FreeM.append (mergedTickSpec u v.layer v.split) fun _ => q) fun j h => by
        have e : max us.length vs.length + 1 - 1 - (j + 1) = max us.length vs.length - 1 - j := by
          omega
        have this := each (j + 1) (by omega)
        rwa [e, List.getElem?_cons_succ, List.getElem?_cons_succ] at this
    rw [Choreo.repeatProtocolSpec_succ, last]
    exact (FreeM.append_assoc (mergedAlignedSpecRev us vs)
      (fun _ => mergedTickSpec u v.layer v.split) fun _ => q).trans rest

/-- **The chain of two streams with merged ticks, tick by tick.** Let the longer stream have `n`
layers, and let tick `n - 1 - j` of `p` be the tick of the layers `j` from the end of both
streams. Then the chain followed by `q` is the repetition of `p` followed by `q`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
theorem mergedChainsSpec_append (a : LayerStream O X) (b : SplitStream O Y) {n : ℕ}
    (len : max a.layers.length b.layers.length = n) (p : ℕ → OracleProtocolSpec)
    (q : OracleProtocolSpec)
    (each : ∀ j < n, p (n - 1 - j) = tickSpecOf a.layers.reverse[j]? b.layers.reverse[j]?) :
    FreeM.append (mergedChainsSpec (some a) (some b)) (fun _ => q) =
      Choreo.repeatProtocolSpec p n q := by
  have chain := mergedAlignedSpecRev_append p a.layers.reverse b.layers.reverse q
  rw [List.length_reverse, List.length_reverse, len] at chain
  exact chain each

end BinaryJoltQed.Piop.Chains
