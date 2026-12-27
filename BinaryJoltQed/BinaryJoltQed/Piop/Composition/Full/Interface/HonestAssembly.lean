import BinaryJoltQed.Piop.Composition.Full.Interface.Proof

/-!
# An honest assembled run exists

`AssembledRun` is the one honest run of all add-ons at a shape. Completeness reads each add-on's
part of it. This file shows that such a run exists on every honest input. So the honest
obligations of `HonestAddonPasses` are about a run that happens, not about an empty set.

Two facts give the run. The host's honest view always continues (`Host.honestView_exists`).
Every exchange has a run, since each challenge type has a uniform sampler and so has an element.
The add-ons at a position must be listed at most once. A listed exchange starts where the one
before it ended, and a repeated add-on would have to start at two places.

## Main results

* `StageExchange.exists_reaches`: every exchange can output some result.
* `Threads.congr`: threading reads only the listed exchanges.
* `exists_threads`: steps that always continue thread a transcript through a list.
* `AssembledRun.exists_of_honestInput`: an honest input has an assembled run.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Choreo OracleComp
open Spec.Full.Epoch1 (Shape)

namespace StageExchange

variable {O : OracleBundle} {R Out : Type} {spec : OracleProtocolSpec}

/-- **Every exchange can output some result.** On any data `d` and route `r`, the joint run of
the honest prover and the verifier has a possible outcome. Each challenge type has a uniform
sampler, so it has an element, and every prover coin is a number below a bound. -/
theorem exists_reaches (e : StageExchange O R Out spec) (d : O.Data) (r : R) :
    ∃ x, e.Reaches d r x := by
  have := e.uniform
  have : ∀ n, Nonempty ((unifSpec + challengeSpec Choreo.Mode.oracle.roles spec).Range n) := by
    rintro (k | n)
    · exact ⟨(0 : Fin (k + 1))⟩
    · exact (inferInstance : Nonempty ((challengeSpec oracleRoles spec).Range n))
  obtain ⟨obs, hobs⟩ := OracleComp.support_nonempty
    (Choreo.jointRun (fun (_ : Unit) => e.protocol r) () d ())
  exact ⟨_, obs, hobs, rfl⟩

end StageExchange

section Threading

variable {ι T : Type}

/-- **Threading reads only the listed exchanges.** Two pairs of start and end maps that agree on
the list thread the same transcripts. -/
theorem Threads.congr {input output input' output' : ι → T} {t' : T} :
    ∀ (l : List ι) (t : T), (∀ k ∈ l, input' k = input k ∧ output' k = output k) →
      Threads input output t l t' → Threads input' output' t l t'
  | [], _, _, h => h
  | k :: l, t, agree, h => by
    simp only [Threads] at h ⊢
    obtain ⟨hin, hout⟩ := agree k (by simp)
    refine ⟨hin.trans h.1, ?_⟩
    rw [hout]
    exact Threads.congr l _ (fun j hj => agree j (by simp [hj])) h.2

/-- **Steps that always continue thread a transcript through a list.** Each `k` has a step
relation `step k` from a start transcript to a result, and `next k` reads the transcript after a
result. Suppose every start has a result. Then from `t` the list `l` threads to some `t'`. Every
`k`, listed or not, gets a start and a result related by its step.

The list must have no repeat. A repeated `k` would need two starts. -/
theorem exists_threads {Res : ι → Type} (next : (k : ι) → Res k → T)
    (step : (k : ι) → T → Res k → Prop) (total : ∀ k t, ∃ y, step k t y) :
    ∀ (l : List ι), l.Nodup → ∀ t : T, ∃ (input : ι → T) (res : (k : ι) → Res k) (t' : T),
      Threads input (fun k => next k (res k)) t l t' ∧ ∀ k, step k (input k) (res k)
  | [], _, t => ⟨fun _ => t, fun k => (total k t).choose, t, by simp only [Threads],
      fun k => (total k t).choose_spec⟩
  | k :: l, nodup, t => by
    classical
    obtain ⟨y, hy⟩ := total k t
    have hk : k ∉ l := (List.nodup_cons.1 nodup).1
    obtain ⟨input, res, t', thread, steps⟩ :=
      exists_threads next step total l (List.nodup_cons.1 nodup).2 (next k y)
    refine ⟨Function.update input k t, Function.update res k y, t', ?_, ?_⟩
    · simp only [Threads, Function.update_self, true_and]
      refine Threads.congr l _ (fun j hj => ?_) thread
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [Function.update_of_ne hjk]
    · intro j
      by_cases hjk : j = k
      · subst hjk
        simpa using hy
      · simpa [Function.update_of_ne hjk] using steps j

end Threading

namespace AssembledRun

/-- **An honest input has an assembled run.** Take an honest input `x` with witness `w`, and an
order at each exchange position that lists no add-on twice. Then the host's six honest steps and
every add-on's exchanges chain into one assembled run.

The host's view continues from every transcript (`Host.honestView_exists`). Every exchange has
a possible result (`StageExchange.exists_reaches`). The run starts after the commitments and
threads each position's exchanges between the host's steps. -/
theorem exists_of_honestInput {H : Host} {ι : Type} (ext : ι → ExtensionSlots H.toHostObjects)
    (order : ExchangePosition → List ι) (nodup : ∀ p, (order p).Nodup) {s : Shape}
    {x : H.Input s} {w : H.Witness s} (hw : H.HonestInput s x w) :
    Nonempty (AssembledRun H ext order s x w) := by
  have view := H.honestView_exists s x w hw
  obtain ⟨v₀, a₀, h₀⟩ := view .beforeOuter (H.start s x.1)
  obtain ⟨in₁, early, b₁, th₁, st₁⟩ :=
    exists_threads (Res := fun k => (ext k).contents.Early s × H.Transcript s) (fun _ y => y.2)
      (fun k t y => ((ext k).contents.beforeOuter s x.1 t v₀).Reaches (H.commit s x w)
        (H.honestRoute s x w) y)
      (fun _ _ => StageExchange.exists_reaches _ _ _) (order .beforeOuter) (nodup _) a₀
  obtain ⟨v₁, a₁, h₁⟩ := view .outer b₁
  obtain ⟨v₂, a₂, h₂⟩ := view .beforeSlots a₁
  obtain ⟨in₂, registered, b₂, th₂, st₂⟩ :=
    exists_threads (Res := fun k => (ext k).contents.Registered s × H.Transcript s)
      (fun _ y => y.2)
      (fun k t y => ((ext k).contents.beforeSlots s x.1 (early k).1 t v₂).Reaches
        (H.commit s x w) (H.honestRoute s x w) y)
      (fun _ _ => StageExchange.exists_reaches _ _ _) (order .beforeSlots) (nodup _) a₂
  obtain ⟨v₃, a₃, h₃⟩ := view .afterCycles b₂
  obtain ⟨in₃, certified, b₃, th₃, st₃⟩ :=
    exists_threads (Res := fun k => (ext k).contents.Certified s × H.Transcript s)
      (fun _ y => y.2)
      (fun k t y => ((ext k).contents.afterCycles s x.1 (early k).1 (registered k).1 t
        v₃).Reaches (H.commit s x w) (H.honestRoute s x w) y)
      (fun _ _ => StageExchange.exists_reaches _ _ _) (order .afterCycles) (nodup _) a₃
  obtain ⟨v₄, a₄, h₄⟩ := view .bytecode b₃
  obtain ⟨in₄, recorded, b₄, th₄, st₄⟩ :=
    exists_threads (Res := fun k => (ext k).contents.Recorded s × H.Transcript s)
      (fun _ y => y.2)
      (fun k t y => ((ext k).contents.beforeBytecode s x.1 (early k).1 (registered k).1
        (certified k).1 t v₄).Reaches (H.commit s x w) (H.honestRoute s x w) y)
      (fun _ _ => StageExchange.exists_reaches _ _ _) (order .beforeBytecode) (nodup _) a₄
  obtain ⟨v₅, a₅, h₅⟩ := view .reduce b₄
  let host : (p : HostPosition) → HostStep H s x w p
    | .beforeOuter => ⟨H.start s x.1, v₀, a₀, h₀⟩
    | .outer => ⟨b₁, v₁, a₁, h₁⟩
    | .beforeSlots => ⟨a₁, v₂, a₂, h₂⟩
    | .afterCycles => ⟨b₂, v₃, a₃, h₃⟩
    | .bytecode => ⟨b₃, v₄, a₄, h₄⟩
    | .reduce => ⟨b₄, v₅, a₅, h₅⟩
  let input : ι → ExchangePosition → H.Transcript s
    | k, .beforeOuter => in₁ k
    | k, .beforeSlots => in₂ k
    | k, .afterCycles => in₃ k
    | k, .beforeBytecode => in₄ k
  exact ⟨⟨host, rfl, input, early, registered, certified, recorded, st₁, st₂, st₃, st₄, th₁, rfl,
    th₂, th₃, th₄⟩⟩

end AssembledRun

end BinaryJoltQed.Piop.Composition.Full
