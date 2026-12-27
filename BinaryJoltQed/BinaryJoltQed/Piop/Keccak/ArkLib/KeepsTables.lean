import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# The Keccak GKR hands its tables on unchanged

The Keccak GKR verifier reads the committed tables only through openings that later protocols
discharge (`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify`). As a script, every
step of `keccakGkr` outputs the oracles it received. This file proves that the run of the
script ends with the tables it started from, on every transcript.

## Main definitions

* `KeepsData`: on every data and transcript, a script ends with the data it started from.

## Main statements

* `KeepsData.bind`, `KeepsData.repeatUp`: a sequence and a loop of such scripts keep the data.
* `keccakGkr_keepsData`: the Keccak GKR keeps its tables.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction

/-- **A script keeps its oracle data**: on every data and transcript, the run ends with the data
it started from. -/
def KeepsData {B : OracleBundle} {S : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle (.base B) B Unit Unit S p) : Prop :=
  ∀ d tr, (s.eval d tr).2.2 = d

variable {B : OracleBundle}

/-- Two scripts in sequence keep the data when each does. -/
theorem KeepsData.bind {X Y : Type} {p q : OracleProtocolSpec}
    {s : Choreo .oracle (.base B) B Unit Unit X p}
    {k : X → Choreo .oracle (.base B) B Unit Unit Y q} (hs : KeepsData s)
    (hk : ∀ x, KeepsData (k x)) : KeepsData (s.bind k) := fun d tr => by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  exact (hk _ _ _).trans (hs d _)

/-- A loop of rounds on the same oracles keeps the data when every round and the tail do. -/
theorem KeepsData.repeatUp {T : ℕ → Type} {p : ℕ → OracleProtocolSpec} {R : Type}
    {q : OracleProtocolSpec} : (n : ℕ) →
    {body : (i : Fin n) → T i → Choreo .oracle (.base B) B Unit Unit (T (i + 1)) (p i)} →
    {tail : T n → Choreo .oracle (.base B) B Unit Unit R q} →
    (∀ i x, KeepsData (body i x)) → (∀ x, KeepsData (tail x)) → ∀ x,
      KeepsData (Choreo.repeatUp (T := T) (B := fun _ => B) (W := fun _ => Unit) (p := p) n
        body tail x)
  | 0, _, _, _, htail => htail
  | n + 1, _, _, hbody, htail =>
      KeepsData.repeatUp n (fun i => hbody i.castSucc) fun x =>
        (hbody (Fin.last n) x).bind htail

variable {F : Type} {S : Type}

/-- Drawing a challenge keeps the data. -/
theorem drawChallenge_keepsData (C : Type) (x : S) :
    KeepsData (drawChallenge B C x) := fun _ ⟨_, _⟩ => rfl

/-- Sending values keeps the data. -/
theorem sendValues_keepsData :
    (count : ℕ) → (honest : B.Data → Fin count → F) → (x : S) →
      KeepsData (sendValues B F count honest x)
  | 0, _, _ => fun _ _ => rfl
  | _ + 1, _, _ => fun _ ⟨_, _⟩ => rfl

/-- A sum-check round keeps the data. -/
theorem sumcheckRound_keepsData {M : Type} {n : ℕ} (step : Fin n → M → F → F → F)
    (honest : B.Data → Fin n → (Fin n → F) → M) (i : Fin n) (x : (Fin n → F) × F) :
    KeepsData (sumcheckRound B step honest i x) := fun _ ⟨_, _, _⟩ => rfl

variable [Field F]

/-- Sum-check rounds keep the data. -/
theorem sumcheckRounds_keepsData {M : Type} (n : ℕ) (step : Fin n → M → F → F → F)
    (honest : B.Data → Fin n → (Fin n → F) → M) (start : F) :
    KeepsData (sumcheckRounds B n step honest start) :=
  KeepsData.repeatUp n (sumcheckRound_keepsData step honest) (fun _ _ _ => rfl) _

variable [DecidableEq F] (params : Params F) {shape : Shape}

/-- The opening of a layer keeps the tables. -/
theorem openLayer_keepsData (k : Fin shape.depth) (claim : Claim shape F)
    (honest : (keccakTables shape F).Data → Fin params.rmfe.productBits → F) (x : S) :
    KeepsData (openLayer params k claim honest x) := fun _ ⟨_, _, _⟩ => rfl

/-- The close of a layer keeps the tables. -/
theorem closeLayer_keepsData (state : LayerState shape F) (k : Fin shape.depth) (s : F)
    (pack : Fin shape.yVars → F) (localPoint : Fin localVars → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 3 → F) (x : S) :
    KeepsData (closeLayer params state k s pack localPoint value honest x) :=
  fun _ ⟨_, _, _⟩ => rfl

/-- The close of the tail keeps the tables. -/
theorem closeTail_keepsData (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (claim : Claim shape F) (middle : Option (Opening F (shape.nLog + shape.slotLog + 6)))
    (low : Fin 4 → F) (slot : Fin shape.slotLog → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 64 → F) (x : S) :
    KeepsData (closeTail params output head claim middle low slot value honest x) :=
  fun _ ⟨_, _, _⟩ => rfl

/-- A layer keeps the tables. -/
theorem keccakLayerWith_keepsData (k : Fin shape.depth)
    (honest : LayerState shape F → KeccakTables → LayerProver shape F params.rmfe.productBits)
    (state : LayerState shape F) : KeepsData (keccakLayerWith params k honest state) :=
  KeepsData.bind (openLayer_keepsData _ _ _ _ _) fun _ =>
    KeepsData.bind (sumcheckRounds_keepsData (F := F) _ _ _ _) fun _ =>
      KeepsData.bind (sumcheckRounds_keepsData (F := F) _ _ _ _) fun _ =>
        closeLayer_keepsData _ _ _ _ _ _ _ _ _

/-- The tail keeps the tables. -/
theorem keccakTail_keepsData (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (state : LayerState shape F) :
    KeepsData (keccakTail params output head committed state) :=
  KeepsData.bind (sumcheckRounds_keepsData (F := F) _ _ _ _) fun _ =>
    KeepsData.bind (KeepsData.bind (sendValues_keepsData _ _ _) fun _ _ _ => rfl) fun _ =>
      KeepsData.bind (sumcheckRounds_keepsData (F := F) _ _ _ _) fun _ =>
        KeepsData.bind (sumcheckRounds_keepsData (F := F) _ _ _ _) fun _ =>
          closeTail_keepsData _ _ _ _ _ _ _ _ _ _

/-- **The Keccak GKR keeps its tables.** On every committed tables `t` and transcript, the run
of `keccakGkr` ends with `t`: the verifier reads the tables only through its output openings.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
theorem keccakGkr_keepsData (shape : Shape) (claim : OutputClaim shape F) :
    KeepsData (keccakGkr params shape claim) :=
  KeepsData.bind (drawChallenge_keepsData _ _) fun _ =>
    KeepsData.bind (sendValues_keepsData _ _ _) fun _ =>
      KeepsData.repeatUp _ (fun k state => keccakLayerWith_keepsData params k _ state)
        (keccakTail_keepsData params claim _ _) _

end BinaryJoltQed.Piop.Keccak
