import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.PlannedLists

/-!
# Rust's support and alias tests on a ported family's digit reads

`PortFamily::grouped` skips a digit read whose linear part has empty support, and puts two reads
of one digit in one field when their alias classes agree. Rust decides both symbolically, from
the read's kind, its digit's width and its addend (`Linear::support`, `Linear::alias_index`).
This file states those tests for the reads of an affine pointer, and reduces the alias law
`AliasesShareLinearParts` to one fact per read: its coefficients are those of its class.

## The tests

Both pointers of a ported family are affine, so a digit of width $w$ commits the columns of the
values $1, \dots, 2^w - 1$. A read's support is the set of those columns its linear part may
touch.

* A plain read (cycle, direct, mirrored) and an address read without carry touch every column.
* A generate read with addend $a$ touches the columns of the values $v \ge 2^w - a$. It is
  empty at $a = 0$.
* A propagate read touches one column, or all of them.
* An address read with carry on a one-bit digit touches none.

On a one-bit digit every read but an address read has class zero, and a head's class is its
mask. On a wider digit the generate read with addend one and the propagate read with addend
zero have class zero, and a carry read with addend $2^w - 1$ has class one. No other read has a
class. Rust's head tests depend on the head's carry paths; here they are inputs.

## Main definitions

* `EndpointKey.readDigit`: the digit a key reads.
* `PortedLayouts.supportEmpty`, `PortedLayouts.aliasIndex`: Rust's two tests.
* `classCoefficient`: the coefficients that every read of a class has.

## Main statements

* `aliasesShareLinearParts_of_pairs`: the alias law from a fact about pairs of candidates.
* `PortedLayouts.keyLinear_eq_of_coefficients`: two reads of one digit with equal coefficients
  have equal linear parts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **The digit a key reads**: the cycle pointer or a port's base, and the digit index. A word
form, a flag and a padding read read no single digit. -/
def EndpointKey.readDigit : EndpointKey → Option (PointerOf × ℕ)
  | .cycle _ u => some (.cycle, u)
  | .head π u _ _ => some (.base π, u)
  | .carry π u _ _ => some (.base π, u)
  | .address π u _ => some (.base π, u)
  | .direct π u => some (.base π, u)
  | .mirror π u => some (.base π, u)
  | .word _ => none
  | .flag _ => none
  | .padding _ => none

/-- **The coefficients of a read of class `index`** on a digit of `width` bits, at value `v`.

How to read it. On a one-bit digit, and for class one, every column has coefficient one. Class
zero on a wider digit touches only the column of the top value $2^w - 1$. -/
def classCoefficient (width index v : ℕ) : F128 :=
  if width = 1 ∨ index ≠ 0 then 1 else if v + 1 = 2 ^ width then 1 else 0

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- The width of the digit a key reads, zero for a key that reads no digit. -/
def keyWidth (key : EndpointKey) : ℕ :=
  match key.readDigit with
  | some (p, u) => digitWidth (layouts.pointerWidths p) u
  | none => 0

/-- **Whether a read's support is empty**: Rust's constant-read test on an affine digit.

How to read it. `headConstant π u cin cout` is Rust's test for the head entry with carries
`cin` and `cout`; it is an input. A generate read with addend zero touches no column, and an
address read with carry on a one-bit digit touches none. Every other read touches a column
unless its digit has width zero. A word form, a flag and a padding read are never skipped.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support` -/
def supportEmpty (headConstant : ℕ → ℕ → Bool → Bool → Bool) (key : EndpointKey) :
    Bool :=
  match key with
  | .head π u cin cout => headConstant π u cin cout
  | .carry _ _ generate addend =>
    (generate && addend == 0) || layouts.keyWidth key == 0
  | .address _ _ delta => if delta then layouts.keyWidth key == 1 else layouts.keyWidth key == 0
  | .cycle _ _ | .direct _ _ | .mirror _ _ => layouts.keyWidth key == 0
  | .word _ | .flag _ | .padding _ => false

/-- **The alias class of a read within its digit**: Rust's alias test on an affine digit.

How to read it. `headClass π u cin cout` is Rust's class of the head entry with carries `cin`
and `cout`; it is an input. A one-bit digit puts every plain and carry read in class zero. On a
wider digit the generate read with addend one and the propagate read with addend zero are class
zero, and a carry read with addend $2^w - 1$ is class one. An address read has no class.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
def aliasIndex (headClass : ℕ → ℕ → Bool → Bool → Option ℕ) (key : EndpointKey) :
    Option ℕ :=
  match key with
  | .head π u cin cout => headClass π u cin cout
  | .carry _ _ generate addend =>
    if layouts.keyWidth key = 1 then some 0
    else if (generate && addend == 1) || (!generate && addend == 0) then some 0
    else if addend + 1 = 2 ^ layouts.keyWidth key then some 1 else none
  | .cycle _ _ | .direct _ _ | .mirror _ _ => if layouts.keyWidth key = 1 then some 0 else none
  | .address _ _ _ | .word _ | .flag _ | .padding _ => none

/-- **The coefficient of a key's read at value `v`**, at lane `lane`; zero for a key that reads
no digit. -/
def keyCoefficient (points : PortedPoints) (origin lane : ℕ) (key : EndpointKey) (v : ℕ) :
    F128 :=
  match layouts.keyDigitRead points origin lane key with
  | some (_, _, read) => read.coefficient v
  | none => 0

end PortedLayouts

/-! ### The alias law from pairs of candidates -/

section Groups

variable (constantRead : EndpointKey → Bool) (aliasClass : EndpointKey → Option ℕ)
  (candidates : List (EndpointKey × Option (PointerOf × ℕ)))

/-- **What a group records about its keys**: its opening key and each alias are candidates of
the group's digit, are not skipped, and have the group's class. -/
def GroupListed (g : EndpointGroup) : Prop :=
  (∀ d i, g.digit = some d → g.classIndex = some i →
      (g.first, some d) ∈ candidates ∧ constantRead g.first = false ∧
        aliasClass g.first = some i) ∧
    ∀ key ∈ g.aliases, ∃ d i, g.digit = some d ∧ g.classIndex = some i ∧
      (key, some d) ∈ candidates ∧ constantRead key = false ∧ aliasClass key = some i

private theorem forall_mem_modify {α : Type} {P : α → Prop} {p : α → Bool} {f : α → α} :
    ∀ {l : List α} {j : ℕ}, l.findIdx? p = some j → (∀ x ∈ l, P x) →
      (∀ x ∈ l, p x = true → P (f x)) → ∀ x ∈ l.modify j f, P x
  | [], j, h, _, _ => by simp at h
  | a :: l, j, h, hall, hf => by
    rw [List.findIdx?_cons] at h
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte] at h
      cases h
      intro x hx
      rw [List.modify_zero_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hf _ List.mem_cons_self ha
      · exact hall x (List.mem_cons_of_mem _ hx)
    · simp only [ha] at h
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      rw [List.modify_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hall _ List.mem_cons_self
      · exact forall_mem_modify hj' (fun y hy => hall y (List.mem_cons_of_mem _ hy))
          (fun y hy => hf y (List.mem_cons_of_mem _ hy)) x hx

/-- **Adding a candidate keeps every group listed.** -/
theorem groupListed_addCandidate {groups : List EndpointGroup}
    {candidate : EndpointKey × Option (PointerOf × ℕ)} (mem : candidate ∈ candidates)
    (listed : ∀ g ∈ groups, GroupListed constantRead aliasClass candidates g) :
    ∀ g ∈ addCandidate constantRead aliasClass groups candidate,
      GroupListed constantRead aliasClass candidates g := by
  obtain ⟨key, digit⟩ := candidate
  have fresh : ∀ (d : Option (PointerOf × ℕ)) (i : Option ℕ),
      (∀ d' i', d = some d' → i = some i' →
        (key, some d') ∈ candidates ∧ constantRead key = false ∧ aliasClass key = some i') →
      ∀ g ∈ groups ++ [⟨key, d, i, []⟩],
        GroupListed constantRead aliasClass candidates g := by
    intro d i first g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact listed g hg
    · rw [List.mem_singleton] at hg
      subst hg
      exact ⟨first, fun k hk => by cases hk⟩
  simp only [addCandidate]
  split
  · exact fresh none none fun _ _ h => by cases h
  · next d =>
    split
    · exact listed
    · next hc =>
      have hc' : constantRead key = false := by simpa using hc
      split
      · next i hi =>
        split
        · next j hj =>
          refine forall_mem_modify hj listed fun g hg hp => ?_
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          refine ⟨(listed g hg).1, fun k hk => ?_⟩
          rcases List.mem_append.mp hk with hk | hk
          · exact (listed g hg).2 k hk
          · rw [List.mem_singleton] at hk
            subst hk
            exact ⟨d, i, hp.1, hp.2, mem, hc', hi⟩
        · exact fresh (some d) (some i) fun d' i' h₁ h₂ => by
            cases h₁; cases h₂; exact ⟨mem, hc', hi⟩
      · exact fresh (some d) none fun _ _ _ h => by cases h

/-- **Every group of the candidates is listed.** -/
theorem groupListed_groupCandidates :
    ∀ g ∈ groupCandidates constantRead aliasClass candidates,
      GroupListed constantRead aliasClass candidates g := by
  suffices h : ∀ (l : List (EndpointKey × Option (PointerOf × ℕ)))
      (init : List EndpointGroup),
      (∀ x ∈ l, x ∈ candidates) →
      (∀ g ∈ init, GroupListed constantRead aliasClass candidates g) →
      ∀ g ∈ l.foldl (addCandidate constantRead aliasClass) init,
        GroupListed constantRead aliasClass candidates g from
    h candidates [] (fun _ hx => hx) (by simp)
  intro l
  induction l with
  | nil => intro init _ h; exact h
  | cons x l ih =>
    intro init hl h
    exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (groupListed_addCandidate constantRead aliasClass candidates (hl x List.mem_cons_self) h)

/-- **The alias law from pairs of candidates.** A skipped digit read has the zero linear part,
and two kept reads of one digit and one class have the same linear part. Then keys in one group
share their linear part.

Why each premise is there:
* `constant`: Rust skips a read whose support is empty, so its linear part must be zero.
* `pairs`: Rust puts two reads of one digit and one class in one field. -/
theorem aliasesShareLinearParts_of_pairs {α : Type} [Zero α] (linear : EndpointKey → α)
    (constant : ∀ c ∈ candidates, c.2.isSome → constantRead c.1 = true → linear c.1 = 0)
    (pairs : ∀ k₁ k₂ d i, (k₁, some d) ∈ candidates → (k₂, some d) ∈ candidates →
      constantRead k₁ = false → constantRead k₂ = false → aliasClass k₁ = some i →
      aliasClass k₂ = some i → linear k₂ = linear k₁) :
    AliasesShareLinearParts constantRead aliasClass candidates linear := by
  refine ⟨constant, fun group hgroup key hkey => ?_⟩
  have listed := groupListed_groupCandidates constantRead aliasClass candidates group hgroup
  obtain ⟨d, i, hd, hi, hmem, hconst, hclass⟩ := listed.2 key hkey
  obtain ⟨hfirst, hfc, hfi⟩ := listed.1 d i hd hi
  exact pairs _ _ d i hfirst hmem hfc hconst hfi hclass

end Groups

/-! ### Candidates and their digits -/

/-- **A key of a base digit reads that digit.** -/
theorem ChunkShape.readDigit_of_mem_keys (chunk : ChunkShape) (π u : ℕ) {key : EndpointKey}
    (h : key ∈ chunk.keys π u) : key.readDigit = some (.base π, u) := by
  simp only [ChunkShape.keys, List.mem_append, List.mem_map] at h
  rcases h with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | h
  · rfl
  · rfl
  · rfl
  · split_ifs at h <;> simp at h
    all_goals rcases h with rfl | rfl <;> rfl

/-- **A candidate digit read reads its digit**, and a base digit belongs to a port. -/
theorem EndpointShape.readDigit_of_mem_candidates {ports : ℕ} (shape : EndpointShape ports)
    {places : List CyclePlace} {forms : ℕ} {flags : List ℕ} {cycleChunks : ℕ}
    {key : EndpointKey} {d : PointerOf × ℕ}
    (h : (key, some d) ∈ shape.candidates places forms flags cycleChunks) :
    key.readDigit = some d ∧ ∀ π, d.1 = .base π → π < ports := by
  simp only [EndpointShape.candidates, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨π, -, ⟨chunk, u⟩, -, h⟩) |
    ⟨place, -, u, -, h⟩) | ⟨_, _, h⟩
  · simp at h
  · simp at h
  · obtain ⟨k, hk, h⟩ := h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ChunkShape.readDigit_of_mem_keys chunk π u hk, fun π' h' => by
      obtain rfl := PointerOf.base.inj h'
      exact π.isLt⟩
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun π' h' => by cases h'⟩
  · simp at h

/-! ### Linear parts from coefficients -/

/-- **Two affine reads with the same coefficients have the same linear part.** -/
theorem DigitRead.linearPart_congr {r₁ r₂ : DigitRead} (radix : r₁.radix = r₂.radix)
    (a₁ : r₁.affine = true) (a₂ : r₂.affine = true)
    (h : ∀ v, 0 < v → v < r₁.radix → r₁.coefficient v = r₂.coefficient v)
    (indicator : ℕ → F128) : r₁.linearPart indicator = r₂.linearPart indicator := by
  unfold DigitRead.linearPart
  rw [← radix]
  refine Finset.sum_congr rfl fun v hv => ?_
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · simp [DigitRead.coefficient, a₁, a₂]
  · rw [h v hpos (Finset.mem_range.mp hv)]

/-- **An affine read with zero coefficients has the zero linear part.** -/
theorem DigitRead.linearPart_eq_zero {r : DigitRead} (a : r.affine = true)
    (h : ∀ v, 0 < v → v < r.radix → r.coefficient v = 0) (indicator : ℕ → F128) :
    r.linearPart indicator = 0 := by
  unfold DigitRead.linearPart
  refine Finset.sum_eq_zero fun v hv => ?_
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · simp [DigitRead.coefficient, a]
  · rw [h v hpos (Finset.mem_range.mp hv), zero_mul]

namespace PortedLayouts

variable {O : OracleBundle} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints) (origin : ℕ)

/-- **A digit key's read is an affine read of its digit**, with one value per digit value. -/
theorem keyDigitRead_of_readDigit {key : EndpointKey} {p : PointerOf} {u : ℕ}
    (h : key.readDigit = some (p, u)) (valid : ∀ π, p = .base π → π < ports) (lane : ℕ) :
    ∃ read, layouts.keyDigitRead points origin lane key = some (p, u, read) ∧
      read.radix = 2 ^ layouts.keyWidth key ∧ read.affine = true := by
  cases key <;> simp only [EndpointKey.readDigit, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact ⟨_, rfl, by simp [keyWidth, EndpointKey.readDigit, digitReadOf], rfl⟩
    | (have hπ := valid _ rfl
       simp only [keyDigitRead, hπ, ↓reduceDIte]
       exact ⟨_, rfl, by
         simp [keyWidth, EndpointKey.readDigit, digitReadOf, pointerWidths, hπ], rfl⟩)

variable (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- **A digit key's linear part is its digit read's linear part.** -/
theorem keyLinear_of_readDigit {key : EndpointKey} (h : key.readDigit.isSome) :
    layouts.keyLinear points origin words routes selector increment indicator draws key =
      fun lane g => match layouts.keyDigitRead points origin (vertexIndex lane) key with
        | some (p, u, read) => read.linearPart (indicator p u g)
        | none => 0 := by
  cases key <;> simp [EndpointKey.readDigit] at h <;> rfl

/-- **Two reads of one digit with equal coefficients have equal linear parts.**

Why each premise is there. `h₁` and `h₂` say both keys read digit `(p, u)`, and `valid` that a
base digit belongs to a port. `same` compares the coefficients of the digit's columns. -/
theorem keyLinear_eq_of_coefficients {k₁ k₂ : EndpointKey} {p : PointerOf} {u : ℕ}
    (h₁ : k₁.readDigit = some (p, u)) (h₂ : k₂.readDigit = some (p, u))
    (valid : ∀ π, p = .base π → π < ports)
    (same : ∀ lane v, 0 < v → v < 2 ^ digitWidth (layouts.pointerWidths p) u →
      layouts.keyCoefficient points origin lane k₁ v =
        layouts.keyCoefficient points origin lane k₂ v) :
    layouts.keyLinear points origin words routes selector increment indicator draws k₂ =
      layouts.keyLinear points origin words routes selector increment indicator draws k₁ := by
  rw [layouts.keyLinear_of_readDigit points origin words routes selector increment indicator
      draws (key := k₁) (by simp [h₁]),
    layouts.keyLinear_of_readDigit points origin words routes selector increment indicator
      draws (key := k₂) (by simp [h₂])]
  funext lane g
  obtain ⟨r₁, e₁, x₁, a₁⟩ := layouts.keyDigitRead_of_readDigit points origin h₁ valid
    (vertexIndex lane)
  obtain ⟨r₂, e₂, x₂, a₂⟩ := layouts.keyDigitRead_of_readDigit points origin h₂ valid
    (vertexIndex lane)
  have w₁ : layouts.keyWidth k₁ = digitWidth (layouts.pointerWidths p) u := by
    unfold keyWidth; rw [h₁]
  have w₂ : layouts.keyWidth k₂ = digitWidth (layouts.pointerWidths p) u := by
    unfold keyWidth; rw [h₂]
  simp only [e₁, e₂]
  refine DigitRead.linearPart_congr (by rw [x₁, x₂, w₁, w₂]) a₂ a₁
    (fun v hv hlt => ?_) _
  have := same (vertexIndex lane) v hv (by rwa [x₂, w₂] at hlt)
  simp only [keyCoefficient, e₁, e₂] at this
  exact this.symm

/-- **A digit read with zero coefficients has the zero linear part.** -/
theorem keyLinear_eq_zero_of_coefficients {key : EndpointKey} {p : PointerOf} {u : ℕ}
    (h : key.readDigit = some (p, u)) (valid : ∀ π, p = .base π → π < ports)
    (zero : ∀ lane v, 0 < v → v < 2 ^ digitWidth (layouts.pointerWidths p) u →
      layouts.keyCoefficient points origin lane key v = 0) :
    layouts.keyLinear points origin words routes selector increment indicator draws key = 0 := by
  rw [layouts.keyLinear_of_readDigit points origin words routes selector increment indicator
      draws (key := key) (by simp [h])]
  funext lane g
  obtain ⟨r, e, x, a⟩ := layouts.keyDigitRead_of_readDigit points origin h valid
    (vertexIndex lane)
  have w : layouts.keyWidth key = digitWidth (layouts.pointerWidths p) u := by
    unfold keyWidth; rw [h]
  simp only [e, Pi.zero_apply]
  refine DigitRead.linearPart_eq_zero a (fun v hv hlt => ?_) _
  have := zero (vertexIndex lane) v hv (by rwa [x, w] at hlt)
  simpa only [keyCoefficient, e] using this

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
