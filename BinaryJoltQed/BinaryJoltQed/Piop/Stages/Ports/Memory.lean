import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The port tables that the RAM checks read

With port families the RAM checks of `memory.read` and `memory.value` read and write RAM through
ports beside the native accesses. They see each family through two tables over the RAM words
`k < 2^a` and the cycles `j < 2^t`:

* an accessor `P`, a family that reads its old words virtually, opens its read-address table
  `RA_P[k, j]` (`port_ra`);
* a writer `P` opens its write table `WA_P[k, i, j]`, the bits `i` of its increments (`port_wa`).

`PortMemoryHooks` names these tables; any port extension (straddles, Keccak, Xbigint) gives
them. From them follow the RAM history with the port writes, in which a port write is visible
from the next cycle on (`portRamVal`, `portRamFinal`), and the two residuals that the shared
protection draw of `memory.read` tests:

* `combinedProtectionResidual`: the native protected-write residual `P(p, r₃)` plus
  `C(k) WA(k, p, r₃)`, where `C` is the mask of the protected words. The writer address `q`
  separates the words `k`, but the native and the port parts share the coefficient `γ_p`, so a
  test at the field point `(p, r₃)` does not separate them. On the Boolean cube they separate
  once the native and port writes never fall on one cycle
  (`combinedProtection_splits_of_disjoint`).
* `portOverlapResidual`: an accessor's read times the native protected store
  `C(k) Store(j) Inc[i, j]`. The accessor's read multiplies the protected RAM state, so this
  term enters the RAM read claim with the product `γ_p γ_mem` of two draws
  (`sum_portRa_mul_protected`), and the joint draw of both coefficients tests a residual of degree
  two (`prob_quad_zero`).

## Main definitions

* `PortMemoryHooks`, `PortMemoryHooks.portWrites`: the port tables and the summed port write.
* `portRamVal`, `portRamFinal`: RAM before each cycle and the final RAM with the port writes.
* `combinedProtectionTable`, `combinedProtectionResidual`: the combined protection residual on
  the cube and at a field point.
* `WriteCyclesDisjoint`: at each cycle either the native or the port writes vanish.
* `portOverlapResidual`, `portOverlapValue`: the overlap of the port reads with the native
  protected stores, and its value at the bit point.

## Main statements

* `combinedProtectionResidual_eq`: the residual is the native part plus `C(k)` times the port
  part, the form of Rust's terminal.
* `combinedProtectionResidual_bits`: on the cube the residual is its table.
* `combinedProtection_splits_of_disjoint`: on the cube, under `WriteCyclesDisjoint`, the combined
  residual vanishes exactly when the native and the port residuals both vanish.
* `sum_portRa_mul_protected`, `portOverlapValue_eq_zero`: the overlap term of the RAM read sum,
  and its vanishing from the residual on the cube.
* `prob_quad_zero`: a nonzero polynomial `A + x B + y D + x y E` vanishes at a uniform pair
  `(x, y)` with probability at most `2 / |F|`.

## Implementation notes

The port tables here are fixed given the transcript before `memory.read`, and do not depend on
the later draws of `memory.read`. They may depend on earlier draws: Rust's read-address
contribution already reads earlier prefix coefficients and the bit point
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:302-314`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:293-300`). Rust opens each writer's table
`WA_P` separately (`port_wa`, `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:31-37`)
and the RAM expressions use their sum `Σ_P WA_P`
(`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:79-85`,
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-310`); here `portWa` holds the
tables of the writers and `portWrites` their sum. Rust's opening `port_ra` is the fold `γ_mem`
times the read-address table `RA_P` named here
(`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::access`, lines
121-128, and `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:205`, which
draws the fold). The native tables (`RamVal`, `RamFinal`, `C`, `Store`, `Inc` and the native
residual) are parameters, so that these definitions do not depend on the layout of a
configuration.

Splitting the combined residual at a field point is false, even with disjoint write cycles.
Take one RAM word (`a = 0`, `C = 1`), two cycles (`t = 1`), the native residual `1` at bit 0 and
cycle 0 and zero elsewhere, and one writer that writes `c ∉ {0, 1}` at bit 0 and cycle 1. At the
bit point `p = 0` and `r₃ = (1 + c)⁻¹` the combined residual is `1 + r₃ + c r₃ = 0` (the field has
characteristic two), but the native residual is `1 + r₃ ≠ 0`. The split therefore needs the cube
and the disjointness of the write cycles (`WriteCyclesDisjoint`). In the instance whose only
writing port family is the straddle store family, it would follow from two facts: a cycle that a
store record names is a straddling store cycle, and the native constraints make the native
increment `Inc` of a straddling store zero. The first fact, which ties committed records to
cycles, is not proved here (see `WriteCyclesDisjoint`).

## References

* `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`
  (lines 53-146): `port_output` (lines 72-89) adds `RA_P · Z` per accessor and, under protection,
  `eq(r₃, j) γ eq(q, k) C(k) Σ_P WA_P`; `input_expression` (lines 117-125) adds the port targets.
* `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect`
  (lines 321-337): the factor `γ eq(q, a_ram) C̃(a_ram)`.
* `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` and
  `RamPortPlan::writers` (lines 193-201): the accessors and the writers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **The port tables of a port plan**, read from the oracle data, over `2^a` RAM words and
`2^t` cycles:
* `portRa i d k j`: the read-address table `RA_P[k, j]` of accessor `i`, before the fold `γ_mem`;
* `portWa w d k b j`: the write table `WA_P[k, b, j]` of writer `w` at bit `b`.

They are part of the witness, fixed given the transcript before `memory.read`, and do not depend
on the later draws of `memory.read`; Rust opens the write table of each writer separately.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors`,
`RamPortPlan::writers` (lines 193-201) -/
structure PortMemoryHooks (O : OracleBundle) (a t : ℕ) where
  /-- The number of accessors, the families that read their old words virtually. -/
  accessors : ℕ
  /-- The number of writers. -/
  writers : ℕ
  /-- The read-address table of each accessor. -/
  portRa : Fin accessors → O.Data → Fin (2 ^ a) → Fin (2 ^ t) → F128
  /-- The write table of each writer. -/
  portWa : Fin writers → O.Data → Fin (2 ^ a) → Fin 64 → Fin (2 ^ t) → F128

variable {O : OracleBundle} {a t : ℕ}

/-- **The summed port write** `Σ_P WA_P[k, b, j]` to bit `b` of word `k` at cycle `j`. -/
def PortMemoryHooks.portWrites (H : PortMemoryHooks O a t) (d : O.Data) (k : Fin (2 ^ a))
    (bit : Fin 64) (cycle : Fin (2 ^ t)) : F128 :=
  ∑ w, H.portWa w d k bit cycle

/-- **RAM before cycle `j` with the port writes**: the native state `ramVal` plus the port writes
of the earlier cycles. A port write is visible from the next cycle on.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic` -/
def portRamVal (H : PortMemoryHooks O a t) (ramVal : Fin (2 ^ a) → Fin 64 → Fin (2 ^ t) → F128)
    (d : O.Data) (k : Fin (2 ^ a)) (bit : Fin 64) (cycle : Fin (2 ^ t)) : F128 :=
  ramVal k bit cycle +
    ∑ earlier : Fin (2 ^ t), (if earlier < cycle then 1 else 0) * H.portWrites d k bit earlier

/-- **The final RAM with the port writes**: the native final state `ramFinal` plus every port
write. -/
def portRamFinal (H : PortMemoryHooks O a t) (ramFinal : Fin (2 ^ a) → Fin 64 → F128)
    (d : O.Data) (k : Fin (2 ^ a)) (bit : Fin 64) : F128 :=
  ramFinal k bit + ∑ cycle, H.portWrites d k bit cycle

section Protection

variable (H : PortMemoryHooks O a t) (native : Fin 64 → Fin (2 ^ t) → F128)
  (mask : Fin (2 ^ a) → F128) (d : O.Data)

/-- **The combined protection table at word `k`**: the native protected-write residual
`native[b, j]` plus `C(k)` times the port write, where `mask = C` is the indicator of the
protected words. -/
def combinedProtectionTable (k : Fin (2 ^ a)) (bit : Fin 64) (cycle : Fin (2 ^ t)) : F128 :=
  native bit cycle + mask k * H.portWrites d k bit cycle

/-- **The combined protection residual at word `k`** at the bit point `p` and the cycle point
`r₃`: the coefficient of `γ_p` at word `k` in the RAM read claim. The read member weighs it by
`eq(q, k)` and sums over `k`; the native part does not depend on `k`, so the writer address `q`
separates only the port parts of two words.
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic::port_output`
(lines 72-89) -/
def combinedProtectionResidual (p : Fin 6 → F128) (r₃ : Fin t → F128) (k : Fin (2 ^ a)) : F128 :=
  twoPartValue p r₃ (combinedProtectionTable H native mask d k)

/-- **The combined residual is the native part plus `C(k)` times the port part**, the form of
the terminal `eq(r₃, j) γ eq(q, k) C(k) Σ_P WA_P`. -/
theorem combinedProtectionResidual_eq (p : Fin 6 → F128) (r₃ : Fin t → F128) (k : Fin (2 ^ a)) :
    combinedProtectionResidual H native mask d p r₃ k =
      twoPartValue p r₃ native + mask k * twoPartValue p r₃ (H.portWrites d k) := by
  simp only [combinedProtectionResidual, combinedProtectionTable, twoPartValue, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-- **On the cube the combined residual is its table.** -/
theorem combinedProtectionResidual_bits (bit : Fin 64) (cycle : Fin (2 ^ t)) (k : Fin (2 ^ a)) :
    combinedProtectionResidual H native mask d (bits bit) (bits cycle) k =
      combinedProtectionTable H native mask d k bit cycle := by
  rw [combinedProtectionResidual, ← mleAt_mleAt]
  simp only [mleAt_bits]

/-- **Native and port writes fall on disjoint cycles**: at each cycle either the native
protected-write residual vanishes at every bit, or the summed port write `Σ_P WA_P` vanishes at
every word and bit. The writes of single writers may be nonzero at such a cycle and cancel in the
sum (the field has characteristic two). This premise is unproved here. In the instance whose only
writing port family is the straddle store family, it would follow from the native constraints and
a correspondence of records to cycles, also unproved: a cycle that a store record names is a
straddling store, at which the native increment `Inc` is zero, and every other cycle has no port
write.
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction/straddle.rs::StraddlePort::delta`
(lines 20-27) -/
def WriteCyclesDisjoint : Prop :=
  ∀ cycle, (∀ bit, native bit cycle = 0) ∨ ∀ k bit, H.portWrites d k bit cycle = 0

/-- **On the cube the combined protection residual splits.** If native and port writes fall on
disjoint cycles, the combined residual vanishes at every word and every Boolean bit and cycle
exactly when the native residual vanishes and the port write vanishes at every protected word.
At a field point the split is false; see the implementation notes. -/
theorem combinedProtection_splits_of_disjoint (disjoint : WriteCyclesDisjoint H native d) :
    (∀ k (bit : Fin 64) (cycle : Fin (2 ^ t)),
        combinedProtectionResidual H native mask d (bits bit) (bits cycle) k = 0) ↔
      (∀ bit cycle, native bit cycle = 0) ∧
        ∀ k bit cycle, mask k * H.portWrites d k bit cycle = 0 := by
  simp only [combinedProtectionResidual_bits, combinedProtectionTable]
  constructor
  · intro zero
    have separate (k : Fin (2 ^ a)) (bit : Fin 64) (cycle : Fin (2 ^ t)) :
        native bit cycle = 0 ∧ mask k * H.portWrites d k bit cycle = 0 := by
      have sum := zero k bit cycle
      rcases disjoint cycle with noNative | noPorts
      · rw [noNative bit, zero_add] at sum
        exact ⟨noNative bit, sum⟩
      · rw [noPorts k bit, mul_zero, add_zero] at sum
        exact ⟨sum, by rw [noPorts k bit, mul_zero]⟩
    exact ⟨fun bit cycle => (separate ⟨0, Nat.two_pow_pos a⟩ bit cycle).1,
      fun k bit cycle => (separate k bit cycle).2⟩
  · rintro ⟨noNative, noPorts⟩ k bit cycle
    rw [noNative, noPorts, add_zero]

end Protection

section Overlap

variable (H : PortMemoryHooks O a t) (mask : Fin (2 ^ a) → F128) (store : Fin (2 ^ t) → F128)
  (inc : Fin 64 → Fin (2 ^ t) → F128) (d : O.Data)

/-- **The overlap of the port reads with the native protected stores** at bit `b` and cycle `j`:
`(Σ_P Σ_k RA_P[k, j] C(k)) Store(j) Inc[b, j]`. It vanishes on the cube when no accessor reads a
protected word at a cycle whose native store changes it. -/
def portOverlapResidual (bit : Fin 64) (cycle : Fin (2 ^ t)) : F128 :=
  (∑ i, ∑ k, H.portRa i d k cycle * mask k) * store cycle * inc bit cycle

/-- **The overlap at the bit point `p`**: the sum over the cycles `j` of the overlap read at
`(p, j)`, the coefficient of `γ_p γ_mem` in the RAM read claim. -/
def portOverlapValue (p : Fin 6 → F128) : F128 :=
  ∑ cycle, mleAt p fun bit => portOverlapResidual H mask store inc d bit cycle

/-- **The accessors' reads of the protection term are the overlap value.** Each accessor's read
multiplies the protected RAM state `RamVal + γ_p C(k) Store(j) Inc(p, j)`; the part with `γ_p`
summed over the accessors, the words and the cycles is `γ_p` times `portOverlapValue`.
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic::port_output`
(lines 72-89) -/
theorem sum_portRa_mul_protected (p : Fin 6 → F128) :
    ∑ i, ∑ k, ∑ cycle, H.portRa i d k cycle *
        (mask k * store cycle * mleAt p fun bit => inc bit cycle) =
      portOverlapValue H mask store inc d p := by
  have read (cycle : Fin (2 ^ t)) :
      (mleAt p fun bit => portOverlapResidual H mask store inc d bit cycle) =
        ∑ i, ∑ k, H.portRa i d k cycle *
          (mask k * store cycle * mleAt p fun bit => inc bit cycle) := by
    simp only [portOverlapResidual]
    rw [mleAt_const_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [portOverlapValue, read]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **A vanishing overlap on the cube has value zero at every bit point.** -/
theorem portOverlapValue_eq_zero (zero : ∀ bit cycle, portOverlapResidual H mask store inc d bit
    cycle = 0) (p : Fin 6 → F128) : portOverlapValue H mask store inc d p = 0 := by
  simp only [portOverlapValue, zero, mleAt_const, Finset.sum_const_zero]

end Overlap

/-! ## The joint draw of two coefficients -/

/-- A union bound over a uniform pair: a first coordinate that is bad with probability at most
`δ`, and at every good first coordinate an event of probability at most `ε` over the second,
give the event probability at most `δ + ε`. -/
private theorem prob_pair_le_add {α β : Type} [SampleableType α] [SampleableType β]
    (bad : α → Prop) (event : α × β → Prop) {δ ε : ℝ≥0∞}
    (first : Pr{let x ← $ᵗ α}[bad x] ≤ δ)
    (second : ∀ x, ¬ bad x → Pr{let y ← $ᵗ β}[event (x, y)] ≤ ε) :
    Pr{let z ← $ᵗ (α × β)}[event z] ≤ δ + ε := by
  refine (prEvent_mono _ _ (fun z => bad z.1 ∨ (¬ bad z.1 ∧ event z)) fun z held =>
    (em (bad z.1)).elim Or.inl fun good => Or.inr ⟨good, held⟩).trans
    ((prEvent_or_le _ _ _).trans (add_le_add
      ((SampleableType.prEvent_uniformSample_fst bad).le.trans first)
      (SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun x => ?_)))
  by_cases b : bad x
  · rw [prEvent_eq_zero_of_forall_not _ _ fun _ held => held.1 b]
    exact zero_le
  · exact (prEvent_mono _ _ _ fun _ held => held.2).trans (second x b)

/-- An affine function `c₀ + y c₁` of one field element, not identically zero, vanishes at a
uniform point with probability at most `1 / |F|`. -/
private theorem prob_line_zero (c₀ c₁ : F128) (h : ¬ (c₀ = 0 ∧ c₁ = 0)) :
    Pr{let y ← $ᵗ F128}[c₀ + y * c₁ = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  refine prob_affine_zero (fun y => c₀ + y * c₁) (fun x y s => ?_) fun zero => h ?_
  · simp only [smul_eq_mul]
    ring
  · have at0 := zero 0
    have at1 := zero 1
    simp only [zero_mul, add_zero, one_mul] at at0 at1
    exact ⟨at0, by rwa [at0, zero_add] at at1⟩

/-- **A nonzero polynomial of degree one in each of two draws vanishes at a uniform pair with
probability at most `2 / |F|`** (Schwartz–Zippel in degree two). The RAM read claim with port
reads has this form in `(γ_p, γ_mem)`: the read difference `A`, the protection residual `B`, the
virtual-read difference `D` and the overlap `E` (`portOverlapValue`). The bound needs the two
coefficients in one joint draw. -/
theorem prob_quad_zero (A B D E : F128) (h : ¬ (A = 0 ∧ B = 0 ∧ D = 0 ∧ E = 0)) :
    Pr{let z ← $ᵗ (F128 × F128)}[A + z.1 * B + z.2 * D + z.1 * z.2 * E = 0] ≤
      2 / (Fintype.card F128 : ℝ≥0∞) := by
  rw [ENNReal.div_eq_inv_mul, mul_two]
  have form (x y : F128) :
      A + x * B + y * D + x * y * E = (A + x * B) + y * (D + x * E) := by ring
  simp only [form]
  refine prob_pair_le_add (fun x => A + x * B = 0 ∧ D + x * E = 0)
    (fun z => A + z.1 * B + z.2 * (D + z.1 * E) = 0) ?_
    fun x good => prob_line_zero (A + x * B) (D + x * E) good
  by_cases slope : D = 0 ∧ E = 0
  · refine (prEvent_mono _ _ _ fun x bad => bad.1).trans (prob_line_zero A B fun zero => h ?_)
    exact ⟨zero.1, zero.2, slope.1, slope.2⟩
  · exact (prEvent_mono _ _ _ fun x bad => bad.2).trans (prob_line_zero D E slope)

end BinaryJoltQed.Piop.Stages
