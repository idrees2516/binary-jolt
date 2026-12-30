import BinaryJoltQed.Piop.Straddle.Defs.Family

/-!
# Straddle occupancy of a Zicclsm proof

Under Zicclsm the verifier's branches depend on which straddle families the statement declares,
not on the configuration alone. Each family $P$ (loads, then stores) is either absent or declared
with a record table of capacity $B_P$, whose record dimension is
$m_P = \operatorname{bitwidth}(B_P - 1)$. A capacity of one gives $m_P = 0$: the family's record
point is empty and its record-only members have no record-coordinate rounds. They keep their
lane rounds: the first record-only member, `LinkWeights`, spans the lane cube with the lane mask
$[\ell < 1]$ (`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:36-39`).
A capacity of one also admits zero live records.

The four regimes are empty, load only, store only and both. Every step that Rust gates on
`has_straddle_load()` (the `Inc` opening of the Memory router, the `IncLink` challenge of the
bits reduction, the crossing loads of the lane routes) is gated on `hasLoad`. A store-only proof
is occupied (`any`) but has no straddle load.

## Main definitions

* `ZicclsmOccupancy`: the record dimensions of the declared families.
* `ZicclsmOccupancy.hasLoad`, `hasStore`, `any`, `count`, `occupied`: the regime.
* `ZicclsmOccupancy.M`: the largest record dimension, which sets the loss of the key link.
* `ZicclsmOccupancy.d`, `ZicclsmOccupancy.e`: the digit counts of a cycle and of a RAM word
  index in a straddle segment.

## Main statements

* `ZicclsmOccupancy.count_eq_length`, `ZicclsmOccupancy.any_eq_decide`,
  `ZicclsmOccupancy.any_eq_false_iff`: the regime read from the count and the declared list.
* `ZicclsmOccupancy.le_M`, `ZicclsmOccupancy.M_le_of_records_le`: `M` bounds every declared record
  dimension and is bounded by any common bound.
* `ZicclsmOccupancy.empty_regime`, `loadOnly_regime`, `storeOnly_regime`, `both_regime`: the four
  regimes, evaluated.
* `ZicclsmOccupancy.one_le_d`, `ZicclsmOccupancy.two_le_e`: the digit counts at the admitted
  sizes.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Piop.Straddle (Family)

/-- **The straddle occupancy** of a Zicclsm statement: for each family, the record dimension
$m_P$ of its declared table, or `none` when the family declares no record. Rust computes it from
the declared capacities, in `Family::ALL` order.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_records`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::TileTable::records` -/
structure ZicclsmOccupancy where
  /-- The record dimension $m_L$ of the load family, when declared. -/
  load : Option ℕ
  /-- The record dimension $m_S$ of the store family, when declared. -/
  store : Option ℕ
  deriving DecidableEq, Repr

namespace ZicclsmOccupancy

variable (occ : ZicclsmOccupancy)

/-- The record dimension of a family, when declared. -/
def records : Family → Option ℕ
  | .load => occ.load
  | .store => occ.store

/-- Whether the load family is declared. Rust gates the Memory router's `Inc` opening, the
`IncLink` challenge and the crossing loads of the lane routes on this bit.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::has_straddle_load`,
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs:88`,
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs:292`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:242-248` -/
def hasLoad : Bool :=
  occ.load.isSome

/-- Whether the store family is declared. Only a store writes RAM through a port, so this bit
gates the port write terms. -/
def hasStore : Bool :=
  occ.store.isSome

/-- Whether some straddle family is declared: the proof then runs the straddle value bind, the
key link and the port reductions. -/
def any : Bool :=
  occ.hasLoad || occ.hasStore

/-- The number $k$ of declared families. -/
def count : ℕ :=
  occ.hasLoad.toNat + occ.hasStore.toNat

/-- The declared families in key order, loads first.
`crates/binary-jolt-arith/src/straddle.rs::Family::ALL` -/
def occupied : List Family :=
  [Family.load, Family.store].filter fun family => (occ.records family).isSome

/-- The largest record dimension $M = \max(m_L, m_S)$, zero when no family is declared.

In the link phase each declared family draws two linear coefficients and its record point of
length $m_P$ in one relation, of loss $m_P + 1$; so the straddle groups of the link phase have
loss $M + 1$, the degree of the key-link identity
(`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs:97-103`).

The Ports phase is charged differently, and $M + 1$ is not its loss. Each port family is one
relation, whose loss is the sum over its nonempty challenge groups: one for each nonempty linear
group (the cycle mirrors, `μ` and `μ′`, the `η_π`, the port mirrors) and $m_P$ for its record
point `τ_P` (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs:92-121`). The
phase loss is the largest relation loss, or 1 when no group is drawn
(`crates/binary-jolt-verifier/src/grinding/phase.rs:199-216`). A load family of capacity one has
$m_P = 0$ but loss at least 3, from its cycle mirrors, its `η_π` and its port mirrors. -/
def M : ℕ :=
  max (occ.load.getD 0) (occ.store.getD 0)

/-- The number $d = \lceil \log T / 4 \rceil$ of balanced digits of a cycle index in a straddle
segment.
`crates/binary-jolt-verifier/src/statement/straddle.rs::digit_widths` -/
def d (logT : ℕ) : ℕ :=
  (logT + 3) / 4

/-- The number $e = \lceil \log K_{\mathrm{ram}} / 4 \rceil$ of balanced digits of a RAM word
index in a straddle segment.
`crates/binary-jolt-verifier/src/statement/straddle.rs::digit_widths` -/
def e (logKRam : ℕ) : ℕ :=
  (logKRam + 3) / 4

/-- The empty regime: no straddle record. -/
def empty : ZicclsmOccupancy := ⟨none, none⟩

/-- The number $k$ of declared families is the length of the list of declared families. -/
theorem count_eq_length : occ.count = occ.occupied.length := by
  rcases occ with ⟨_ | _, _ | _⟩ <;> rfl

/-- Some family is declared exactly when at least one is: $k > 0$. -/
theorem any_eq_decide : occ.any = decide (0 < occ.count) := by
  rcases occ with ⟨_ | _, _ | _⟩ <;> rfl

/-- The occupancy is empty exactly when no family is declared. -/
theorem any_eq_false_iff : occ.any = false ↔ occ = empty := by
  rcases occ with ⟨_ | _, _ | _⟩ <;> simp [any, hasLoad, hasStore, empty]

/-- The record dimension of the load family is $m_L$, when declared. -/
theorem records_load : occ.records .load = occ.load := rfl

/-- The record dimension of the store family is $m_S$, when declared. -/
theorem records_store : occ.records .store = occ.store := rfl

/-- Each declared record dimension is at most $M$. -/
theorem le_M {family : Family} {m : ℕ} (h : occ.records family = some m) : m ≤ occ.M := by
  cases family <;> simp only [records] at h <;> simp only [M, h, Option.getD_some]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **A bound on every family's record dimension bounds $M$**, an absent family reading 0. -/
theorem M_le_of_records_le {n : ℕ} (h : ∀ family, (occ.records family).getD 0 ≤ n) :
    occ.M ≤ n :=
  max_le (h .load) (h .store)

/-! ## The four occupancy regimes -/

/-- The empty regime takes no straddle branch. -/
theorem empty_regime :
    empty.hasLoad = false ∧ empty.hasStore = false ∧ empty.any = false ∧ empty.count = 0 ∧
      empty.M = 0 ∧ empty.occupied = [] := by
  decide

/-- A load-only proof of capacity one: occupied, with a straddle load and $M = 0$. -/
theorem loadOnly_regime :
    let occ : ZicclsmOccupancy := ⟨some 0, none⟩
    occ.hasLoad = true ∧ occ.hasStore = false ∧ occ.any = true ∧ occ.count = 1 ∧ occ.M = 0 ∧
      occ.occupied = [.load] := by
  decide

/-- A store-only proof of capacity one is occupied but has no straddle load, so it takes none of
the branches that Rust gates on `has_straddle_load()`. -/
theorem storeOnly_regime :
    let occ : ZicclsmOccupancy := ⟨none, some 0⟩
    occ.hasLoad = false ∧ occ.hasStore = true ∧ occ.any = true ∧ occ.count = 1 ∧ occ.M = 0 ∧
      occ.occupied = [.store] := by
  decide

/-- Both families declared, with $m_L = 2$ and $m_S = 1$: $M = 2$. -/
theorem both_regime :
    let occ : ZicclsmOccupancy := ⟨some 2, some 1⟩
    occ.hasLoad = true ∧ occ.hasStore = true ∧ occ.any = true ∧ occ.count = 2 ∧ occ.M = 2 ∧
      occ.occupied = [.load, .store] := by
  decide

/-- At the admitted sizes ($1 \le \log T$, $5 \le \log K_{\mathrm{ram}} \le 31$) a cycle has at
least one digit and a RAM word index at least two.
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::general_sizes` -/
theorem one_le_d {logT : ℕ} (h : 1 ≤ logT) : 1 ≤ d logT := by
  unfold d
  omega

/-- At $\log K_{\mathrm{ram}} \ge 5$ a RAM word index has at least two digits. -/
theorem two_le_e {logKRam : ℕ} (h : 5 ≤ logKRam) : 2 ≤ e logKRam := by
  unfold e
  omega

end ZicclsmOccupancy

end BinaryJoltQed.Piop.Stages
