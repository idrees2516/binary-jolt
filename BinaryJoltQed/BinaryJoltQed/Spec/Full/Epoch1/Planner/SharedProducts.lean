import BinaryJoltQed.Spec.Full.Epoch1.Planner.LateBatch
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PricedPlanner
import BinaryJoltQed.Piop.Integer.Defs.Planner

/-!
# The `F_q` multiplications of a shared-record plan

The integer verifier spends `F_q` multiplications that every candidate schedule pays. Rust
counts them in `frontend::multiplications` for a per-class layout and in
`frontend::shared_multiplications` for a shared-record layout. This module defines the second
count from the capacity header. It reuses the M weight plans `Planner.rectangleCost` of the
integer model.

The per-class count reads the rectangles of Rust's `Layout::new` and, with Xbigint, the limb
plans of the Xbigint classes. Here it stays a parameter. `Planner/PerClassProducts.lean`
computes it for headers without Xbigint classes. For headers with an Xbigint class it stays a
parameter, since the model does not compute the Xbigint limb plans.

## Main definitions

* `mOpcodeAt`: the M opcode at a catalogue position.
* `mConstantForms`: the forms with a nonzero constant of an M class.
* `sharedFqMultiplications`: Rust's `shared_multiplications`.
* `requestFqMultiplications`: the count of a request, given the per-class count.
* `frontendFactsOf`: the frontend facts with the concrete late batch and shared count.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open BinaryJoltQed.Piop.Integer.Records (MOpcode)

/-- **The M opcode at a catalogue position.** The order is `MOpcode.index`. -/
def mOpcodeAt (i : Fin 13) : MOpcode :=
  MOpcode.all.getD i.val (.inl .mul)

/-- **The catalogue position of `mOpcodeAt i` is `i`.** -/
theorem mOpcodeAt_index (i : Fin 13) : (mOpcodeAt i).index = i := by
  revert i; decide

/-- **The forms with a nonzero constant of an M class.** Each equation has a left, a right and
an output form. This is `Planner.constantForms` at a block of the class.

`crates/binary-jolt-verifier/src/bitz/piop/claims.rs::constant_forms` -/
def mConstantForms (opcode : MOpcode) : ℕ :=
  (opcode.integerClass.equations.map fun equation =>
    ([equation.left, equation.right, equation.output].filter fun form =>
      decide (form.constantTerm ≠ 0)).length).sum

/-- **The count agrees with the integer model's count at every block.** -/
theorem mConstantForms_eq (block : BinaryJoltQed.Piop.Integer.Records.Block) :
    mConstantForms block.opcode = BinaryJoltQed.Piop.Integer.Planner.constantForms block := rfl

/-- **The cost of one M class in a shared-record layout.** It is the products of the class's
whole weight plan, the padding to the common width, its constant forms and two.

Read `sharedClassProducts width i`. `width` is the common row width exponent `b`. It is `none`
where Rust returns `PlanError::Catalog`: the class has no whole plan, or its plan is wider.

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::shared_multiplications` -/
def sharedClassProducts (width : ℕ) (i : Fin 13) : Option ℕ := do
  let opcode := mOpcodeAt i
  let planWidth := Nat.clog 2 opcode.integerClass.logicalBits
  let (products, _) ← BinaryJoltQed.Piop.Integer.Planner.rectangleCost opcode 0 planWidth
  if width < planWidth then none
  else some (products + (width - planWidth) + mConstantForms opcode + 2)

/-- **Rust's `F_q` multiplications of a shared-record layout.** With `m` record variables, `E`
the most `F_q` rows of a present class and `b` the common width, the base is
`3m + 5E + 2(m + b) + 10`. Each present class adds its cost. The tile walks add
`max(2 · edges + 3m + tiles, (4 + 2 · classes) · m)`. Here `tiles` sums the tile charges of the
capacities and `edges = 2(tiles - 1) + (m - 1)`.

Read `sharedFqMultiplications entries width logRecords`. It is `none` where Rust returns an
error: no class is present, a class is not M, a class cost fails, or a capacity reaches `2^32`.

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::shared_multiplications` -/
def sharedFqMultiplications (entries : Full.Epoch1.RecordEntries) (width logRecords : ℕ) :
    Option ℕ := do
  let classes := requestClasses entries
  if classes.isEmpty then none
  let opcodes ← classes.mapM fun c => if h : c.val < 13 then some (⟨c.val, h⟩ : Fin 13) else none
  let capacities := opcodes.map fun i => entries.capacityOf (.m i)
  if capacities.any (2 ^ 32 ≤ ·) then none
  let costs ← opcodes.mapM (sharedClassProducts width)
  let equations := (classes.map fun c =>
    (_root_.BinaryJoltQed.Full.classDescriptor c).fqRows).foldl max 0
  let m := logRecords
  let tiles := (capacities.map _root_.BinaryJoltQed.Full.tileCharge).sum
  let edges := 2 * (tiles - 1) + (m - 1)
  let tileWork := 2 * edges + 3 * m + tiles
  let reservedWork := (4 + 2 * classes.length) * m
  some (3 * m + 5 * equations + 2 * (m + width) + 10 + costs.sum + max tileWork reservedWork)

/-- **The `F_q` multiplications of a schedule request.** A request with a shared width uses the
shared count. A per-class request uses `perClass`, which reads the per-class layout. A failed
shared count reads as zero: Rust then aborts the plan before it prices a schedule.

Read `requestFqMultiplications perClass xbigint req`. `perClass xbigint req` is Rust's
`frontend::multiplications` at the request.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def requestFqMultiplications (perClass : Bool → ScheduleRequest → ℕ) (xbigint : Bool)
    (req : ScheduleRequest) : ℕ :=
  match req.sharedWidth with
  | some width => (sharedFqMultiplications req.entries width req.logRecords).getD 0
  | none => perClass xbigint req

/-- **The frontend facts with the concrete late batch and shared count.** Only Rust's per-class
count `frontend::multiplications` stays a parameter.

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
def frontendFactsOf (perClass : Bool → ScheduleRequest → ℕ) : FrontendFacts where
  fqMultiplications := requestFqMultiplications perClass
  late := requestLate

end BinaryJoltQed.Spec.Full.Epoch1
