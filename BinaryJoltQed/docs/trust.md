# Trust review for the epoch-1 proof

**Completeness, knowledge soundness and the path bound are proved for an interactive
protocol with ideal oracles, in which BitZ draws its prime with Rust's sampler.** No proof
is left as `sorry`, Lean's placeholder for a
missing proof. The theorems cover one execution of a public program without advice,
in RV64I with optional M and Zicclsm.
This page lists what each theorem relies on and who must make it true. The
[README](../README.md#terms) defines the terms, and the [reader path](reader-path.md)
explains the statements. File links are relative to this page.

## The main caveats

* **Ideal oracles, not cryptography.** The prover's sheets, and in a multilevel BitZ
  argument its extra bit tables, are ideal oracles that answer every query exactly.
  The theorems give no security result for WHIR, Fiat–Shamir or proof-of-work
  grinding. They make no zero-knowledge claim.
* **No numerical error bound.** No Lean declaration evaluates the soundness error
  `binaryJoltError s` to a number or bounds it numerically. No bit-security level is
  proved. The script `scripts/binary_jolt_composition_bound.py` computes separate
  Python estimates for the non-interactive system, outside the proof.
* **No Rust acceptance theorem.** The interactive verifier takes an admitted
  instance, not proof bytes. Lean proves neither that Rust parses bytes into these
  values nor that Rust runs the same checks
  ([Rust correspondence](#rust-correspondence-and-its-limits)).
* **A number-theory hypothesis.** The soundness theorem assumes
  `PublishedPrimeCountBound`, 60 lower bounds on prime counts that Lean does not
  prove ([checking the prime counts](#checking-the-prime-counts)).
* **Completeness up to one sampler attempt.** When BitZ samples its prime, the
  verifier runs a Lean model of Rust's sampler on uniformly random raw draws, metered
  from the lane cursor where the prime phase starts. The sampler can abort, so
  completeness has an error: the probability that one attempt aborts
  (`binaryJoltAbortError`). `binaryJolt_abortError_le` bounds it by 0.2555, under
  `PublishedPrimeCountBound` and the premise that the plan's work reservation leaves
  room for one attempt (`Integer.AllowanceCovers`). No Rust check enforces that premise,
  but Lean proves it, for admitted capacities, for every selected plan that samples its prime
  (`Integer.admittedSelectedPlanAllowanceCovers`, with the bound
  `Integer.primaryProductsWithin` on the prime-field products of the P1 layout).
  Admission of each instance bounds the M capacities by 2^27, so
  `binaryJolt_abortError_le_of_primeCount` bounds the error by 0.2555 for every shape in
  scope under `PublishedPrimeCountBound` alone. When the
  projection grind has bits, the Rust prover retries an aborted attempt at another
  nonce. These retries are outside the interactive model.
* **Narrow scope.** The theorems cover configuration masks 0 to 3 and one execution
  of a public program, proved by a single proof. They exclude executions with advice,
  committed programs, continuations (executions split into chunks with one proof
  each) and the add-ons Zbc, Xgf128, Xkeccak and Xbigint. The production
  configuration, mask 63, is therefore excluded.
* **Extraction time.** Lean gives no bound on the extractor's running time.
* **The Sail model.** "A valid run" means a run of the translated Sail model with
  the [settings below](#sail-and-the-start-of-execution).
* **Epoch-5 documents.** Epoch 5 is a pre-release format number,
  older than epoch 1. Pages such as [the mask-3 port model](arklib-model/mask3-ports.md)
  describe epoch 5, not the current Rust verifier.

## Assumptions by theorem

Each row is one assumption. "Premise" means a hypothesis of a theorem. "Model"
means a choice in the definitions that a reader must accept. "Deployment" means an
obligation outside Lean that applies when the result is used for the Rust system.

| Assumption | Kind | Theorems | Who must make it true | Details |
| --- | --- | --- | --- | --- |
| Lean's kernel, three standard axioms, and the pinned libraries | Model | All | Lean, ArkLib, Mathlib and the other packages | [Kernel and axiom audit](#kernel-and-axiom-audit) |
| ArkLib's definitions of completeness and round-by-round knowledge soundness | Model | Completeness, soundness | ArkLib | [Reader path](reader-path.md#8-round-by-round-knowledge-soundness-in-arklib) |
| The Sail model, its settings and patches | Model | Completeness, soundness | The Sail translation | [Sail](#sail-and-the-start-of-execution) |
| The shape is in scope | Premise | All | The caller | [Public inputs](#public-inputs-and-explicit-assumptions) |
| The instance is admitted | Premise | Completeness, soundness | The caller who builds an `Instance` | [Public inputs](#public-inputs-and-explicit-assumptions) |
| The source program agrees with the table and initial RAM | Premise | Completeness, soundness | Trusted preprocessing | [Public inputs](#public-inputs-and-explicit-assumptions) |
| The supplied input satisfies the honest-input relation (the set can be empty) | Premise | Completeness | The honest prover | [Public inputs](#public-inputs-and-explicit-assumptions) |
| `PublishedPrimeCountBound` | Premise | Soundness; the 0.2555 bound on the completeness error | Number theory | [Prime counts](#checking-the-prime-counts) |
| Ideal oracles for the sheets and the BitZ bit tables | Model | All | The model | [Public inputs](#public-inputs-and-explicit-assumptions) |
| Uniform challenges | Model | Completeness, soundness | The model | [Public inputs](#public-inputs-and-explicit-assumptions) |
| Rust's prime sampler, modelled in Lean, on uniformly random raw draws | Model | Completeness, soundness | The model | [Prime counts](#checking-the-prime-counts) |
| `Integer.AllowanceCovers` for the shape's plan | Premise | The 0.2555 bound on the completeness error | Proved for the plans selected for admitted capacities (`Integer.admittedSelectedPlanAllowanceCovers`, `Integer.primaryProductsWithin`); `binaryJolt_abortError_le_of_primeCount` states the 0.2555 bound without it | [Prime counts](#checking-the-prime-counts) |
| The Lean protocol and error table model Rust's | Deployment | All, when applied to Rust | Reviewers, by reading | [Rust correspondence](#rust-correspondence-and-its-limits) |
| A binding commitment and a sound Fiat–Shamir transform | Deployment | Soundness, when applied to Rust | Cryptographic analysis | [Non-interactive audit](noninteractive-audit.md) |

The path bound needs no premise beyond the scope, and no admitted instance.
Completeness holds for uniformly random challenges, with the abort probability of one
attempt of the prime sampler as error.

## Public inputs and explicit assumptions

The statements are in
[`Piop/Composition/Configured/Epoch1/Statements.lean`](../BinaryJoltQed/Piop/Composition/Configured/Epoch1/Statements.lean).
Each hypothesis below appears in them or in the definitions they use.

* **The shape is in scope.** `s.configuration.InScope = true`
  ([`Spec/Defs/Domain.lean`](../BinaryJoltQed/Spec/Defs/Domain.lean)).
* **The instance is admitted.** An `Instance s`
  ([`Spec/Defs/Instance/Admission.lean`](../BinaryJoltQed/Spec/Defs/Instance/Admission.lean))
  holds a statement, a final PC, an admitted base and a source listing, with proofs
  of these conditions:
  * the configuration is in scope;
  * the registration is valid, is for public programs, and admits the declared
    sizes, record capacities and resource caps (`PublicDomain`);
  * the record block is valid;
  * the placement is the one the placement search selects for the header. Its layout
    widths pass the width checks, its rows fit the total row limit, and its rectangles
    pass the rectangle checks (`PlacementAdmitted`);
  * base admission (`admitBase`) accepts the statement at the declared sizes and
    final PC, and fixes the initial memory, the I/O words and the protected words;
  * the program table's size exponent equals the shape's;
  * trusted preprocessing (`SourceProgram`), described below;
  * the program digest is the SHA3-256 hash of the epoch-1 public encoding of the
    program.

  These checks differ from Rust's release admission, and no theorem shows that either
  contains the other. For example, `Registration.valid` accepts commitment parameter
  set 1. Rust's release policy requires that the soundness certificate cover the row
  (`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::release`).
  The certificate covers only set 5
  (`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers`).
  This is a difference in descriptor policy.
* **Trusted preprocessing.** `SourceProgram`
  ([`Spec/Defs/Instance.lean`](../BinaryJoltQed/Spec/Defs/Instance.lean)) says that
  the source listing and the program table describe the same instructions, and that
  the initial RAM holds each listed instruction at its PC. Whoever prepares the public
  program must supply a listing for which it holds. Lean requires it of every admitted
  instance. The finite check `checkEpochOne` can establish it for a supplied listing
  (`Instance.ofChecks`). Rust's verifier does not see the listing.
* **No advice.** The initial state has an empty advice tape (`Spec.Epoch1.initial`).
* **Uniform challenges.** Soundness uses ArkLib's uniform draw at every challenge. A
  deployment needs a Fiat–Shamir argument that accounts for grinding.
* **Ideal oracles.** The first message gives oracle access to the multilinear
  extension of the sheets
  ([`Piop/Composition/Defs/Epoch1/SheetOracle.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/SheetOracle.lean)).
  In a multilevel BitZ argument the prover also sends its extra bit tables as an
  ideal oracle
  ([`Piop/Integer/Defs/Payload.lean`](../BinaryJoltQed/Piop/Integer/Defs/Payload.lean)).
  A deployment needs a commitment that binds the prover to extractable bits for
  each oracle and answers the queries that the model makes.
* **The prime-count hypothesis.** `Integer.PublishedPrimeCountBound` is an explicit
  argument of `binaryJolt_rbrKnowledgeSound` and of `binaryJolt_abortError_le`. A separate
  theorem needs no such bound:
  `Soundness.unreserved_knowledge_sound`
  ([`Piop/Composition/Epoch1/Proofs/Sound.lean`](../BinaryJoltQed/Piop/Composition/Epoch1/Proofs/Sound.lean))
  covers every shape whose placement has no M table. For an admitted instance, that means
  zero M capacity.
* **An honest input, for completeness only.** `binaryJolt_complete` quantifies over
  inputs in `HonestProverInput`
  ([`Piop/Composition/Defs/Epoch1/Honest.lean`](../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Honest.lean)):
  a halting Sail run, an instance whose header is the one the ladder computes from it,
  and sheets that encode the run. `binaryJolt_policyComplete` uses the header of each
  capacity policy instead. For a shape and policy with no such input, the statement
  holds vacuously. No theorem shows that a given program has an admitted instance with a
  halting run.

Lean can build an instance from computable checks on finite data. `Instance.ofChecks`
and `Instance.ofProof` in
[`Spec/Proofs/Instance/Admission.lean`](../BinaryJoltQed/Spec/Proofs/Instance/Admission.lean)
do so. The arguments of `Instance.ofChecks` and the fields of `DecodedChecks` in
`Spec/Defs/Instance/Admission.lean` list the checks. Neither requires that a verifier
accept.

## Rust correspondence and its limits

The Rust entry point is `crates/binary-jolt-verifier/src/verifier/entry.rs::verify`.
No theorem relates it to the Lean verifier. The Lean protocol is meant as an ideal
model of Rust. A comparison therefore first transforms the Rust verifier: replace each
commitment and opening by an ideal oracle, remove Fiat–Shamir and grinding, and
replace the raw draws that the prime sampler squeezes by uniform challenges. A reviewer who compares a Lean
definition with Rust should check four points.

1. The prover sends the same messages, with the same lengths, in the same order.
2. Between consecutive prover messages, the verifier draws the same challenge
   coordinates, in the same order, from the same sets.
3. The verifier accepts exactly when Rust's checks pass on those messages and
   challenges.
4. The relation describes the same valid runs as Rust's notion of a correct
   execution.

The [event comparison](arklib-model/epoch1-events.md) is a partial manual reading of points 1
and 2 for configurations 0 to 3, up to the oracle boundary. It compares the order of events
and selected counts, not every message length or challenge set. For most stages it reads
the Lean order from the protocol moves. For four parts it reads the order from the error
ledger's replay schedule instead: the BitZ front apart from the prime choice and the
integer argument, the sparse prologue of the outer batch, the crossing exchange and router
slots, and the router cycles. Its
[Differences](arklib-model/epoch1-events.md#differences) section lists two findings. With
an occupied crossing family, the RAM target check sits between two draws in Rust and after
both in Lean. On a failed check Rust draws nothing more. The Lean read protocol taken
alone keeps β and the later challenges on that path, and its verdict is rejection. The
composed protocol never takes that path. The ledger adds the bridge coefficient of the
cycle reduction under a different condition from Rust. Its
[closing section](arklib-model/epoch1-events.md#what-this-comparison-does-not-establish)
lists the points it leaves open and the remaining limits. No program checks it. Some Lean
docstrings cite the Rust item that a definition follows. A definition that differs
from Rust in any of the four points makes the theorem about a different protocol.

Rust does not compute the Lean total `binaryJoltError s`. It sets grinding from its
own table of phases
(`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::for_statement`), with the loss
rule `crates/binary-jolt-verifier/src/grinding/phase.rs::loss`. No theorem relates that
rule to the Lean total.

Some inputs are compared by machine in CI
([`binary-jolt-qed.yml`](../../.github/workflows/binary-jolt-qed.yml)). These checks
show agreement on selected inputs, not equivalence.

* `binary-jolt-lean-gen` generates Lean tables and test values from Rust. CI fails if
  a generated file is out of date.
* `check-routes` compares the Lean route tensors with Rust's entry by entry, at a
  fixed list of sample layouts.
* Compiled Lean tests run on [fixtures](executable-layer/validation.md) that Rust
  generates, and CI checks that the fixtures are current.
* The [citation checker](../scripts/citations/check_citations.py) checks that the Rust
  items and line ranges it recognizes in Lean citations exist. Its docstring lists
  what it skips. It cannot check that a formula matches.

The tests compare the separate [executable verifier](executable-layer.md) with Rust,
not the interactive model. The executable `verify-fixtures` runs the whole executable
verifier on 16 epoch-1 RV64I proofs that the Rust prover made with a transparent
commitment. It requires that each proof be accepted and that tampered copies be
rejected. No test runs the composed epoch-1 interactive protocol against Rust.

## Sail and the start of execution

The relation starts **after initialization**. Lean proves properties of the
[RISC-V model translated from Sail](../../third-party/sail-riscv-lean/). Review these
choices.

1. **Processor.** The [selected modules and settings](../../third-party/sail-riscv-lean/sail-import/PROVENANCE.toml)
   give RV64IMAC with Zca (compressed instructions), Zicsr (control registers) and
   Zbc, machine mode only, no memory protection, no virtual memory and no floating
   point. Among other conditions, [`StepInvariant`](../BinaryJoltQed/Hart/Step.lean)
   requires machine mode, no enabled or delegated interrupts and no expected landing
   pad, that is, no pending control-flow-integrity check. `StepInvariant` is a field
   of `Represents`, which item 2 shows is proved for every admitted instance.
2. **Initial state.** `Spec.Epoch1.initial`
   ([`Spec/Defs/Relation/PublicRun.lean`](../BinaryJoltQed/Spec/Defs/Relation/PublicRun.lean))
   sets the entry PC and zero registers, uses an empty advice tape and loads the
   admitted initial memory. It disables HTIF, the host-target interface that Sail
   uses for console output and exit.
   * It is a direct construction, not Sail's own initialization. In the pinned model
     `sail_model_init` fails a Sail assertion because some modules were dropped
     ([PROVENANCE.toml](../../third-party/sail-riscv-lean/sail-import/PROVENANCE.toml)).
   * The relation requires that this state represent the Lean machine's initial
     state ([`Represents`](../BinaryJoltQed/Refinement/Relation.lean)). The Lean
     machine ([`Machine.lean`](../BinaryJoltQed/Machine.lean)) is this project's own
     RV64IM model. The program listing gives its `Instr` values, and `Represents`
     requires that the code bytes decode to each listed one. Among other
     conditions, this fixes `misa`, the register that records the enabled
     extensions. It also requires a clear MPRV status bit. With MPRV clear, data
     accesses use the current privilege.
   * `startAndCodeOfBase`
     ([`Piop/Ports/Proofs/Run/MachineStart.lean`](../BinaryJoltQed/Piop/Ports/Proofs/Run/MachineStart.lean))
     proves this for every admitted instance. The condition adds no assumption.
3. **Steps.** State `j` is the result of `j` calls of Sail's `try_step`
   ([`WholeRun.sailRun`](../BinaryJoltQed/Hart/Run.lean)). This is not Sail's
   emulator loop, which also polls the host interface. Each step must retire its
   instruction successfully.
4. **Instruction set.** Before the halt, each fetch must read a listed instruction at
   a four-byte-aligned PC, other than `ECALL` and the halt markers
   ([`AdmissibleSailRun`](../BinaryJoltQed/Machine/Run/Defs.lean)).
5. **Memory.** Each data access must lie in the admitted RAM window and be naturally
   aligned unless Zicclsm is enabled. Sail splits a misaligned access into bytes.
6. **Halt.** The last state must be at the declared final PC, which holds `EBREAK`
   for a panic or the success marker `jolt.success` otherwise. Only the instructions
   before the halt must retire. At the halt, every word that the statement's public
   I/O mask selects must equal the statement's value for it, including zero padding
   (`SailOutputsMatch`). Every step must keep each protected word.

Check the [model, compiler and runtime revisions](../../third-party/sail-riscv-lean/sail-import/PROVENANCE.toml)
and the [patches](../../third-party/sail-riscv-lean/sail-import/PATCHES.md).
[Full regeneration](sail/design.md) rebuilds the model from the pinned inputs and
compares it with the checked-in tree. It does not show that the settings match the
RISC-V specification. Compare [`Instr`](../BinaryJoltQed/Machine.lean) with the
[RISC-V ISA manual](https://docs.riscv.org/reference/home/). The relation reads the
listing's `Instr` values. They decide which steps need M or crossing records, and which
data accesses must stay in the RAM window.

## Checking the prime counts

[`PublishedPrimeCountBound`](../BinaryJoltQed/Piop/Integer/Defs/PrimePlan.lean)
assumes 60 lower bounds. For rank `r = 0,…,11` and choice `e = 2,…,6`, set
`U = 2^(128−(r+1))` and `L = eU/8`. The bound counts the primes in `[L, U)`. Both
endpoints are even and at least `2^114`, hence composite.

The published floors come from Bennett, Martin, O'Bryant and Rechnitzer,
[Explicit bounds for primes in arithmetic progressions, Theorem 1.2](https://arxiv.org/pdf/1802.00085#page=5).
Let `θ(x; 4, a)` be the sum of `ln p` over the primes `p ≤ x` with
`p ≡ a (mod 4)`. For `a = 1` and `a = 3` and `x ≥ 8 × 10^9`, the theorem gives
`|θ(x; 4, a) − x/2| < x/(160 ln x)`. Add the two classes to bound the sum of
`ln p` over all odd primes up to `x`. Subtract the upper estimate at `L` from the
lower estimate at `U`. This bounds the sum of `ln p` over the primes in `(L, U]`
from below. Each such prime contributes at most `ln U`. Dividing by `ln U`
therefore bounds their number from below:

`B = ((U − L) − (U/ln U + L/ln L)/80) / ln U`.

[`prime_count_lower`](../../scripts/binary_jolt_bitz_planner_vectors.py#L94-L97)
evaluates this expression.
[`interval_constants`](../../scripts/binary_jolt_bitz_planner_vectors.py#L114-L130)
truncates it and checks it against
[`prime_count_floor`](../../scripts/binary_jolt_bitz_prime.py#L31-L41), which brackets
each logarithm with exact fractions. From the repository root, compare the output
with `publishedPrimeCountFloor` and
`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::INTERVALS`.

```sh
python3 -B - <<'PY'
from scripts import binary_jolt_bitz_prime as primes
from scripts import binary_jolt_bitz_planner_vectors as planner
for row in planner.interval_constants(primes, 12)[1]:
    print([entry[0] for entry in row])
PY
```

Lean does not prove the analytic estimate. It proves that the fixed moduli are prime
(`prothPrimes_prime` in
[`Piop/Integer/Proofs/PrimePlan.lean`](../BinaryJoltQed/Piop/Integer/Proofs/PrimePlan.lean)).
It also proves smaller floors without any hypothesis
([`NumberTheory/PrimeIntervals.lean`](../BinaryJoltQed/NumberTheory/PrimeIntervals.lean)).

For a sampled prime, the error table adds `2^-128` for the chance that Rust's sampler
accepts a composite. Lean proves that bound for a Lean model of the sampler with uniform
raw draws (`drawPrime_composite_le` in
[`Piop/Integer/Proofs/Sampler.lean`](../BinaryJoltQed/Piop/Integer/Proofs/Sampler.lean)).
`primeSchedule_abort_le` in `PrimePlan.lean` bounds the model's abort probability by
0.2555. It assumes the prime-count hypothesis, uniform raw draws and a sampler work
allowance of at least 34,612 units (`PrimeScheduleAbortLe`). The interactive theorems run
this model of the sampler, and `binaryJolt_abortError_le` applies the abort bound to the
completeness error. `binaryJolt_abortError_le_of_primeCount` does the same without the allowance
premise. Lean proves that premise for every shape that has an admitted instance, and the
completeness error of a shape with no instance is zero. No theorem relates the model's uniform raw draws to Rust's transcript.

## Kernel and axiom audit

The [README](../README.md#check-it-yourself) gives the build and explains the axioms.

[CheckAxioms.lean](../CheckAxioms.lean) imports the [root module](../BinaryJoltQed.lean)
and checks every declaration of the library, tests included. For each one it
collects the axioms that the declaration depends on. It fails if any of them is not
standard. The one exception is `sorryAx` in the proofs listed in
[owed-proofs.txt](../owed-proofs.txt) and their dependents, and that list is empty.
It also rejects declarations that compiled code implements (`implemented_by`,
`extern`), except the constructor indices that Lean generates. Anonymous `example` proofs are not audited.
Run `python3 -B BinaryJoltQed/scripts/gen_index.py --check` from the repository root
to confirm that the root module imports every library module.

A release requires [`owed-proofs.txt`](../owed-proofs.txt) to list no declaration. It
also requires two counts to be equal: the Lean lines that contain `sorry`, other than
lines starting with `--`, and the `sorry` lines that `owed_proofs.py` locates in the
listed proofs. Together the two checks leave no such line. To check this yourself,
confirm that the list names no declaration. Then search the Lean sources for the word
`sorry`, ignoring lines whose first characters after any spaces are `--`, and expect no
match. The audit ([`CheckAxioms.lean`](../CheckAxioms.lean)) should also report zero owed
proofs and zero dependent declarations. The audit inspects named declarations only, so it
does not replace the search. For one
theorem, read its hypotheses and its `#print axioms` output
([README](../README.md#check-it-yourself)).

### Toolchain and dependencies

[lean-toolchain](../lean-toolchain) pins Lean 4.36.0. Each link points to the `rev`
field in [lake-manifest.json](../lake-manifest.json). Check the package URL as well
as the revision.

| Dependency | Used for |
| --- | --- |
| [Mathlib](../lake-manifest.json#L66) | Fields, polynomials and finite sums |
| [ArkLib](../lake-manifest.json#L38) | Oracle protocols, completeness and round-by-round knowledge soundness |
| [VCVio](../lake-manifest.json#L18) | Probabilities, oracle computations and SHA3-256 |
| [CompPoly](../lake-manifest.json#L28) | The binary field with 2¹²⁸ elements |
| [PolyFun](../lake-manifest.json#L8) | The representation of interactive protocols |
| [Sail](../lake-manifest.json#L56) | The runtime for the translated RISC-V model |

After a build populates `BinaryJoltQed/.lake/packages`, this script checks every Git
pin, transitive dependencies included. The build also trusts the toolchain and any
downloaded build cache. For an independent build, start from a fresh clone with no
`.lake` directory and skip `lake exe cache get`.

```sh
(
cd BinaryJoltQed
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    if p["type"] != "git":
        continue
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", ".lake/packages/" + p["name"], *args], text=True).strip()
    print(p["name"], p["url"], p["rev"])
    if (git("rev-parse", "HEAD") != p["rev"] or git("remote", "get-url", "origin") != p["url"]):
        raise SystemExit("Check the checkout of " + p["name"])
    if changes := git("status", "--porcelain"):
        print("Review local changes in", p["name"], changes, sep="\n")
PY
)
```

## Leftover epoch-5 modules

This tree no longer contains the epoch-5 headline proofs. The change deleted
`Piop/Composition/Proofs/Statements.lean`, `Piop/Composition/Configured/Statements.lean`
and `Piop/Composition/Configured/Proofs/Statements.lean`, and it removed the six
checked-program corollaries (`binaryJolt_complete_of_check`,
`binaryJolt_rbrKnowledgeSound_of_check` and `binaryJolt_pathError_le_of_check`, each for
the mask-3 and the configured statements) from `Spec/Program/Proofs/Check.lean`. That
module now relates the program check, the digests and admission only.

Some modules that describe epoch 5 remain, for example `Piop/Composition/Statements.lean`,
`Spec/Defs/Relation.lean` and `Spec/Full/Defs/Registration.lean`. Epoch-1 modules import
them for shared definitions and lemmas, such as `initialMemory` in
`Spec/Defs/Relation.lean`. `Piop/Composition/Statements.lean` still defines the mask-3
relation `HonestProverInput` and states the mask-3 propositions `BinaryJoltComplete`,
`BinaryJoltRbrKnowledgeSoundAt`, `BinaryJoltRbrKnowledgeSound` and `BinaryJoltPathErrorLe`.
No theorem in this tree proves these propositions, and the epoch-1 theorems do not assume
them. The epoch-1 statements use their own `Epoch1.HonestProverInput`. Start a review from the epoch-1 entry points named in the
[README](../README.md#theorems-and-proof-status). They also use helper modules whose
names carry no epoch.
