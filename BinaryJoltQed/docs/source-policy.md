# Source policy

This page lists the rules that every Lean file under `BinaryJoltQed/` follows, what to do instead
of each forbidden thing, and how to run each check. The rules follow those of the sibling libraries
[ArkLib](https://github.com/Verified-zkEVM/ArkLib), [VCVio](https://github.com/Verified-zkEVM/VCVio)
and [PolyFun](https://github.com/Verified-zkEVM/PolyFun), which this project imports. Commands run
from the repository root unless a step says otherwise.

## Options that a file may not set

A Lean file can change how Lean elaborates and reports on it with `set_option`. The project forbids
four groups of options, at any value and at any scope, including `set_option ... in`.

1. **No raised elaboration budget.** A file does not set `maxHeartbeats`, `maxRecDepth`,
   `maxSynthPendingDepth` or any `synthInstance.*` option. When a proof runs out of heartbeats or
   recursion depth, make it cheaper. Split it into lemmas, state the intermediate facts, narrow the
   `simp` set to the lemmas the step needs, and replace a large unfolding with a rewriting lemma.
   Every proof must also check quickly, so a cheaper proof is the goal in any case.
2. **No linter or diagnostic option.** A file does not set `linter.*`, `weak.linter.*`, `pp.*`,
   `profiler*`, `trace.*` or `diagnostics`, and no declaration carries a `nolint` attribute. When a
   linter warns, fix what it reports: rename or remove an unused variable, drop an unused `simp`
   argument, and so on. Use tracing and diagnostics while you work on a proof, and remove them
   before you commit.
3. **Repository-wide options stay in `lakefile.toml`.** A file does not set `autoImplicit` or
   `relaxedAutoImplicit`. The `[leanOptions]` table of `lakefile.toml` sets both to `false` for
   every file. Declare each variable with an explicit binder, such as `{n : ℕ}` or a `variable`
   line.
4. **The kernel checks every declaration.** No file sets `debug.skipKernelTC` or adds a
   declaration through an entry point that skips the kernel check, such as
   `addDeclWithoutChecking`.
5. **The build prints no warning.** A file you edit builds with no warning. The check below does not
   test this rule. Read the build output instead.

### The check and its baseline

`scripts/check_lean_options.py` scans every tracked `.lean` file under `BinaryJoltQed/` for rules 1
to 4 and counts the hits per file and rule. The check reads the text, not the syntax tree. For rules
1 to 3 it also counts a hit inside a comment, as ArkLib's text gate does, so do not quote a
forbidden option in a comment either. For rule 4 it counts hits in code only.

```bash
python3 -B scripts/check_lean_options.py
python3 -B -m unittest scripts.tests.test_check_lean_options
```

Some files had hits of rule 1 when the check was added. The baseline
`scripts/lean_option_baseline.txt` records them, one line per file and rule in the form
`rule count path`. The check fails in three cases:

* a file has more hits of a rule than its baseline line allows;
* a file has a hit but no baseline line for that rule;
* a baseline line is larger than the file's count, for example after you removed a hit.

The failure message names the file, the line, the rule and what to do instead. The baseline only
shrinks. When you remove a hit, run the check with `--update` to lower or delete the line, and
commit the baseline with your change. `--update` refuses to raise a line or to add one. Never edit
the baseline to make room for a new hit. The baseline is to become empty, and then the check
forbids every hit.

## Proofs and trust

* **No missing proof.** No file contains `sorry` or `admit`. A statement that is not proved yet
  stays a named `Prop` with a docstring that says it is unproved.
* **No new axiom.** No file declares an `axiom`. A declaration may depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
* **No trust in compiled code.** No file uses `native_decide` or `implemented_by`. Prove a
  decidable fact with `decide` on a small goal or with a lemma, and give an executable definition a
  proof of its behaviour instead of a compiled replacement.
* **No `@[deprecated]` aliases.** When you rename or remove a declaration, update every use in the
  same change.

The axiom audit `CheckAxioms.lean` checks the first three rules on every named declaration. It
fails on any axiom other than the three standard ones, including `sorryAx` (behind `sorry` and
`admit`) and the axiom that `native_decide` adds, and on any declaration that compiled code
implements. The [trust review](trust.md#kernel-and-axiom-audit) describes the audit. No script
checks for `@[deprecated]`, so review enforces that rule. To run the audit, build the library and
then run it from the `BinaryJoltQed/` folder:

```bash
lake build
lake lean CheckAxioms.lean
```

## File size and layout

A Lean file has at most 1,000 nonblank lines, or 2,000 under a `Tests/` folder. The generated root
module `BinaryJoltQed.lean` is the one exception. A folder holds at most two files whose names start
with the same CamelCase word. Move a larger group into a folder named by that word. Split a long
file along a real axis, such as configuration or variant family. These checks keep the generated
index and the layout current:

```bash
python3 -B BinaryJoltQed/scripts/gen_index.py --check
python3 -B scripts/check_lean_layout.py
```

The `BinaryJoltQed` CI workflow runs the option check, the layout check and their tests on every
pull request, and runs the build and the axiom audit when a Lean input changes.
