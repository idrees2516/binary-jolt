#!/usr/bin/env python3
"""Check the committed Lean files under BinaryJoltQed/ for forbidden options.

1. No raised elaboration budget: `set_option maxHeartbeats`, `maxRecDepth`, `synthInstance.*` or
   `maxSynthPendingDepth`, at any value or scope.
2. No linter or diagnostic option: `set_option linter.*`, `weak.linter.*`, `pp.*`, `profiler*`,
   `trace.*` or `diagnostics`, and no `nolint` attribute.
3. Repository-wide options stay in `lakefile.toml`: no `set_option autoImplicit` or
   `relaxedAutoImplicit`.
4. The kernel checks every declaration: no `debug.skipKernelTC` and no unchecked kernel entry point.

Like ArkLib's text gate, the check is lexical: rules 1 to 3 also count a hit inside a comment, and
rule 4 counts hits in code only. The baseline `scripts/lean_option_baseline.txt` lists the hits
that predate the check, one `rule count path` line per file and rule. A file may not exceed its
line, and a line may not exceed the file's count, so the baseline only shrinks. `--update` rewrites
the baseline from the tree and refuses to raise or add a line.
"""

from __future__ import annotations

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = "BinaryJoltQed/"
BASELINE = Path("scripts/lean_option_baseline.txt")
HEADER = (
    "# Hits of `scripts/check_lean_options.py` that predate the check: `rule count path`.\n"
    "# Lower or delete a line when you remove a hit (`--update` does it). Never raise or add one.\n"
)
OPTION = r"set_option\s+(?:weak\.)?"
PATTERNS = {
    1: re.compile(OPTION + r"(?:maxHeartbeats|maxRecDepth|maxSynthPendingDepth|synthInstance\.)"),
    2: re.compile(OPTION + r"(?:linter\.|pp\.|profiler\b|trace\.|diagnostics\b)"
                  r"|(?:@\[|attribute\s*\[)[^\]]*\bnolint\b"),
    3: re.compile(OPTION + r"(?:autoImplicit|relaxedAutoImplicit)\b"),
    4: re.compile(r"\bskipKernelTC\b|\baddDeclWithoutChecking\b|\bdoCheck\s*:=\s*false\b"),
}
ADVICE = {
    1: "raised elaboration budget; make the proof cheaper instead (split it into lemmas, state "
       "the intermediate facts, narrow the simp set)",
    2: "linter or diagnostic option; fix what the linter reports instead, and keep diagnostics "
       "out of committed files",
    3: "file-level autoImplicit option; delete it, since lakefile.toml sets it for every file, "
       "and declare each variable with a binder",
    4: "kernel check skipped; let the kernel check the declaration",
}
CODE_ONLY = {4}
CHAR = re.compile(r"'(?:\\.|[^\\'\n])'")
Key = tuple[int, str]


def blank_comments(text: str) -> str:
    """`text` with comments and string literals replaced by spaces, newlines kept."""
    out, i, depth, n = list(text), 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if depth or two == "/-":
            step = 2 if two in ("/-", "-/") else 1
            depth += {"/-": 1, "-/": -1}.get(two, 0)
        elif two == "--":
            end = text.find("\n", i)
            step = (n if end < 0 else end) - i
        elif text[i] == "'" and (char := CHAR.match(text, i)):
            step = char.end() - i
        elif text[i] == '"':
            end = i + 1
            while end < n and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            step = end + 1 - i
        else:
            i += 1
            continue
        for j in range(i, min(i + step, n)):
            if out[j] != "\n":
                out[j] = " "
        i += step
    return "".join(out)


def hits(text: str) -> list[tuple[int, int]]:
    """Every `(rule, line)` hit in one file, in order."""
    code = blank_comments(text) if any(PATTERNS[rule].search(text) for rule in CODE_ONLY) else text
    found = []
    for rule, pattern in PATTERNS.items():
        source = code if rule in CODE_ONLY else text
        found += [(rule, source.count("\n", 0, match.start()) + 1)
                  for match in pattern.finditer(source)]
    return sorted(found)


def counts(files: dict[str, str]) -> Counter[Key]:
    return Counter((rule, path) for path, text in files.items() for rule, _ in hits(text))


def parse(text: str) -> tuple[Counter[Key], list[str]]:
    """The baseline counts and the problems with its format."""
    baseline, problems = Counter(), []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.split(" ", 2)
        if (len(parts) != 3 or not parts[0].isdigit() or int(parts[0]) not in PATTERNS
                or not parts[1].isdigit() or int(parts[1]) == 0):
            problems.append(f"{BASELINE}:{number}: expected `rule count path` with a positive "
                            f"count and a rule from 1 to {len(PATTERNS)}")
            continue
        key = (int(parts[0]), parts[2])
        if key in baseline:
            problems.append(f"{BASELINE}:{number}: second line for rule {key[0]} in {key[1]}")
        baseline[key] = int(parts[1])
    return baseline, problems


def render(baseline: Counter[Key]) -> str:
    return HEADER + "".join(f"{rule} {count} {path}\n"
                            for (rule, path), count in sorted(baseline.items()) if count)


def growth(files: dict[str, str], baseline: Counter[Key]) -> list[str]:
    """One message per hit in a file whose count is above its baseline line."""
    over = {key for key, count in counts(files).items() if count > baseline[key]}
    return [f"{path}:{line}: rule {rule}: {ADVICE[rule]} "
            f"(baseline allows {baseline[(rule, path)]} in this file)"
            for path, text in sorted(files.items()) for rule, line in hits(text)
            if (rule, path) in over]


def violations(files: dict[str, str], baseline_text: str) -> list[str]:
    """Every way `files` (path to contents) and the baseline text break the policy."""
    baseline, found = parse(baseline_text)
    actual = counts(files)
    found += growth(files, baseline)
    found += [f"{BASELINE}: rule {rule} {path}: baseline {count}, file has {actual[(rule, path)]}; "
              f"lower the line (run with --update)"
              for (rule, path), count in sorted(baseline.items()) if count > actual[(rule, path)]]
    if not found and baseline_text != render(baseline):
        found.append(f"{BASELINE}: not in the sorted form that --update writes; run with --update")
    return found


def update(files: dict[str, str], baseline_text: str) -> tuple[str | None, list[str]]:
    """The shrunk baseline text, or `None` and the reasons when a line would grow."""
    baseline, problems = parse(baseline_text)
    refused = problems + growth(files, baseline)
    return (None, refused) if refused else (render(counts(files)), [])


def tracked() -> tuple[Path, dict[str, str]]:
    root = Path(os.fsdecode(subprocess.run(
        ["git", "rev-parse", "--show-toplevel"], capture_output=True, check=True
    ).stdout.rstrip(b"\n")))
    paths = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", f"{ROOT}*.lean"], capture_output=True, check=True
    ).stdout.split(b"\0")
    return root, {os.fsdecode(path): (root / os.fsdecode(path)).read_text(encoding="utf-8")
                  for path in paths if path}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--update", action="store_true",
                        help="shrink the baseline to the tree; refuse to raise or add a line")
    args = parser.parse_args()
    root, files = tracked()
    path = root / BASELINE
    text = path.read_text(encoding="utf-8") if path.exists() else ""
    if args.update:
        new, refused = update(files, text)
        for message in refused:
            print(message)
        if new is None:
            print("Refused to update: the baseline may only shrink.")
            return 1
        path.write_text(new, encoding="utf-8")
        text = new
    found = violations(files, text)
    for message in found:
        print(message)
    if not found:
        baseline, _ = parse(text)
        totals = ", ".join(
            f"rule {rule}: {sum(c for (r, _), c in baseline.items() if r == rule)} hits in "
            f"{sum(1 for (r, _) in baseline if r == rule)} files" for rule in PATTERNS)
        print(f"Lean option check passed ({len(files)} files; baseline {totals}).")
    return int(bool(found))


if __name__ == "__main__":
    sys.exit(main())
