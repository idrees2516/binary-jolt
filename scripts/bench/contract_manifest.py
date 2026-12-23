#!/usr/bin/env python3
"""Contract-validated benchmark manifest (Part 6E, ePrint 2026/1729 style).

Every benchmark run emits a canonical JSON artifact linked to a hashed run
manifest, plus a Markdown rendering. Each row carries the six contract
metrics (proving time, end-to-end time including tracing and port queuing,
peak RSS, proof size, verifier time, cycles/op) on the fixed trace
lengths, the soundness-tier tag from the plan's guardrail G2, and the
workload's semantic contract (the declared public claim the agent's
verification flag attests to, e.g. a SHA-256 chain root or a
SHRINCS/SHA-256 signature-aggregation digest).

The manifest is the comparison point for the plan's ablation matrix: a
phase merge attaches its before/after manifests to the PR, and the
bench-contract test reads both and checks the stated regression bands.
"""

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path

# The fixed trace lengths the plan benchmarks on (guardrail 3).
TRACE_LENGTHS = [1 << 20, 1 << 22, 1 << 23, 1 << 24]

# The contract metrics every row must carry.
METRICS = [
    "proving_time_ms",
    "end_to_end_time_ms",
    "peak_rss_mib",
    "proof_size_kib",
    "verifier_time_ms",
    "cycles_per_op",
]

# The soundness tiers a row may claim (guardrail 2).
SOUNDNESS_TIERS = {
    "unique-decoding",
    "proximity-gap-list",
}

# The workloads the Phase-0 manifest knows; the SHRINCS row is the
# crypto-notes block-space workload (Part 7B).
WORKLOADS = {
    "fibonacci": "fibonacci steps",
    "sha256-chain": "SHA-256 compressions",
    "keccak-f1600": "Keccak-f1600 permutations",
    "sha256-merkle-path": "SHA-256 Merkle nodes",
    "erc20-transfer": "ERC-20 transfers (token logic)",
    "erc20-signed-merkle": "signed ERC-20 transfers with Merkle paths",
    "shrincs-aggregation": "SHRINCS/SHA-256 signature aggregations",
}


class ManifestError(ValueError):
    """A row or manifest violated the contract."""


def validate_row(row):
    """Checks one benchmark row against the contract."""
    for metric in METRICS:
        if metric not in row:
            raise ManifestError(f"row is missing the metric {metric}")
        value = row[metric]
        if not isinstance(value, (int, float)) or value < 0:
            raise ManifestError(f"metric {metric} must be a non-negative number")
    if row.get("trace_length") not in TRACE_LENGTHS:
        raise ManifestError(
            f"trace_length {row.get('trace_length')} is not one of the fixed lengths"
        )
    tier = row.get("soundness_tier")
    if tier not in SOUNDNESS_TIERS:
        raise ManifestError(f"soundness tier {tier!r} is not a known tier")
    if row.get("workload") not in WORKLOADS:
        raise ManifestError(f"workload {row.get('workload')!r} is unknown")
    if not row.get("semantic_contract"):
        raise ManifestError("a row needs its workload's semantic contract")
    if row.get("verified") is not True:
        raise ManifestError("a row needs the agent's verification flag, and only verified runs belong in a manifest")
    return row


def build_manifest(rows, machine, backend):
    """Builds the run manifest from validated rows.

    The manifest hash covers the rows, the machine profile, and the
    backend, so a compared pair of manifests refers to exactly the runs
    recorded.
    """
    checked = [validate_row(dict(row)) for row in rows]
    payload = json.dumps(
        {"machine": machine, "backend": backend, "rows": checked},
        sort_keys=True,
    ).encode()
    manifest_hash = hashlib.sha256(payload).hexdigest()
    return {
        "schema": "binary-jolt-contract-bench/1",
        "created": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "machine": machine,
        "backend": backend,
        "manifest_hash": manifest_hash,
        "rows": checked,
    }


def render_markdown(manifest):
    """Renders the manifest's rows as a Markdown table."""
    lines = [
        "# Contract benchmark manifest",
        "",
        f"- schema: `{manifest['schema']}`",
        f"- created: {manifest['created']}",
        f"- machine: {manifest['machine']}",
        f"- backend: {manifest['backend']}",
        f"- manifest hash: `{manifest['manifest_hash']}`",
        "",
        "| workload | trace | proving ms | end-to-end ms | peak RSS MiB | proof KiB | verifier ms | cycles/op | tier | verified |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---|---|",
    ]
    for row in manifest["rows"]:
        lines.append(
            "| {workload} | 2^{trace_log} | {proving_time_ms:.1f} |"
            " {end_to_end_time_ms:.1f} | {peak_rss_mib:.1f} |"
            " {proof_size_kib:.1f} | {verifier_time_ms:.1f} |"
            " {cycles_per_op:.1f} | {soundness_tier} | {verified} |".format(
                trace_log=row["trace_length"].bit_length() - 1,
                **{
                    key: row[key]
                    for key in (
                        "workload",
                        "proving_time_ms",
                        "end_to_end_time_ms",
                        "peak_rss_mib",
                        "proof_size_kib",
                        "verifier_time_ms",
                        "cycles_per_op",
                        "soundness_tier",
                        "verified",
                    )
                },
            )
        )
    return "\n".join(lines) + "\n"


def compare(before, after, bands):
    """Compares two manifests against the phase's regression bands.

    `bands` maps workload names to the maximum allowed factor of increase
    per metric. A metric that improves or stays within the band passes;
    the comparison returns the violations.
    """
    violations = []
    before_rows = {row["workload"]: row for row in before["rows"]}
    for row in after["rows"]:
        reference = before_rows.get(row["workload"])
        if reference is None or reference["trace_length"] != row["trace_length"]:
            continue
        band = bands.get(row["workload"], {}).get("band", 1.0)
        for metric in METRICS:
            if reference[metric] == 0:
                continue
            factor = row[metric] / reference[metric]
            if factor > band:
                violations.append(
                    {
                        "workload": row["workload"],
                        "metric": metric,
                        "before": reference[metric],
                        "after": row[metric],
                        "factor": round(factor, 3),
                        "band": band,
                    }
                )
    return violations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", help="path to a JSON list of benchmark rows")
    parser.add_argument(
        "--machine", default="unspecified", help="the machine profile"
    )
    parser.add_argument(
        "--backend", default="cpu-avx2", help="the proving backend lane"
    )
    parser.add_argument("--out", help="output JSON path (default stdout)")
    parser.add_argument("--markdown-out", help="optional Markdown output path")
    args = parser.parse_args()

    rows = json.loads(Path(args.rows).read_text(encoding="utf-8"))
    manifest = build_manifest(rows, args.machine, args.backend)
    rendered = json.dumps(manifest, indent=2, sort_keys=True)
    if args.out:
        Path(args.out).write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)
    if args.markdown_out:
        Path(args.markdown_out).write_text(
            render_markdown(manifest), encoding="utf-8"
        )


if __name__ == "__main__":
    main()
