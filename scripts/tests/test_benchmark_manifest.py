"""Tests for the contract-validated benchmark manifest (Part 6E)."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

BENCH = Path(__file__).resolve().parents[1] / "bench" / "contract_manifest.py"
sys.path.insert(0, str(BENCH.parent))

import contract_manifest


def row(**overrides):
    """A minimal valid row for the SHRINCS workload."""
    base = {
        "workload": "shrincs-aggregation",
        "trace_length": 1 << 22,
        "proving_time_ms": 100.0,
        "end_to_end_time_ms": 120.0,
        "peak_rss_mib": 6144.0,
        "proof_size_kib": 598.0,
        "verifier_time_ms": 11.0,
        "cycles_per_op": 2.0,
        "soundness_tier": "unique-decoding",
        "semantic_contract": "the aggregated SHRINCS root matches",
        "verified": True,
    }
    base.update(overrides)
    return base


class ManifestRules(unittest.TestCase):
    def test_a_valid_row_builds_and_hashes(self):
        manifest = contract_manifest.build_manifest(
            [row()], "m4-max", "cpu-avx2"
        )
        self.assertEqual(manifest["schema"], "binary-jolt-contract-bench/1")
        self.assertEqual(len(manifest["manifest_hash"]), 64)
        self.assertEqual(len(manifest["rows"]), 1)

    def test_every_contract_metric_is_required(self):
        for metric in contract_manifest.METRICS:
            missing = row()
            del missing[metric]
            with self.assertRaises(
                contract_manifest.ManifestError, msg=f"missing {metric}"
            ):
                contract_manifest.build_manifest([missing], "m", "cpu")

    def test_the_fixed_trace_lengths_are_enforced(self):
        with self.assertRaises(contract_manifest.ManifestError):
            contract_manifest.build_manifest(
                [row(trace_length=12345)], "m", "cpu"
            )

    def test_unknown_soundness_tiers_are_rejected(self):
        with self.assertRaises(contract_manifest.ManifestError):
            contract_manifest.build_manifest(
                [row(soundness_tier="conjectured")], "m", "cpu"
            )
        # Both guardrail-G2 tiers are accepted.
        for tier in ("unique-decoding", "proximity-gap-list"):
            manifest = contract_manifest.build_manifest(
                [row(soundness_tier=tier)], "m", "cpu"
            )
            self.assertEqual(manifest["rows"][0]["soundness_tier"], tier)

    def test_the_verification_flag_and_contract_are_required(self):
        with self.assertRaises(contract_manifest.ManifestError):
            contract_manifest.build_manifest(
                [row(verified=False)], "m", "cpu"
            )
        with self.assertRaises(contract_manifest.ManifestError):
            no_contract = row()
            del no_contract["semantic_contract"]
            contract_manifest.build_manifest([no_contract], "m", "cpu")

    def test_markdown_renders_every_row_and_the_tier(self):
        manifest = contract_manifest.build_manifest(
            [row(), row(workload="sha256-chain", soundness_tier="proximity-gap-list")],
            "m4-max",
            "cpu-avx2",
        )
        markdown = contract_manifest.render_markdown(manifest)
        self.assertIn("| shrincs-aggregation | 2^22 |", markdown)
        self.assertIn("| sha256-chain |", markdown)
        self.assertIn("unique-decoding", markdown)
        self.assertIn("proximity-gap-list", markdown)
        self.assertIn(manifest["manifest_hash"], markdown)

    def test_regression_bands_block_overshoots(self):
        before = contract_manifest.build_manifest([row()], "m", "cpu")
        after = contract_manifest.build_manifest(
            [row(proving_time_ms=150.0)], "m", "cpu"
        )
        violations = contract_manifest.compare(
            before, after, {"shrincs-aggregation": {"band": 1.2}}
        )
        self.assertEqual(len(violations), 1)
        self.assertEqual(violations[0]["metric"], "proving_time_ms")
        self.assertAlmostEqual(violations[0]["factor"], 1.5)
        # Within the band passes.
        after_ok = contract_manifest.build_manifest(
            [row(proving_time_ms=110.0)], "m", "cpu"
        )
        self.assertEqual(
            contract_manifest.compare(before, after_ok, {"shrincs-aggregation": {"band": 1.2}}),
            [],
        )

    def test_the_cli_round_trips_a_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows_path = Path(tmp) / "rows.json"
            out_path = Path(tmp) / "manifest.json"
            md_path = Path(tmp) / "manifest.md"
            rows_path.write_text(json.dumps([row()]), encoding="utf-8")
            subprocess.run(
                [
                    sys.executable,
                    str(BENCH),
                    str(rows_path),
                    "--machine",
                    "test-machine",
                    "--backend",
                    "cpu-avx2",
                    "--out",
                    str(out_path),
                    "--markdown-out",
                    str(md_path),
                ],
                check=True,
            )
            manifest = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(manifest["machine"], "test-machine")
            self.assertEqual(len(manifest["rows"]), 1)
            self.assertIn("# Contract benchmark manifest", md_path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
