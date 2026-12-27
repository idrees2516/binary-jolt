import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts.perf import scorecard


def block_capture(prove_ms, seal_ms, unaccounted_ms):
    chunk = {
        "kind": "chunk", "verified": True,
        "stage_ms": {"seal": seal_ms, "verify_receipt": 1},
    }
    summary = {
        "kind": "block_flat", "join_verified": True, "chunks": 1,
        "prove_ms": prove_ms, "unaccounted_ms": unaccounted_ms,
        "elapsed_seconds": prove_ms / 1000,
    }
    return scorecard.RunCapture(json.dumps(chunk) + "\n" + json.dumps(summary), "", 0, prove_ms, 0)


class ScorecardTests(unittest.TestCase):
    # keep: (b) Full blocks used chunk seal time for the prove headlines.
    def test_eth_headlines_use_block_duration(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("jeth.elf", "input.bin", "expected.bin"):
                (root / name).touch()
            case = {
                "block": scorecard.ETH_LIGHT_BLOCK,
                "input": {"path": str(root / "input.bin")},
                "expected": {"path": str(root / "expected.bin")},
            }
            manifest = root / "inputs.json"
            manifest.write_text(json.dumps({"cases": [case]}))
            eth_scout = root / "eth-scout"
            eth_light_scout = root / "eth-light-scout"
            eth_scout.mkdir()
            eth_light_scout.mkdir()
            args = argparse.Namespace(
                eth_elf=root / "jeth.elf", eth_manifest=manifest, eth_light_dir=root,
                eth_scout_dir=eth_scout, eth_light_scout_dir=eth_light_scout,
                eth_blocks=str(case["block"]), eth_mode="flat", eth_log_t=26,
            )
            digest = hashlib.sha256(b"").hexdigest()
            for suite in ("eth", "eth-light"):
                captures = [block_capture(200, 70, 8), block_capture(100, 40, 5)]
                expected_scout = str((eth_light_scout if suite == "eth-light" else eth_scout).resolve())
                with self.subTest(suite=suite), patch.multiple(
                    scorecard, JETH_XBIGINT_SHA256=digest,
                    ETH_LIGHT_INPUT_SHA256=digest, ETH_LIGHT_EXPECTED_SHA256=digest,
                ), patch.object(scorecard, "run_capture", side_effect=captures) as mock_run:
                    entry, = scorecard.run_suite_eth(Path("prove_block"), args, [1, 12], suite=suite)
                    for call in mock_run.call_args_list:
                        cmd = call.args[0]
                        idx = cmd.index("--native-scout")
                        self.assertEqual(cmd[idx + 1], expected_scout)
                    self.assertEqual(entry["prove_1t_ms"], 200)
                    self.assertEqual(entry["prove_mt_ms"], 100)
                    self.assertEqual(entry["seal_1t_ms"], 70)
                    self.assertEqual(entry["seal_mt_ms"], 40)
                    self.assertEqual(entry["runs"]["1"]["unaccounted_ms"], 8)
                    self.assertEqual(entry["runs"]["12"]["unaccounted_ms"], 5)
