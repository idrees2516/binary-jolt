"""Contracts for the minimal CUDA device-test archive builder and runner."""

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/binary-jolt-cuda-native.sh"

WORKSPACE_MANIFESTS = (
    "Cargo.toml",
    ".config/nextest.toml",
    "crates/binary-jolt-cuda/Cargo.toml",
    "crates/binary-jolt-recursion/Cargo.toml",
)


def write_executable(path: Path, body: str) -> None:
    path.write_text(textwrap.dedent(body).lstrip())
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def seed_workspace(root: Path) -> None:
    for rel in WORKSPACE_MANIFESTS:
        dest = root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if rel == ".config/nextest.toml":
            dest.write_text("[test-groups]\nbinary-jolt-heavy = { max-threads = 1 }\n")
        else:
            dest.write_text("[package]\nname = \"stub\"\n")


class NativeArchiveRunnerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.checkout = self.root / "checkout"
        (self.checkout / "scripts").mkdir(parents=True)
        seed_workspace(self.checkout)
        shutil.copy2(SCRIPT, self.checkout / "scripts/binary-jolt-cuda-native.sh")
        self.script = self.checkout / "scripts/binary-jolt-cuda-native.sh"

        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.cuda_home = self.root / "cuda"
        (self.cuda_home / "bin").mkdir(parents=True)
        self.log = self.root / "invocations.log"

        write_executable(
            self.bin / "uname",
            """
            #!/bin/sh
            if [ "${1:-}" = "-s" ]; then echo Linux; else echo x86_64; fi
            """,
        )
        write_executable(
            self.bin / "git",
            """
            #!/bin/sh
            echo deadbeefdeadbeefdeadbeefdeadbeefdeadbeef
            """,
        )
        write_executable(
            self.bin / "rustc",
            """
            #!/bin/sh
            printf 'rustc 1.88.0-nightly\\nhost: x86_64-unknown-linux-gnu\\n'
            """,
        )
        write_executable(
            self.cuda_home / "bin/nvcc",
            """
            #!/bin/sh
            printf 'nvcc: NVIDIA (R) Cuda compiler driver\\nCuda compilation tools, release 13.4, V13.4.0\\n'
            """,
        )
        write_executable(
            self.bin / "cargo",
            f"""
            #!/bin/sh
            printf 'cargo %s\\n' "$*" >> {self.log}
            archive=""
            while [ $# -gt 0 ]; do
                if [ "$1" = "--archive-file" ]; then
                    archive=$2
                    shift 2
                else
                    shift
                fi
            done
            [ -n "$archive" ] && printf 'fake-archive' > "$archive"
            """,
        )
        write_executable(
            self.bin / "nvidia-smi",
            """
            #!/bin/sh
            case "$*" in
                *"--query-gpu=uuid --format=csv,noheader"*) echo GPU-12345678-1234-1234-1234-1234567890ab ;;
                *) printf 'uuid, name, driver_version, compute_cap\\nGPU-12345678-1234-1234-1234-1234567890ab, RTX 5090, 575.00, 12.0\\n' ;;
            esac
            """,
        )

    def base_env(self, path_dirs, **extra):
        env = {
            "PATH": os.pathsep.join([str(d) for d in path_dirs] + ["/usr/bin", "/bin"]),
            "HOME": str(self.root),
        }
        env.update(extra)
        return env

    def seed_archive_dir(self, out: Path, commit: str = "deadbeef") -> None:
        out.mkdir(parents=True, exist_ok=True)
        (out / "cuda.tar.zst").write_text("fake-archive")
        seed_workspace(out / "workspace")
        (out / "manifest.json").write_text(
            json.dumps(
                {
                    "archive": "cuda.tar.zst",
                    "commit": commit,
                    "toolkit": "13.4",
                    "rustc": "1.88",
                }
            )
            + "\n"
        )

    # keep: (a) archive build ships CUDA + recursion lib targets, workspace manifests, and commit metadata
    def test_build_writes_single_archive_and_small_manifest(self):
        out = self.root / "kit"
        env = self.base_env([self.bin], CUDA_HOME=str(self.cuda_home))
        run = subprocess.run(
            ["bash", str(self.script), "build", str(out)],
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(
            sorted(p.name for p in out.iterdir()),
            ["cuda.tar.zst", "manifest.json", "workspace"],
        )
        for rel in WORKSPACE_MANIFESTS:
            self.assertTrue((out / "workspace" / rel).is_file(), rel)
        manifest = json.loads((out / "manifest.json").read_text())
        self.assertEqual(set(manifest), {"archive", "commit", "toolkit", "rustc"})
        self.assertEqual(manifest["archive"], "cuda.tar.zst")
        self.assertEqual(manifest["commit"], "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef")
        self.assertIn("release 13.4", manifest["toolkit"])
        self.assertIn("rustc 1.88.0-nightly", manifest["rustc"])
        cargo_log = self.log.read_text()
        self.assertIn("nextest archive", cargo_log)
        self.assertIn("-p binary-jolt-cuda -p binary-jolt-recursion --lib --test conformance --test bench", cargo_log)
        self.assertIn(
            "binary-jolt-cuda/cuda,binary-jolt-cuda/test-utils,"
            "binary-jolt-recursion/cuda,binary-jolt-recursion/test-utils",
            cargo_log,
        )

        # Refuses overwriting existing outputs or building inside the checkout.
        again = subprocess.run(
            ["bash", str(self.script), "build", str(out)],
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(again.returncode, 0)
        inside = subprocess.run(
            ["bash", str(self.script), "build", str(self.checkout / "kit")],
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(inside.returncode, 0)

    # keep: (a) standalone plain run remaps shipped workspace manifests, exports GITHUB_SHA, and isolates timing gates
    def test_run_plain_needs_no_compiler_git_or_python(self):
        out = self.root / "kit"
        self.seed_archive_dir(out, commit="0123456789abcdef")

        # Put only minimal runtime tools in a standalone bin dir (no cargo, rustc, nvcc, git, python3).
        run_bin = self.root / "run-bin"
        run_bin.mkdir()
        for tool in ("uname", "nvidia-smi"):
            shutil.copy2(self.bin / tool, run_bin / tool)
        for tool in ("bash", "cat", "chmod", "cp", "mkdir", "mktemp", "rm", "tr"):
            found = shutil.which(tool)
            self.assertIsNotNone(found, tool)
            os.symlink(found, run_bin / tool)
        captured_cfg = self.root / "plain-nextest.toml"
        write_executable(
            run_bin / "cargo-nextest",
            f"""
            #!/bin/sh
            args="$*"
            remap=""
            cfg=""
            while [ $# -gt 0 ]; do
                case "$1" in
                    --workspace-remap) remap=$2; shift 2 ;;
                    --config-file) cfg=$2; shift 2 ;;
                    *) shift ;;
                esac
            done
            for rel in Cargo.toml .config/nextest.toml crates/binary-jolt-cuda/Cargo.toml crates/binary-jolt-recursion/Cargo.toml; do
                [ -f "$remap/$rel" ] || {{ echo "missing remapped $rel" >&2; exit 2; }}
            done
            cp "$cfg" {captured_cfg}
            printf 'VISIBLE=%s SHA=%s SANITIZER=%s ARGS=%s\\n' "${{CUDA_VISIBLE_DEVICES:-}}" "${{GITHUB_SHA:-}}" "${{NATIVE_SANITIZER:-}}" "$args" >> {self.log}
            """,
        )

        # Copy the runner outside any git repo.
        standalone_script = self.root / "binary-jolt-cuda-native.sh"
        shutil.copy2(SCRIPT, standalone_script)
        env = {"PATH": str(run_bin), "HOME": str(self.root), "NATIVE_TEST_THREADS": "2"}
        run = subprocess.run(
            ["bash", str(standalone_script), "run", str(out), "--", "-E", "test(foo)"],
            cwd=self.root,
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        line = self.log.read_text().strip()
        self.assertIn("VISIBLE=GPU-12345678-1234-1234-1234-1234567890ab", line)
        self.assertIn("SHA=0123456789abcdef", line)
        self.assertIn("SANITIZER= ", line)
        self.assertIn(f"--archive-file {out.resolve()}/cuda.tar.zst", line)
        self.assertIn("--profile native-cuda", line)
        self.assertIn("--test-threads 2 -E test(foo)", line)

        cfg = captured_cfg.read_text()
        self.assertIn("package(binary-jolt-recursion) & test(=node::gpu::tests::gpu_node_matches_cpu)", cfg)
        self.assertIn('threads-required = "num-test-threads"', cfg)
        self.assertIn('test-group = "@global"', cfg)
        self.assertIn("backend::memory::image::tests::warm_memory_image_large", cfg)
        self.assertIn("keccak_gkr::resident::tests::device::resident_reference_large", cfg)
        self.assertIn("keccak_gkr::resident::tests::device::resident_dense_large", cfg)

    # keep: (a) sanitizer run wraps parity checks (including GPU node parity) and excludes timing gates
    def test_run_with_sanitizers_wraps_and_exports_tool(self):
        out = self.root / "kit"
        self.seed_archive_dir(out, commit="fedcba9876543210")

        wrapper_log = self.root / "wrapper.log"
        captured_cfg = self.root / "sanitizer-nextest.toml"
        write_executable(
            self.cuda_home / "bin/compute-sanitizer",
            f"""
            #!/bin/sh
            if [ "${{1:-}}" = "--version" ]; then
                echo "Compute Sanitizer 13.4"
                exit 0
            fi
            printf 'TOOL=%s ARGS=%s\\n' "${{NATIVE_SANITIZER:-}}" "$*" >> {wrapper_log}
            """,
        )
        write_executable(
            self.bin / "cargo-nextest",
            f"""
            #!/bin/sh
            cfg=""
            remap=""
            args="$*"
            while [ $# -gt 0 ]; do
                case "$1" in
                    --config-file) cfg=$2; shift 2 ;;
                    --workspace-remap) remap=$2; shift 2 ;;
                    *) shift ;;
                esac
            done
            [ -f "$remap/Cargo.toml" ] || {{ echo "missing remapped Cargo.toml" >&2; exit 2; }}
            cp "$cfg" {captured_cfg}
            printf 'RUN tool=%s sha=%s args=%s\\n' "${{NATIVE_SANITIZER:-}}" "${{GITHUB_SHA:-}}" "$args" >> {self.log}
            wrapper=$(sed -n 's/^command = \\["\\(.*\\)"\\]$/\\1/p' "$cfg")
            "$wrapper" /fake/test-bin --exact demo
            """,
        )

        env = self.base_env(
            [self.bin],
            CUDA_HOME=str(self.cuda_home),
            NATIVE_SANITIZERS="memcheck, racecheck",
            NATIVE_SANITIZER_THREADS="1",
        )
        run = subprocess.run(
            ["bash", str(self.script), "run", str(out)],
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        runs = self.log.read_text().splitlines()
        self.assertEqual(len(runs), 2)
        self.assertIn("tool=memcheck sha=fedcba9876543210", runs[0])
        self.assertIn("tool=racecheck sha=fedcba9876543210", runs[1])

        cfg = captured_cfg.read_text()
        self.assertIn("package(binary-jolt-recursion) & test(=node::gpu::tests::gpu_node_matches_cpu)", cfg)
        self.assertIn('filter = "not (package(binary-jolt-cuda) & (test(=backend::memory::image::tests::warm_memory_image_large)', cfg)
        self.assertIn('run-wrapper = "sanitizer"', cfg)

        wrapped = wrapper_log.read_text().splitlines()
        self.assertEqual(len(wrapped), 2)
        self.assertIn("TOOL=memcheck", wrapped[0])
        self.assertIn("--tool memcheck", wrapped[0])
        self.assertIn("--leak-check full", wrapped[0])
        self.assertIn("TOOL=racecheck", wrapped[1])
        self.assertIn("--tool racecheck", wrapped[1])
        self.assertNotIn("--leak-check", wrapped[1])

    def test_run_rejects_unknown_sanitizer_and_missing_inputs(self):
        out = self.root / "kit"
        self.seed_archive_dir(out)
        env = self.base_env([self.bin], NATIVE_SANITIZERS="bogus")
        bad_tool = subprocess.run(
            ["bash", str(self.script), "run", str(out)],
            env=env,
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(bad_tool.returncode, 0)
        self.assertIn("unknown Compute Sanitizer tool: bogus", bad_tool.stderr)

        (out / "manifest.json").write_text("{}\n")
        no_commit = subprocess.run(
            ["bash", str(self.script), "run", str(out)],
            env=self.base_env([self.bin]),
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(no_commit.returncode, 0)
        self.assertIn("missing a non-empty commit field", no_commit.stderr)

        (out / "workspace/Cargo.toml").unlink()
        no_workspace = subprocess.run(
            ["bash", str(self.script), "run", str(out)],
            env=self.base_env([self.bin]),
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(no_workspace.returncode, 0)
        self.assertIn("missing workspace manifest", no_workspace.stderr)

        empty = self.root / "empty"
        empty.mkdir()
        missing = subprocess.run(
            ["bash", str(self.script), "run", str(empty)],
            env=self.base_env([self.bin]),
            text=True,
            capture_output=True,
        )
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("missing archive", missing.stderr)


if __name__ == "__main__":
    unittest.main()
