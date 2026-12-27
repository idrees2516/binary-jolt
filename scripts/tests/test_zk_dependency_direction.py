from pathlib import Path
import sys
import unittest

REPOSITORY = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPOSITORY / "scripts/ci"))

import check_zk_dependency_direction as direction  # noqa: E402

GUEST = "keccak-rv-verifier-guest"


def metadata(edges: dict[str, list[tuple[str, str | None]]]) -> dict:
    members = [*direction.ALLOWED, "binary-jolt-verifier"]
    packages = [{"id": name, "name": name, "source": None,
                 "manifest_path": f"/repo/crates/{name}/Cargo.toml"} for name in members]
    packages.append({"id": GUEST, "name": GUEST, "source": None,
                     "manifest_path": "/repo/crates/binary-jolt-keccak/rv-census/guest/Cargo.toml"})
    nodes = [{"id": package["id"], "deps": [{"pkg": target, "dep_kinds": [{"kind": kind}]}
                                            for target, kind in edges.get(package["id"], [])]}
             for package in packages]
    return {"workspace_root": "/repo", "workspace_members": members, "packages": packages,
            "resolve": {"nodes": nodes}}


class ZkDependencyDirectionTests(unittest.TestCase):
    # keep: (b) a local package outside the workspace members escaped the allowed-dependency rule.
    def test_excluded_local_package_is_a_project_crate(self) -> None:
        self.assertEqual(direction.violations(metadata({})), [])
        for crate, kind, label in (("binary-jolt-zk-prover", None, "normal"),
                                   ("binary-jolt-zk-verifier", "dev", "dev")):
            with self.subTest(crate=crate, kind=label):
                self.assertEqual(direction.violations(metadata({crate: [(GUEST, kind)]})), [
                    f"(b) {crate} -> {GUEST} [{label}]: not an allowed direct dependency of {crate}",
                ])


if __name__ == "__main__":
    unittest.main()
