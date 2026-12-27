from collections import Counter
import unittest

from scripts.check_lean_options import hits, render, update, violations

PATH = "BinaryJoltQed/A.lean"


def baseline(count: int, rule: int = 1, path: str = PATH) -> str:
    return render(Counter({(rule, path): count}))


class LeanOptions(unittest.TestCase):
    # keep: (a) each forbidden form fires under its rule, and allowed options do not
    def test_rules(self):
        text = "\n".join([
            "set_option maxHeartbeats 400000 in",
            "set_option synthInstance.maxHeartbeats 0",
            "set_option maxRecDepth 2000",
            "set_option linter.unusedVariables false",
            "set_option weak.linter.style.longLine false",
            "set_option pp.all true in",
            "set_option profiler true",
            "set_option trace.Meta.synthInstance true in",
            "set_option diagnostics true",
            "@[simp, nolint simpNF] theorem t : True := trivial",
            "set_option autoImplicit true",
            "set_option relaxedAutoImplicit false",
            "set_option debug.skipKernelTC true",
            "set_option exponentiation.threshold 320",
            "set_option hygiene false in",
        ])
        self.assertEqual(hits(text), [(1, 1), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7),
                                      (2, 8), (2, 9), (2, 10), (3, 11), (3, 12), (4, 13)])

    # keep: (a) rules 1 to 3 count comments, as ArkLib's text gate does; rule 4 counts code only
    def test_comments(self):
        text = ("-- set_option maxHeartbeats 0\n"
                "/- outer /- set_option linter.all false -/ -/\n"
                "/-- set_option autoImplicit true -/\n"
                "/- debug.skipKernelTC -/ -- addDeclWithoutChecking\n"
                "def s := \"skipKernelTC\"\n"
                "def c := '\"'\n"
                "def k := addDeclWithoutChecking\n")
        self.assertEqual(hits(text), [(1, 1), (2, 2), (3, 3), (4, 7)])

    # keep: (a) a file may match or undercut its line but not exceed it, and a line may not
    # exceed the file
    def test_baseline(self):
        files = {PATH: "set_option maxHeartbeats 1 in\nset_option maxHeartbeats 1 in\n"}
        self.assertEqual(violations(files, baseline(2)), [])
        above = violations(files, baseline(1))
        self.assertEqual([message.split(": rule")[0] for message in above],
                         [f"{PATH}:1", f"{PATH}:2"])
        self.assertIn("make the proof cheaper", above[0])
        self.assertIn("lower the line", violations(files, baseline(3))[0])
        missing = violations({**files, "BinaryJoltQed/B.lean": "-- set_option pp.all true\n"},
                             baseline(2))
        self.assertEqual(missing[0].split(": rule")[0], "BinaryJoltQed/B.lean:1")
        stale = violations({}, baseline(1, path="BinaryJoltQed/Gone.lean"))
        self.assertIn("file has 0", stale[0])

    # keep: (a) --update shrinks the baseline and refuses to raise or add a line
    def test_update(self):
        one = {PATH: "set_option maxHeartbeats 1 in\n"}
        self.assertEqual(update(one, baseline(2)), (baseline(1), []))
        self.assertEqual(update({}, baseline(2)), (render(Counter()), []))
        self.assertIsNone(update(one, render(Counter()))[0])
        two = {PATH: one[PATH] * 2}
        new, refused = update(two, baseline(1))
        self.assertIsNone(new)
        self.assertEqual(len(refused), 2)


if __name__ == "__main__":
    unittest.main()
