"""Regression tests for the scope, claims and links in the reuse audit."""
import json
import unittest

from proof_trace import INVENTORY, ROOT, declarations
from reuse import (GUIDE, MATCHES, PREFIX, REGISTER, cross_family, external_uses,
                   families, owner, refresh_links)


def row(module, uses=(), generated=False):
    return {"module": module, "bodyUses": uses, "generated": generated}


class ScopeTests(unittest.TestCase):
    register = {"A", "B"}

    def test_numbered_register_including_aggregate_imports(self):
        first = "| 1 | [One](One.md) | [A](../Philosophy/Arguments/A/All.lean) |"
        second = "| 2 | [Two](Two.md) | [B](../Philosophy/Arguments/B.lean) |"
        self.assertEqual(families(first + "\n" + second), {"A": (1, "One.md"), "B": (2, "Two.md")})
        for bad in ("", second, first + "\n" + first, first.replace("/A/All", "/B/All"),
                    first + "\n" + second.replace("B", "A")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                families(bad)

    def test_group_requires_different_defining_families(self):
        rows = {"x": row(PREFIX + "A"), "B.y": row(PREFIX + "A.Readings"),
                "z": row(PREFIX + "B"), "g": row(PREFIX + "B", generated=True),
                "extra": row(PREFIX + "Supplement"), "test": row("Tests.A")}
        groups = [["B.y", "x"], ["x", "g", "extra"], ["x", "test"], ["z", "x", "extra", "g"]]
        self.assertEqual(list(cross_family(rows, self.register, groups)), [["x", "z"]])

    def test_matching_is_distinct_from_using(self):
        rows = {"x": row(PREFIX + "A", ["same", "lib", "unknown"]),
                "same": row(PREFIX + "A.Other"), "y": row(PREFIX + "B"),
                "lib": row("Philosophy.Logic"), "client": row("Philosophy.Connections", ["y"]),
                "gen": row(PREFIX + "B", ["x"], generated=True)}
        rows["x"]["typeUses"] = ["y"]
        self.assertEqual(list(cross_family(rows, self.register, [["x", "y"]])), [["x", "y"]])
        uses, users = external_uses(rows, self.register)
        self.assertEqual(uses, {"A": {"lib"}})
        self.assertEqual(users, {"B": {"Philosophy.Connections"}})


@unittest.skipUnless(INVENTORY.is_file(), "Build the library, tests and Lean inventory first")
class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = declarations()
        cls.register = families(REGISTER.read_text(encoding="utf-8"))
        cls.guide = GUIDE.read_text(encoding="utf-8")

    def test_one_compiled_client_per_registered_family(self):
        updated = refresh_links(self.guide, self.rows, self.register)
        self.assertTrue(self.guide == updated, "After rebuilding, run python3 Tools/reuse.py --refresh-links")
        clients = json.loads(INVENTORY.read_text(encoding="utf-8"))["tests"]
        for path in (ROOT / "Tests/Reuse").glob("*.lean"):
            self.assertIn("Tests.Reuse." + path.stem, clients)
        self.assertIn("Tests.Relational", clients)
        for _, guide in self.register.values():
            self.assertTrue((GUIDE.parent / guide).is_file(), guide)

    def test_stale_line_is_repaired_but_wrong_proof_is_rejected(self):
        stale = self.guide.replace("#L", "#L90", 1)
        self.assertNotEqual(stale, self.guide)
        self.assertEqual(refresh_links(stale, self.rows, self.register), self.guide)
        wrong = self.guide.replace("Tests/Reuse/Scott.lean", "Tests/Reuse/Questions.lean", 1)
        with self.assertRaisesRegex(ValueError, "Missing definition or use"):
            refresh_links(wrong, self.rows, self.register)
        with self.assertRaisesRegex(ValueError, "exactly once"):
            refresh_links(self.guide + self.guide, self.rows, self.register)

    @unittest.skipUnless(MATCHES.is_file(), "Run Tools/FindReuse.lean first")
    def test_search_reaches_wrapped_statements_and_definitions(self):
        groups = list(cross_family(self.rows, self.register, json.loads(MATCHES.read_text())))
        seen = [name for group in groups for name in group]
        self.assertEqual(len(seen), len(set(seen)))
        for group in groups:
            self.assertEqual(len({self.rows[n]["kind"] for n in group}), 1)
            self.assertGreaterEqual(len({owner(self.rows[n], self.register) for n in group}), 2)
        for left, right in [
            ("Chariot.Reconstruction.BasedOn", "ConsequenceArgument.Reconstruction.Levels.Descends"),
            ("Fission.Comparison.policy", "TwinEarth.Reconstruction.decoder_iff"),
            ("Existence.Reconstruction.t1", "Ontological.ScottKB.positive_possible"),
        ]:
            self.assertTrue(any({PREFIX + left, PREFIX + right} <= set(g) for g in groups), left)


if __name__ == "__main__":
    unittest.main()
