"""Theorem export partitioning and name coverage, including generated names."""
from io import StringIO
import json
import unittest

from proof_trace import INVENTORY
from replay import batches, check_roots, exports, replay_groups


def terms():
    return StringIO("".join(json.dumps(x) + "\n" for x in [
        {"in": 1, "str": {"pre": 0, "str": "A"}},
        {"in": 2, "str": {"pre": 1, "str": "φ"}},
        {"in": 3, "num": {"pre": 2, "i": 1}},
        {"thm": {"name": 2}},
        {"thm": {"name": 3}},
    ]))


class ReplayTests(unittest.TestCase):
    def test_private_roots_and_clients_have_separate_exports(self):
        data = {
            "modules": ["Philosophy", "Philosophy.Logic"],
            "tests": ["Tests.Check"],
            "declarations": [
                {"name": "P", "kind": "theorem"}, {"name": "Q", "kind": "definition"}],
            "extraTheorems": {"Philosophy.Logic": ["internal"], "Tests.Check": ["client"]},
        }
        self.assertEqual(list(exports(*replay_groups(data))), [
            (["Philosophy"], ["P"]), (["Philosophy"], ["internal"]),
            (["Tests.Check"], ["client"])])
        data["extraTheorems"]["Tests.Check"] = ["P"]
        with self.assertRaisesRegex(ValueError, "Repeated theorem root"):
            replay_groups(data)
        data["extraTheorems"] = {"Typo": ["extra"]}
        with self.assertRaisesRegex(ValueError, "Untracked theorem module"):
            replay_groups(data)

    @unittest.skipUnless(INVENTORY.is_file(), "Run Tools/Inventory.lean first")
    def test_compiled_helpers_and_contracts_do_not_enter_public_results(self):
        inventory = json.loads(INVENTORY.read_text())
        public, hidden, clients = replay_groups(inventory)
        self.assertTrue(hidden)
        self.assertTrue(any(n.endswith(".ApiStability.recovery_total") and m == "Tests.ApiStability"
                            for n, m in clients.items()))
        self.assertTrue(set(public).isdisjoint(clients))
        self.assertTrue(set(public).isdisjoint(hidden))

    def test_no_empty_batches(self):
        self.assertEqual(list(batches([], limit=4)), [])
        self.assertEqual(list(batches(["long"], limit=4)), [["long"]])

    def test_utf8_and_terminators(self):
        self.assertEqual(list(batches(["A", "φ", "B", "C"], limit=5)),
                         [["A", "φ"], ["B", "C"]])

    def test_large_inventory(self):
        names = [f"Philosophy.Family{i}.proof" for i in range(100_000)]
        parts = list(batches(names))
        self.assertGreater(len(parts), 1)
        self.assertEqual([n for part in parts for n in part], names)
        for part in parts:
            self.assertLessEqual(sum(len(n.encode()) + 1 for n in part), 128 * 1024)

    def test_names_and_locations(self):
        check_roots(terms(), ["A.φ", "A.φ.1"])
        with self.assertRaisesRegex(ValueError, "missing from export"):
            check_roots(terms(), ["A.φ", "A.φ.2"])
        # An identifier alone is insufficient. It must also occur as a theorem.
        with self.assertRaisesRegex(ValueError, "missing from export"):
            check_roots(terms(), ["A"])


if __name__ == "__main__":
    unittest.main()
