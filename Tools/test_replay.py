"""Theorem export partitioning and name coverage, including generated names."""
from io import StringIO
import json
import unittest

from replay import batches, check_roots


def terms():
    return StringIO("".join(json.dumps(x) + "\n" for x in [
        {"in": 1, "str": {"pre": 0, "str": "A"}},
        {"in": 2, "str": {"pre": 1, "str": "φ"}},
        {"in": 3, "num": {"pre": 2, "i": 1}},
        {"thm": {"name": 2}},
        {"thm": {"name": 3}},
    ]))


class ReplayTests(unittest.TestCase):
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
