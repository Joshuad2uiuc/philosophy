"""Exercise the public reading path with and without a compiled Lean inventory."""
from itertools import groupby
import subprocess
import sys
import unittest
from uuid import UUID

from catalog import catalog_records, new_id, random_uuid7
from lean_index import definition_line
from proof_trace import ROOT, INVENTORY, declarations
from reader import describe, find

EXAMPLE = "Catalog/arguments/knowability/results/original-collapse.json"
ID = "01a2cf62-dda0-7077-8254-b3f4c0c9e313"


class ReaderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = catalog_records()

    def test_id_and_path_recover_roles_and_indirect_credit(self):
        text = describe(self.records, ID)
        self.assertEqual(text, describe(self.records, EXAMPLE))
        for item in ["Knowability.Reconstruction.collapse", "Proposed conclusion",
                     "indirect via Edi Pavlović", "Frederic B. Fitch", "p. 139"]:
            self.assertIn(item, text)
        with self.assertRaisesRegex(ValueError, "Unknown catalog"):
            describe(self.records, "../outside.json")

    def test_search_follows_reading_and_source_titles(self):
        hits = list(find(self.records, "PAVLOVIC knowability collapse", "result"))
        self.assertIn(ID, [row["id"] for row, _ in hits])
        self.assertTrue(all(row["kind"] == "result" for row, _ in hits))
        with self.assertRaisesRegex(ValueError, "Enter"):
            list(find(self.records, "  "))

    def test_backlinks_from_sources_and_readings(self):
        result, _ = self.records[ID]
        reading, _ = self.records[result["reading"]]
        self.assertIn(ID, describe(self.records, reading["id"]))
        for link in reading["sources"]:
            self.assertIn(reading["id"], describe(self.records, link["source"]))

    def test_shared_theorem_keeps_each_reading(self):
        name = "Philosophy.Arguments.Achilles.Comparison.any_positive"
        hits = find(self.records, name, "result")
        readings = {row["reading"] for row, _ in hits if row["declaration"] == name}
        self.assertGreater(len(readings), 1)

    def test_cli_rejects_invalid_limit(self):
        p = subprocess.run([sys.executable, ROOT / "Tools/catalog.py", "--find", "a", "--limit", "0"],
                           capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("positive", p.stderr)

    def test_uuid7_layout(self):
        # RFC 9562 Appendix A.6. Supply opposite high bits to test both masks.
        vector = random_uuid7(1645557742000, bytes.fromhex("fcc358c4dc0c0c07398f"))
        self.assertEqual(str(vector), "017f22e2-79b0-7cc3-98c4-dc0c0c07398f")
        self.assertEqual(UUID(str(new_id())).version, 7)

    @unittest.skipUnless(INVENTORY.is_file(), "Run Tools/Inventory.lean first")
    def test_all_catalog_targets_have_a_source_line(self):
        rows = declarations()
        targets = {r["declaration"] for r, _ in self.records.values() if r["kind"] == "result"}

        def owner(name):
            return rows[name]["module"]

        for module, names in groupby(sorted(targets, key=owner), key=owner):
            file = ROOT / (module.replace(".", "/") + ".lean")
            lines = file.read_text(encoding="utf-8").splitlines()
            for name in names:
                line = definition_line(module, name)
                self.assertIsNotNone(line, name)
                self.assertIn(name.split(".")[-1], lines[line - 1], f"{name} at {file}:{line}")
