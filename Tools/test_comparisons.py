"""Cross-check the three tables, their source records and actual reuse of proofs."""
from functools import lru_cache
from itertools import product
import json
import re
import subprocess
import unittest

from proof_trace import INVENTORY, ROOT, declarations, resolve, route

GUIDE = ROOT / "Docs" / "Comparisons.md"
PAIR = re.compile(r'<a id="([a-z-]+)"></a>')
PROOF = re.compile(r"\[`([^`]+)`\]\(([^)]+\.lean)#L(\d+)\)")
RECORD = re.compile(r"\[Record\]\(([^)]+)\)")
OBJECTIONS = ("gaunilo-understanding", "gaunilo-island", "kant-cancellation",
              "kant-determination", "hume-empty-alternative", "hume-separate-loss")
STAGES = ("bulgakov-bare-start", "bulgakov-add-relation", "bulgakov-limit")
TARGETS = ("anselm", "descartes", "leibniz", "scott", "restricted")
SYSTEMS = ("fichte", "hegel", "spinoza")
MONDAY = ("beauty-identity", "beauty-proxy", "beauty-fair")


@lru_cache(None)
def locations(module):
    index = ROOT / ".lake" / "build" / "lib" / "lean" / module.replace(".", "/")
    return json.loads(index.with_suffix(".ilean").read_text())["decls"]


@unittest.skipUnless(INVENTORY.exists(), "run Tools/check.sh for the compiled proofs")
class ComparisonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = declarations()

    def test_both_dimensions_are_complete_and_every_case_is_distinct(self):
        text = GUIDE.read_text(encoding="utf-8")
        expected = [f"{r}-{t}" for r, t in product(OBJECTIONS, TARGETS)]
        expected.extend(f"{r}-{t}" for r, t in product(STAGES, SYSTEMS))
        expected.extend(f"{r}-{t}" for r, t in product(MONDAY, ("elga", "lewis")))
        self.assertEqual(PAIR.findall(text), expected)
        table = "\n".join(x for x in text.splitlines() if x.startswith("| "))
        self.assertEqual(re.findall(r"\]\(#([a-z-]+)\)", table), expected)
        parts = PAIR.split(text)
        primary = set()
        for key, section in zip(parts[1::2], parts[2::2]):
            with self.subTest(cell=key):
                matches = PROOF.findall(section)
                self.assertTrue(matches)
                for name, path, line in matches:
                    row = self.rows[name]
                    module = row["module"]
                    self.assertEqual(row["kind"], "theorem")
                    self.assertFalse(row["generated"])
                    self.assertEqual(path, "../" + module.replace(".", "/") + ".lean")
                    self.assertEqual(int(line), locations(module)[name][4] + 1)
                (link,) = RECORD.findall(section)
                result = json.loads((GUIDE.parent / link).read_text(encoding="utf-8"))
                main = matches[0][0]
                self.assertEqual(result["declaration"], main)
                self.assertNotIn(main, primary)
                primary.add(main)
                author, target = key.split("-")[0], key.split("-")[-1]
                if author == "beauty":
                    family = "Beauty"
                    self.assertTrue(main.endswith(f".{target}_{key.split('-')[1]}"))
                elif author == "bulgakov":
                    family = f"Bulgakov.{target.title()}"
                else:
                    family = "Ontological." + ("Restricted" if target == "restricted"
                                               else author.title())
                    self.assertEqual(link.split("/")[-1], key + ".json")
                self.assertEqual(self.rows[main]["module"], "Philosophy.Critiques." + family)

    def test_catalog_coverage_for_these_studies(self):
        families = ("Philosophy.Agency.", "Philosophy.Critiques.",
                    "Philosophy.Epistemology.Knowledge.")
        proofs = {k for k, v in self.rows.items() if k.startswith(families)
                  and v["kind"] == "theorem" and not v["generated"]}
        entries = {json.loads(p.read_text(encoding="utf-8")).get("declaration")
                   for d in ("agency", "critiques", "epistemology/knowledge")
                   for p in (ROOT / "Catalog" / d).rglob("*.json")}
        self.assertTrue(proofs)
        self.assertEqual(proofs - entries, set())

    def test_handoffs_use_proof_bodies(self):
        for end, start in [
            ("Goldman.Barcelona.original", "Clark.rental"),
            ("Clark.rental", "Gettier.case_ii"),
            ("LeibnizBridge.common_bearer", "Fifth.common_bearer"),
            ("LeibnizBridge.common_bearer", "Leibniz.joint_possibility"),
            ("Histories.FixedInput.alternative_alarm", "behavior_dissociates"),
            ("Histories.FixedInput.alternative_alarm", "Machine.multiple_alarm"),
            ("List.determined", "determinism_iff_unique"),
            ("Expression.Extra.preserved_split", "List.figures"),
            ("Restricted.separate_loss", "Distinguishability.turning_ok"),
        ]:
            with self.subTest(proof=end, uses=start):
                self.assertTrue(route(self.rows, resolve(self.rows, end), resolve(self.rows, start)))

    def test_finite_study_export(self):
        output = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "--run", "Tools/StudyTables.lean"],
            cwd=ROOT, text=True, timeout=120)
        data = json.loads(output)
        inputs = set(product((False, True), repeat=4))
        for case in ("office", "letter"):
            values = data[case]
            self.assertEqual(len(values), len(inputs))
            self.assertEqual({tuple(v["inputs"]) for v in values}, inputs)
            for row in values:
                self.assertEqual(len(row["checks"]), 4)
                self.assertTrue(all(isinstance(v, bool) for v in row["checks"]))
                a, b, c, d = row["inputs"]
                goal = ([a or b, a and not b, a, a and c and d] if case == "office" else
                        [a or (c and d), c and d and not a, c and d, b and c and d])
                self.assertEqual(row["checks"], goal)
        paths = data["recorded"]
        self.assertEqual(len(paths), 6)
        self.assertIsNone(paths[0][4])
        for t in range(5):
            for h, p in enumerate(paths):
                self.assertEqual(len(p), 5)
                self.assertEqual(data["physical"][t][h], [h + 1])
                same = [i + 1 for i, q in enumerate(paths) if p[:t + 1] == q[:t + 1]]
                self.assertEqual(data["agential"][t][h], same)


if __name__ == "__main__":
    unittest.main()
