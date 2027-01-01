"""Check the SEP reading guide offline against the source tree and compiled Lean spans."""
from functools import lru_cache
import json
from pathlib import Path
import re
import unittest

from proof_trace import INVENTORY, ROOT, declarations, resolve, route

DOCS = ROOT / "Docs"
STUDIES = DOCS / "Logic"
CATALOG = ROOT / "Catalog" / "logics" / "studies"
PAGES = sorted(STUDIES.glob("*.md"))
LINK = re.compile(r"\]\(([^)]+)\)")
RECORD = re.compile(r"\[Record\]\(([^)]+)\)")
PROOF = re.compile(r"\[`([^`]+)`\]\(([^)]+\.lean)#L(\d+)\)")


def read(path):
    return path.read_text(encoding="utf-8")


@lru_cache(None)
def spans(module):
    # Lean 4.37 records the zero-based start of the name at offset 4.
    index = ROOT / ".lake" / "build" / "lib" / "lean" / module.replace(".", "/")
    return json.loads(read(index.with_suffix(".ilean")))["decls"]


class GuideTests(unittest.TestCase):
    def test_both_indexes_reach_every_study(self):
        by_topic = read(DOCS / "Logic.md") + read(DOCS / "LogicExamples.md")
        by_source = read(DOCS / "Stanford.md")
        articles = by_source.split("## Related entries")[0]
        slugs = re.findall(r"plato\.stanford\.edu/entries/([^/]+)/", articles)
        self.assertEqual(len(set(slugs)), 50)  # The dated Logic section of the SEP contents.
        self.assertEqual(len(slugs), len(set(slugs)))
        self.assertTrue(PAGES)
        for page in PAGES:
            with self.subTest(study=page.name):
                self.assertIn(f"(Logic/{page.name})", by_topic)
                self.assertIn(f"(Logic/{page.name})", by_source)
                reading = CATALOG / "readings" / (page.stem + ".json")
                self.assertTrue(reading.exists())
                self.assertIn(reading.relative_to(ROOT).as_posix(), read(page))

    def test_local_targets(self):
        for page in [*PAGES, DOCS / "Logic.md", DOCS / "Stanford.md", DOCS / "LogicExamples.md"]:
            for ref in LINK.findall(read(page)):
                if ref.startswith("https://"):
                    continue
                target, _, anchor = ref.partition("#")
                path = page.parent / target if target else page
                self.assertTrue(path.is_dir() if target.endswith("/") else path.is_file(),
                                f"{page.name} ⇒ {ref}")
                if path.suffix == ".md" and anchor:
                    titles = re.findall(r"^#+ (.*)$", read(path), re.MULTILINE)
                    self.assertIn(anchor, [t.lower().replace(" ", "-") for t in titles], ref)

    def test_every_question_has_a_proof_and_a_record(self):
        total = 0
        for page in PAGES:
            reading = json.loads(read(CATALOG / "readings" / (page.stem + ".json")))
            answers = read(page).split("\n## Scope\n")[0].split("\n## ")[1:]
            count = 0
            for answer in answers:
                if not answer.startswith("General result\n"):
                    count += 1
                for line in answer.splitlines():
                    record = RECORD.search(line)
                    if not record:
                        continue
                    proof = PROOF.search(line)
                    self.assertIsNotNone(proof, line)
                    name, file, _ = proof.groups()
                    source = (page.parent / file).resolve().relative_to(ROOT)
                    module = ".".join(source.with_suffix("").parts)
                    row = json.loads(read(page.parent / record[1]))
                    self.assertEqual(row["reading"], reading["id"], page)
                    self.assertEqual(row["declaration"], f"{module}.{name}", page)
                self.assertTrue(RECORD.search(answer), page)
            self.assertGreaterEqual(count, 2, page)
            total += count
        self.assertIn(f"**{total} worked questions**", read(DOCS / "Logic.md"))


@unittest.skipUnless(INVENTORY.is_file(), "Run Tools/Inventory.lean first")
class LeanGuideTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = declarations()

    def test_lean_links_point_to_the_named_theorems(self):
        for page in PAGES:
            for short, file, line in PROOF.findall(read(page)):
                source = (page.parent / file).resolve().relative_to(ROOT)
                module = ".".join(source.with_suffix("").parts)
                name = f"{module}.{short}"
                self.assertEqual(self.rows[name]["kind"], "theorem")
                self.assertFalse(self.rows[name]["generated"])
                self.assertEqual(spans(module)[name][4] + 1, int(line), f"{page.name} ⇒ {name}")

    def test_comparison_uses_all_three_policies(self):
        start = resolve(self.rows, "Repairs.Scans.before")
        for target in ("MinimalLP.classical_recovery", "Consistency.classical_recovery",
                       "WeakKleene.b3_iff"):
            with self.subTest(target=target):
                self.assertTrue(route(self.rows, start, resolve(self.rows, target)))


if __name__ == "__main__":
    unittest.main()
