"""Offline checks for navigation, numbered families and the introductory project."""
from functools import lru_cache
import json
import re
import unittest
from urllib.parse import unquote, urlsplit

from proof_trace import ROOT
from reuse import REGISTER, families

GUIDE = ROOT / "Docs" / "GettingStarted.md"
LINK = re.compile(r"\]\(([^)\s]+)\)")


@lru_cache(maxsize=128)
def read(path):
    return path.read_text(encoding="utf-8")


def headings(text):
    """GitHub-style anchors for the headings used in the reading guides."""
    anchors = set(re.findall(r'<a (?:id|name)="([^"]+)"', text))
    for title in re.findall(r"^#+ (.+)$", text, re.M):
        title = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", title)
        anchor = re.sub(r"[^\w\s-]", "", title.lower()).replace(" ", "-")
        unique, suffix = anchor, 0
        while unique in anchors:
            suffix += 1
            unique = f"{anchor}-{suffix}"
        anchors.add(unique)
    return anchors


def check_link(page, target):
    url = urlsplit(target)
    if url.scheme or url.netloc:
        return
    file = (page.parent / unquote(url.path)).resolve() if url.path else page
    if not file.is_relative_to(ROOT) or not file.exists():
        raise ValueError(f"Missing local target {target}")
    anchor = unquote(url.fragment)
    if not anchor:
        return
    if file.suffix == ".md":
        if anchor not in headings(read(file)):
            raise ValueError(f"Missing heading {target}")
    elif match := re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor):
        start = int(match[1])
        if not 1 <= start <= int(match[2] or start) <= len(read(file).splitlines()):
            raise ValueError(f"Invalid line range {target}")


class PublicGuideTests(unittest.TestCase):
    def test_local_guides(self):
        pages = list(ROOT.glob("*.md"))
        for folder in ("Catalog", "Docs", "skills", ".github"):
            pages.extend((ROOT / folder).rglob("*.md"))
        for page in sorted(pages):
            for target in LINK.findall(read(page)):
                try:
                    check_link(page, target)
                except ValueError as error:
                    self.fail(f"{page.relative_to(ROOT)}: {error}")

    def test_bad_paths_and_fragments_are_rejected(self):
        for target in ["absent.md", "Arguments.md#unknown",
                       "../Philosophy.lean#L0", "../Philosophy.lean#L3-L1"]:
            with self.subTest(target=target), self.assertRaises(ValueError):
                check_link(GUIDE, target)

    def test_numbered_register_counts_and_linked_proof_names(self):
        rows = [line for line in read(REGISTER).splitlines() if re.match(r"^\| \d+ ", line)]
        self.assertEqual(len(rows), len(families(read(REGISTER))))
        for row in rows:
            guide, _, readings, results = re.findall(r"\[([^\]]+)\]\(([^)]+)\)", row)
            for (count, url), kind in [(readings, "readings"), (results, "results")]:
                folder = (REGISTER.parent / url).resolve()
                self.assertEqual(folder.name, kind)
                self.assertEqual(len(list(folder.glob("*.json"))), int(count), url)
            page = (REGISTER.parent / guide[1]).resolve()
            for label, url in re.findall(r"\[`([^`]+)`\]\((results/[^)]+\.json)\)", read(page)):
                record = json.loads(read(page.parent / url))
                self.assertTrue(("." + record["declaration"]).endswith("." + label), url)

    def test_proof_links_point_to_the_named_declarations(self):
        for guide, example in [(GUIDE, "collapse"), (GUIDE.with_name("Premises.md"), "fixed_case")]:
            links = re.findall(r"\[[^\]]*`(\w+)[^\]]*`\]\(([^)]+\.lean)#L(\d+)\)", read(guide))
            self.assertIn(example, [name for name, _, _ in links])
            for name, path, number in links:
                line = read(guide.parent / path).splitlines()[int(number) - 1]
                self.assertRegex(line, rf"\b(?:theorem|def) {name}\b")

    def test_reader_project_matches_compiled_client(self):
        example, = re.findall(r"```lean\n(.*?)```", read(GUIDE), re.S)
        self.assertEqual(example, read(ROOT / "Tests" / "FirstSteps.lean"))
