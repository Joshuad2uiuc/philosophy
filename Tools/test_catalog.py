"""Synthetic records only. No fixtures enter the public catalog."""
import json
import unittest
from catalog import eligible_declarations, unique_keys, validate


class CatalogTests(unittest.TestCase):
    def setUp(self):
        src, reading, result, extra = [f"00000000-0000-7000-8000-{i:012x}" for i in range(4)]
        self.rows = [
            dict(kind="source", id=src, title="One", citation="Source A"),
            dict(kind="source", id=extra, title="Two", citation="Source B"),
            dict(kind="reading", id=reading, title="Reading", commitments=[], sources=[
                dict(source=src, locator="§1", role="formulation", access="direct"),
                dict(source=extra, locator="§2", role="interpretation", access="indirect", via=src)]),
            dict(kind="result", id=result, title="Result", reading=reading, declaration="Fixture.ok")
        ]
        self.inventory = {"Fixture.ok": "theorem", "Fixture.data": "definition"}

    def test_many_sources_and_forward_links(self):
        self.assertEqual(validate(self.rows[::-1], self.inventory), 4)

    def test_bad_links_and_kinds(self):
        for field, bad in [("reading", "missing"), ("reading", self.rows[0]["id"]),
                           ("declaration", "missing"), ("declaration", "Fixture.data"),
                           ("id", "1"), ("id", self.rows[1]["id"])]:
            with self.subTest(field=field, bad=bad), self.assertRaises(ValueError):
                validate(self.rows[:-1] + [dict(self.rows[-1], **{field: bad})], self.inventory)

    def test_missing_source(self):
        with self.assertRaises(ValueError):
            validate(self.rows[1:], self.inventory)

    def test_indirect_source_requires_consulted_intermediary(self):
        direct, indirect = self.rows[2]["sources"]
        for via in (None, "missing", indirect["source"], direct["source"]):
            with self.subTest(via=via), self.assertRaises(ValueError):
                ref = dict(indirect)
                del ref["via"]
                if via is not None:
                    ref["via"] = via
                self.rows[2]["sources"] = [ref] if via == direct["source"] else [direct, ref]
                validate(self.rows, self.inventory)

    def test_generated_lemma_is_not_a_catalog_result(self):
        inventory = {"declarations": [
            dict(name="Fixture.ok", kind="theorem", generated=True)]}
        with self.assertRaises(ValueError):
            validate(self.rows, eligible_declarations(inventory))

    def test_duplicate_keys(self):
        with self.assertRaises(ValueError):
            json.loads('{"id":"a","id":"b"}', object_pairs_hook=unique_keys)


if __name__ == "__main__":
    unittest.main()
