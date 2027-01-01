"""A private import is a real dependency but cannot publish a result."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from architecture import check_imports, check_layout


class ImportTests(unittest.TestCase):
    def setUp(self):
        self.root = "Philosophy"
        self.core = "Philosophy.Logic.Rule"
        self.study = "Philosophy.Logic.Studies.Example"
        self.case = "Philosophy.Arguments.Case"
        self.graph = {
            self.root: {self.study: True, self.core: True},
            self.study: {self.case: True},
            self.case: {self.core: False},
            self.core: {},
            "Tests.Consumer": {self.core: True},
        }
        self.authored = {self.core, self.case}

    def test_study_can_apply_the_library_and_case_can_use_a_private_import(self):
        check_imports(self.graph, self.authored)

    def test_private_or_test_import_cannot_publish_a_theorem(self):
        self.graph[self.root].pop(self.core)
        with self.assertRaisesRegex(ValueError, "Missing public import.*Logic.Rule"):
            check_imports(self.graph, self.authored)
        self.graph[self.case][self.core] = True
        check_imports(self.graph, self.authored)

    def test_indirect_private_dependencies_count_for_layering(self):
        self.graph[self.case].clear()
        self.graph[self.core]["Philosophy.Helpers"] = False
        self.graph["Philosophy.Helpers"] = {self.case: False}
        with self.assertRaisesRegex(ValueError, "Logic.Rule depends on Philosophy.Arguments"):
            check_imports(self.graph, self.authored)

    def test_library_never_imports_its_tests(self):
        self.graph[self.case]["Tests.Consumer"] = False
        with self.assertRaisesRegex(ValueError, "depends on tests"):
            check_imports(self.graph, self.authored)

    def test_unregistered_and_stale_modules(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "Tests").mkdir()
            inventory = {"modules": ["Philosophy"], "tests": [], "declarations": [],
                         "imports": {"Philosophy": {}}}
            source = root / "Tests" / "Client.lean"
            source.touch()
            with self.assertRaisesRegex(ValueError, "Missing imports.*Tests.Client"):
                check_layout(inventory, root)
            inventory["tests"].append("Tests.Client")
            self.assertEqual(check_layout(inventory, root), (0, 1))
            source.unlink()
            with self.assertRaisesRegex(ValueError, "without source"):
                check_layout(inventory, root)
            (root / "Tests" / "bad-name.lean").touch()
            with self.assertRaisesRegex(ValueError, "UpperCamelCase"):
                check_layout(inventory, root)
