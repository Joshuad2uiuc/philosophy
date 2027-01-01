"""Keep the template and CI checker in sync."""
from pathlib import Path
import unittest

from contribution import SECTIONS, validate

TEMPLATE = (Path(__file__).resolve().parents[1] / ".github/pull_request_template.md").read_text()


class ContributionTests(unittest.TestCase):
    def setUp(self):
        self.filled = TEMPLATE
        for section in SECTIONS:
            heading = f"## {section}"
            self.filled = self.filled.replace(heading, heading + "\nA specific answer.")

    def test_completed_template(self):
        validate(self.filled.replace("\n", "\r\n"))

    def test_missing_or_unfilled(self):
        for body in [None, TEMPLATE, self.filled.replace("## Impact", "## Evidence"),
                     self.filled.split("## Evidence")[0],
                     self.filled.replace("A specific answer.", "TODO", 1),
                     self.filled.replace("A specific answer.", "<!-- hidden -->", 1)]:
            with self.subTest(body=body), self.assertRaises(ValueError):
                validate(body)


if __name__ == "__main__":
    unittest.main()
