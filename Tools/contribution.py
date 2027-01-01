"""Check the four sections in a PR body. Read plain data, never execute Markdown."""
import json
import os
from pathlib import Path
import re
import sys

SECTIONS = ("What changes?", "Evidence", "Sources and credit", "Impact")


def validate(body):
    text = re.sub(r"<!--.*?(?:-->|\Z)", "", body or "", flags=re.S)
    parts = re.split(r"^##[ \t]+(.+?)\s*$", text, flags=re.M)
    if tuple(parts[1::2]) != SECTIONS:
        raise ValueError("Use the four level-two headings in the pull request template, in order.")
    for name, answer in zip(SECTIONS, parts[2::2]):
        answer = answer.strip().casefold()
        if not any(c.isalnum() for c in answer) or answer in {"todo", "tbd", "n/a", "na"}:
            raise ValueError(f"Fill in '{name}'. Explain briefly if it does not apply.")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        body = Path(sys.argv[1]).read_text(encoding="utf-8")
    else:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
        body = event["pull_request"]["body"]
    try:
        validate(body)
    except ValueError as error:
        sys.exit(str(error))
    print("All four contribution sections are present.")
