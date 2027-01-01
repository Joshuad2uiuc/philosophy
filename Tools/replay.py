"""Replay the project's public theorems from the compiled inventory."""
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    inventory = json.loads(Path(".lake/inventory.json").read_text())
    names = sorted(d["name"] for d in inventory["declarations"] if d["kind"] == "theorem")
    if not names:
        raise ValueError("no theorem roots")
    with tempfile.TemporaryDirectory() as directory:
        export = Path(directory) / "terms.ndjson"
        with export.open("wb") as stream:
            subprocess.run(["lake", "env", "leanexport", "Philosophy", "--", *names],
                           stdout=stream, check=True)
        identifiers = {0: ""}
        found = set()
        for line in export.read_text().splitlines():
            record = json.loads(line)
            if "in" in record:
                part = record.get("str") or record["num"]
                suffix = part.get("str", part.get("i"))
                identifiers[record["in"]] = f'{identifiers[part["pre"]]}.{suffix}'.lstrip(".")
            if "thm" in record:
                found.add(identifiers[record["thm"]["name"]])
        missing = set(names) - found
        if missing:
            raise ValueError(f"theorems missing from export: {sorted(missing)}")
        print(f"Replaying {len(names)} theorem roots including generated lemmas.", flush=True)
        for command in [["leanchecker-paranoid", "--from-export"], ["lean4lean", "--import"]]:
            subprocess.run(["lake", "env", *command, export], check=True)


if __name__ == "__main__":
    main()
