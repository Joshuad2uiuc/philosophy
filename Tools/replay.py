"""Replay the project's public theorems from the compiled inventory."""
import json
import os
from pathlib import Path
import subprocess
import tempfile


def batches(names, limit=128 * 1024):
    """Leave room for the environment, argument pointers and Lake's command line."""
    chunk, used = [], 0
    for name in names:
        size = len(os.fsencode(name)) + 1
        if chunk and used + size > limit:
            yield chunk
            chunk, used = [], 0
        chunk.append(name)
        used += size
    if chunk:
        yield chunk


def check_roots(stream, names):
    identifiers = {0: ""}
    missing = set(names)
    for line in stream:
        record = json.loads(line)
        if "in" in record:
            part = record.get("str") or record["num"]
            suffix = part.get("str", part.get("i"))
            identifiers[record["in"]] = f'{identifiers[part["pre"]]}.{suffix}'.lstrip(".")
        if "thm" in record:
            missing.discard(identifiers[record["thm"]["name"]])
    if missing:
        raise ValueError(f"theorems missing from export: {sorted(missing)}")


def main():
    inventory = json.loads(Path(".lake/inventory.json").read_text())
    names = sorted(d["name"] for d in inventory["declarations"] if d["kind"] == "theorem")
    if not names:
        raise ValueError("no theorem roots")
    print(f"Replaying {len(names)} theorem roots including generated lemmas.", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        export = Path(directory) / "terms.ndjson"
        checked = 0
        for batch in batches(names):
            with export.open("wb") as stream:
                subprocess.run(["lake", "env", "leanexport", "Philosophy", "--", *batch],
                               stdout=stream, check=True)
            with export.open(encoding="utf-8") as stream:
                check_roots(stream, batch)
            for command in [["leanchecker-paranoid", "--from-export"], ["lean4lean", "--import"]]:
                subprocess.run(["lake", "env", *command, export], check=True)
            checked += len(batch)
            print(f"Replayed {checked} of {len(names)} roots.", flush=True)


if __name__ == "__main__":
    main()
