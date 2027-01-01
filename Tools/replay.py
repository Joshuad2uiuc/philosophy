"""Replay every named library and test theorem from the compiled inventory."""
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


def replay_groups(inventory):
    public = sorted(d["name"] for d in inventory["declarations"] if d["kind"] == "theorem")
    if not public:
        raise ValueError("no public theorem roots")
    library, tests = set(inventory["modules"]), set(inventory["tests"])
    hidden, clients = [], {}
    seen = set(public)
    for module, names in inventory["extraTheorems"].items():
        if module not in library and module not in tests:
            raise ValueError(f"Untracked theorem module {module}")
        for name in names:
            if name in seen:
                raise ValueError(f"Repeated theorem root {name}")
            seen.add(name)
            if module in tests:
                clients[name] = module
            else:
                hidden.append(name)
    return public, hidden, clients


def exports(public, hidden, clients):
    # Library exports must stand alone. For test roots load only their modules.
    for group in (public, hidden):
        for batch in batches(group):
            yield ["Philosophy"], batch
    for batch in batches(clients):
        yield sorted({clients[name] for name in batch}), batch


def main():
    inventory = json.loads(Path(".lake/inventory.json").read_text())
    public, hidden, clients = replay_groups(inventory)
    total = len(public) + len(hidden) + len(clients)
    print(f"Replaying {total} theorem roots including generated lemmas. "
          f"{len(public)} public, {len(hidden)} private or internal, "
          f"{len(clients)} in tests.", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        export = Path(directory) / "terms.ndjson"
        checked = 0
        for modules, batch in exports(public, hidden, clients):
            with export.open("wb") as stream:
                subprocess.run(["lake", "env", "leanexport", *modules, "--", *batch],
                               stdout=stream, check=True)
            with export.open(encoding="utf-8") as stream:
                check_roots(stream, batch)
            for command in [["leanchecker-paranoid", "--from-export"], ["lean4lean", "--import"]]:
                subprocess.run(["lake", "env", *command, export], check=True)
            checked += len(batch)
            print(f"Replayed {checked} of {total} roots.", flush=True)


if __name__ == "__main__":
    main()
