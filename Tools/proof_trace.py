"""Follow references in compiled proofs, separately from bibliographic credit."""
import argparse
from collections import deque
import json
from pathlib import Path

from catalog import catalog_records
from lean_index import definition_line

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / ".lake" / "inventory.json"


def declarations():
    if not INVENTORY.is_file():
        raise ValueError("Run ./Tools/check.sh in this checkout to generate the inventory.")
    return {d["name"]: d for d in json.loads(INVENTORY.read_text())["declarations"]}


def resolve(rows, query):
    """Accept an exact name or a unique sequence of final name components."""
    if query in rows:
        return query
    matches = sorted(k for k in rows if k.endswith("." + query))
    if not matches:
        raise ValueError(f"Unknown declaration {query}")
    if len(matches) > 1:
        options = "\n  ".join(matches[:8])
        raise ValueError(f"{len(matches)} matches for {query}. Please qualify it further.\n  {options}")
    return matches[0]


def route(rows, start, target):
    """Return a shortest path of public body references. Ignore mentions only in types."""
    queue = deque([start])
    parent = {start: None}
    while queue:
        name = queue.popleft()
        if name == target:
            path = []
            while name is not None:
                path.append(name)
                name = parent[name]
            return path[::-1]
        for ref in sorted(rows[name]["bodyUses"]):
            if ref in rows and ref not in parent:
                queue.append(ref)
                parent[ref] = name
    return []


def credit(records, name):
    for result, path in records.values():
        if result.get("declaration") != name:
            continue
        reading, file = records[result["reading"]]
        print(f"  {result['title']}  [{path}]")
        print(f"  Reading — {reading['title']}  [{file}]")
        for link in reading["sources"]:
            src, _ = records[link["source"]]
            via = f" via {records[link['via']][0]['title']}" if "via" in link else ""
            print(f"    {src['title']}{via} · {link['locator']}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name", help="Compiled declaration or unique dotted suffix")
    cli.add_argument("--to", help="Show one shortest path to this earlier declaration")
    cli.add_argument("--sources", action="store_true", help="Include catalog readings where linked")
    args = cli.parse_args()
    try:
        rows = declarations()
        start = resolve(rows, args.name)
        if args.to:
            target = resolve(rows, args.to)
            path = route(rows, start, target)
            if not path:
                cli.error(f"No body reference path from {start} to {target}")
        else:
            # The complete graph, including definitions, is used by --to.
            path = [start] + sorted(n for n in rows[start]["bodyUses"] if n in rows
                                    and rows[n]["kind"] == "theorem" and not rows[n]["generated"])
    except ValueError as err:
        cli.error(str(err))
    records = catalog_records() if args.sources else {}
    print("Proof path" if args.to else "Declaration and immediate theorem references")
    for i, name in enumerate(path):
        print(("→ " if i else "  ") + name)
        module = rows[name]["module"]
        file = module.replace(".", "/") + ".lean"
        line = definition_line(module, name)
        print(f"  {file}:{line}" if line else f"  {file}")
        credit(records, name)


if __name__ == "__main__":
    main()
