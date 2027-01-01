"""Read the catalog without Lean, or validate it against the compiled inventory."""
import argparse
import json
import re
import secrets
import time
import uuid
from pathlib import Path
from uuid import UUID

from architecture import check_layout
from lean_index import definition_line
from reader import describe, find, summary

ROOT = Path(__file__).resolve().parents[1]
FIELDS = {
    "source": {"citation"},
    "reading": {"sources", "commitments"},
    "result": {"reading", "declaration"},
}
COMMON = {"id", "kind", "title"}


def unique_keys(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"repeated key {key}")
        obj[key] = value
    return obj


def require(ok, message):
    if not ok:
        raise ValueError(message)


def string(value):
    return isinstance(value, str) and bool(value.strip())


def check_records(rows):
    """Check the record structure and links without drawing conclusions about proofs."""
    by_id = {}
    for row in rows:
        require(isinstance(row, dict), "expected a record object")
        kind = row.get("kind")
        require(string(kind) and kind in FIELDS, f"unknown kind {kind}")
        require(set(row) == COMMON | FIELDS[kind], f"incorrect fields for {kind}")
        key = row["id"]
        require(string(key) and str(UUID(key)) == key and UUID(key).version == 7,
                f"expected canonical UUIDv7, got {key}")
        require(key not in by_id, f"duplicate id {key}")
        require(string(row["title"]), f"{key} needs a title")
        by_id[key] = row

    def link(key, kind):
        require(string(key) and by_id.get(key, {}).get("kind") == kind,
                f"unresolved {kind} reference {key}")

    for key, row in by_id.items():
        if row["kind"] == "source":
            require(string(row["citation"]), f"{key} needs a citation")
        elif row["kind"] == "reading":
            require(isinstance(row["sources"], list) and row["sources"], f"{key} needs sources")
            direct = set()
            intermediaries = set()
            for ref in row["sources"]:
                require(isinstance(ref, dict), f"{key} needs source link objects")
                fields = {"source", "locator", "role", "access"}
                if ref.get("access") == "indirect":
                    fields.add("via")
                require(set(ref) == fields and all(map(string, ref.values())),
                        f"{key} needs complete source links")
                link(ref["source"], "source")
                require(ref["access"] in ("direct", "indirect"), f"{key} needs access status")
                if ref["access"] == "direct":
                    direct.add(ref["source"])
                else:
                    require(ref["source"] != ref["via"], f"{key} cites itself as intermediary")
                    intermediaries.add(ref["via"])
            require(intermediaries <= direct, f"{key} needs direct links for {sorted(intermediaries - direct)}")
            require(isinstance(row["commitments"], list), f"{key} needs a commitments array")
            for claim in row["commitments"]:
                require(isinstance(claim, dict) and set(claim) == {"claim", "role"}
                        and all(map(string, claim.values())), f"{key} needs claim and role")
        else:
            link(row["reading"], "reading")
            require(string(row["declaration"]), f"{key} needs a declaration")
    return by_id


def validate(rows, declarations):
    by_id = check_records(rows)
    for key, row in by_id.items():
        if row["kind"] == "result":
            name = row["declaration"]
            require(declarations.get(name) == "theorem", f"{key} refers to an unknown theorem {name}")
    return len(by_id)


def eligible_declarations(inventory):
    return {r["name"]: r["kind"] for r in inventory["declarations"] if not r["generated"]}


def entries(root=ROOT):
    for path in sorted((root / "Catalog").rglob("*.json")):
        require(re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", path.stem), f"invalid slug {path}")
        try:
            row = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
        yield row, path.relative_to(root)


def catalog_records(root=ROOT):
    pairs = list(entries(root))
    check_records(row for row, _ in pairs)
    return {row["id"]: (row, path) for row, path in pairs}


def random_uuid7(milliseconds, random_bytes):
    """Random-tail layout from RFC 9562 section 5.7 for Python before 3.14."""
    data = bytearray(milliseconds.to_bytes(6, "big") + random_bytes)
    data[6] = 0x70 | (data[6] & 0x0f)
    data[8] = 0x80 | (data[8] & 0x3f)
    return UUID(bytes=bytes(data))


def new_id():
    if hasattr(uuid, "uuid7"):
        return uuid.uuid7()
    return random_uuid7(time.time_ns() // 1_000_000, secrets.token_bytes(10))


def premise_report(inventory, records):
    """Review the compiled snapshot. Flags ask questions and never reject a proof."""
    modules = {r["name"]: r["module"] for r in inventory["declarations"]
               if r["kind"] == "theorem" and not r["generated"]}
    data = inventory.get("premises", {})
    require(modules.keys() == data.keys(), "Rebuild the premise inventory with ./Tools/check.sh")
    cataloged = {r["declaration"] for r in records if r["kind"] == "result"}
    lines = ["Premise review from the last build. See Docs/Premises.md."]
    for name in sorted(data):
        entry = data[name]
        if not entry["repeated"] and not entry["absent"]:
            continue
        module = modules[name]
        line = definition_line(module, name)
        location = module.replace(".", "/") + ".lean" + (f":{line}" if line else "")
        group = "catalog" if name in cataloged else "supporting theorem"
        lines.append(f"\n{name} ({group})\n  {location}")
        for index in entry["repeated"]:
            lines.append(f"  premise {index} repeats the conclusion")
        for index in entry["absent"]:
            lines.append(f"  premise {index} is absent from the proof term")
    total = sum(d["hypotheses"] for d in data.values())
    with_premises = sum(d["hypotheses"] > 0 for d in data.values())
    lines.extend(["", f"{total} proof hypotheses across {with_premises} of {len(data)} public theorems.",
                  f"Excludes generated lemmas. {len(cataloged)} distinct theorems have catalog results."])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--new-id", action="store_true", help="Print a new UUIDv7")
    mode.add_argument("--find", metavar="WORDS", help="Match all words in the path or record")
    mode.add_argument("--show", metavar="ID_OR_PATH", help="Read a record and its links")
    mode.add_argument("--premises", action="store_true",
                      help="Review repeated or absent premises from the last compiled inventory")
    parser.add_argument("--kind", choices=FIELDS, help="Limit --find to one kind of record")
    parser.add_argument("--limit", type=int, help="Number of matches to print (default 12)")
    opts = parser.parse_args()
    if opts.find is None and (opts.kind or opts.limit is not None):
        parser.error("--kind and --limit require --find")
    if opts.limit is not None and opts.limit < 1:
        parser.error("--limit must be positive")
    if opts.new_id:
        print(new_id())
        return
    if opts.find is not None:
        matches = list(find(catalog_records(), opts.find, opts.kind))
        require(matches, "No matches. Try fewer words or a different record kind.")
        limit = opts.limit or 12
        for row, path in matches[:limit]:
            print(summary(row, path))
        if len(matches) > limit:
            print(f"Showing {limit} of {len(matches)} matches. Refine the query or raise --limit.")
        return
    if opts.show is not None:
        print(describe(catalog_records(), opts.show))
        return

    inventory_file = ROOT / ".lake/inventory.json"
    require(inventory_file.is_file(), "Run ./Tools/check.sh first, or use --find and --show without Lean.")
    inventory = json.loads(inventory_file.read_text(encoding="utf-8"))
    modules, tests = check_layout(inventory, ROOT)
    rows = [row for row, _ in entries()]
    count = validate(rows, eligible_declarations(inventory))
    if opts.premises:
        print(premise_report(inventory, rows))
        return
    print(f"Checked {modules} library module(s), {tests} test module(s) and {count} catalog records.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
