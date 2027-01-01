"""Validate the public catalog against Lean's compiled inventory (standard library only)."""
import argparse
import json
import re
from pathlib import Path
from uuid import UUID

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


def validate(rows, declarations):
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
            name = row["declaration"]
            require(string(name) and declarations.get(name) == "theorem",
                    f"{key} refers to an unknown theorem {name}")
    return len(by_id)


def eligible_declarations(inventory):
    return {r["name"]: r["kind"] for r in inventory["declarations"] if not r["generated"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--new-id", action="store_true")
    opts = parser.parse_args()
    if opts.new_id:
        import uuid
        if not hasattr(uuid, "uuid7"):
            parser.error("--new-id requires Python 3.14+")
        print(uuid.uuid7())
        return

    inventory = json.loads((ROOT / ".lake/inventory.json").read_text())
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in (ROOT / "Philosophy").rglob("*.lean")}
    missing = modules - set(inventory["modules"])
    require(not missing, f"missing from Philosophy.lean imports: {sorted(missing)}")
    tests = {".".join(p.relative_to(ROOT).with_suffix("").parts)
             for p in (ROOT / "Tests").rglob("*.lean")}
    missing = tests - set(inventory["tests"])
    require(not missing, f"missing test imports in Tools/Inventory.lean: {sorted(missing)}")
    declarations = eligible_declarations(inventory)
    rows = []
    for path in sorted((ROOT / "Catalog").rglob("*.json")):
        require(re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", path.stem), f"invalid slug {path}")
        try:
            rows.append(json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys))
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
    count = validate(rows, declarations)
    print(f"Checked {len(modules)} library module(s), {len(tests)} test module(s) and {count} catalog records.")


if __name__ == "__main__":
    main()
