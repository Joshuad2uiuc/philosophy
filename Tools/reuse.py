"""Find possible reuse across numbered families and follow checked examples."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
import re

from proof_trace import ROOT, declarations

MATCHES = ROOT / ".lake/reuse.json"
REGISTER = ROOT / "Docs/Arguments.md"
GUIDE = ROOT / "Docs/FoundationRegister.md"
PREFIX = "Philosophy.Arguments."


def families(text):
    """Use the numbered register, excluding supplemental studies."""
    result = {}
    for line in text.splitlines():
        if not re.match(r"^\|\s*\d+\s*\|", line):
            continue
        number, guide, client = (part.strip() for part in line.split("|")[1:4])
        name = re.fullmatch(r"\[(\w+)\]\(\.\./Philosophy/Arguments/\1(?:/All)?\.lean\)", client)
        link = re.fullmatch(r"\[.+\]\(([^)]+)\)", guide)
        if not name or not link or name[1] in result or int(number) != len(result) + 1:
            raise ValueError(f"Check the family name, number and links in {line}")
        result[name[1]] = (int(number), link[1])
    if not result:
        raise ValueError("No numbered families in Docs/Arguments.md")
    return result


def owner(row, register):
    module = row["module"]
    if module.startswith(PREFIX):
        name = module[len(PREFIX):].split(".")[0]
        if name in register:
            return name
    return None


def cross_family(rows, register, groups):
    """Partition by defining module. A matching namespace is insufficient."""
    for group in groups:
        members = [n for n in group if not rows[n]["generated"] and owner(rows[n], register)]
        if len({owner(rows[n], register) for n in members}) >= 2:
            yield sorted(members)


def external_uses(rows, register):
    """Report actual body references across family boundaries, separately from matches."""
    uses = defaultdict(set)
    users = defaultdict(set)
    for row in rows.values():
        if row["generated"]:
            continue
        source = owner(row, register)
        for name in row["bodyUses"]:
            if name not in rows or rows[name]["generated"]:
                continue
            target = owner(rows[name], register)
            if source == target:
                continue
            if source:
                uses[source].add(name)
            if target:
                users[target].add(row["module"])
    return uses, users


@lru_cache(None)
def references(module):
    """Lean 4.37 indexes both defining spans and uses as alternating keys and values."""
    path = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".ilean")
    items = json.loads(path.read_text(encoding="utf-8"))["references"]
    return {key[2]: info for key, info in zip(items[::2], items[1::2]) if len(key) == 3 and key[0] == 0}


def evidence_links(rows, family, short, client):
    # An unqualified reconstruction name is a convenience for readers.
    prefix = PREFIX + family + "."
    candidates = [prefix + short, prefix + "Reconstruction." + short]
    matches = [n for n in candidates if n in rows and not rows[n]["generated"]]
    if len(matches) != 1 or owner(rows[matches[0]], {family}) != family:
        raise ValueError(f"Check the public name and defining module of {family}.{short}")
    name = matches[0]
    module = rows[name]["module"]
    definition = references(module).get(name, {}).get("definition")
    # A bare import or namespace opening supplies no enclosing declaration.
    usages = [span[0] for span in references(client).get(name, {}).get("usages", [])
              if len(span) > 4 and span[4]]
    if not definition or not usages:
        raise ValueError(f"Missing definition or use of {name} in {client}. Rebuild first.")

    def link(label, target, line):
        return f"[{label}](../{target.replace('.', '/')}.lean#L{line + 1})"

    return link(f"`{short}`", module, definition[0]), link(client.split(".")[-1], client, min(usages))


def refresh_links(text, rows, register):
    """Preserve the choice of examples and the prose. Refresh only their destinations."""
    seen = []
    result = []
    for line in text.splitlines():
        if re.match(r"^\|\s*\d+\s*\|", line):
            parts = [part.strip() for part in line.split("|", 5)]
            labels = [re.fullmatch(r"\[([^]]+)\]\(([^)]+)\)", part) for part in parts[2:5]]
            if len(parts) != 6 or not all(labels):
                raise ValueError(f"Check the register links in {line}")
            family, label = labels[0][1], labels[1][1]
            target = re.fullmatch(r"\.\./(Tests/(?:\w+/)*\w+)\.lean(?:#L\d+)?", labels[2][2])
            if not target or family not in register or not parts[5].strip(" |"):
                raise ValueError(f"Check the family and recommendation in {line}")
            number, guide = register[family]
            source, client = evidence_links(rows, family, label.strip("`"), target[1].replace("/", "."))
            line = f"| {number} | [{family}]({guide}) | {source} | {client} | {parts[5]}"
            seen.append(family)
        result.append(line)
    if seen != list(register):
        raise ValueError("List each family in Docs/Arguments.md exactly once and in order.")
    return "\n".join(result) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--family", help="registered Lean family, for example Chariot")
    mode.add_argument("--all", action="store_true", help="include all definition matches")
    mode.add_argument("--refresh-links", action="store_true", help="update the audited source and test links")
    args = parser.parse_args()
    register = families(REGISTER.read_text(encoding="utf-8"))
    if args.family and args.family not in register:
        parser.error(f"Unknown family {args.family}. See Docs/Arguments.md.")
    if args.refresh_links:
        original = GUIDE.read_text(encoding="utf-8")
        updated = refresh_links(original, declarations(), register)
        if updated != original:
            GUIDE.write_text(updated, encoding="utf-8")
        print(f"Checked source and test links for {len(register)} families.")
        return
    if not MATCHES.exists():
        parser.error("Run ./Tools/check.sh first to build the inventory and reuse groups.")
    rows = declarations()
    groups = sorted(cross_family(rows, register, json.loads(MATCHES.read_text(encoding="utf-8"))))
    uses, users = external_uses(rows, register)
    counts = Counter(r["kind"] for r in rows.values() if owner(r, register) and not r["generated"])
    print(f"{len(register)} families, {counts['definition']} definitions, {counts['theorem']} theorem statements")
    for kind in ("definition", "theorem"):
        hits = [g for g in groups if rows[g[0]]["kind"] == kind]
        covered = {owner(rows[n], register) for g in hits for n in g}
        print(f"{kind} matches across families: {len(hits)} groups, {sum(map(len, hits))} members, {len(covered)} families")
    print("Use outside declarations:", ", ".join(sorted(uses)) or "none")
    print("Used by outside library modules:", ", ".join(sorted(users)) or "none")
    if args.family:
        print("Uses:", ", ".join(sorted(uses[args.family])) or "none")
        print("Used by:", ", ".join(sorted(users[args.family])) or "none")
        number, _ = register[args.family]
        for line in GUIDE.read_text(encoding="utf-8").splitlines():
            if line.startswith(f"| {number} |"):
                print("Checked comparison:", line.split("|", 3)[-1].strip(" |"))
        groups = [g for g in groups if any(owner(rows[n], register) == args.family for n in g)]
        if not groups:
            print("No cross-family matches found by the structural search.")
    for group in groups:
        kind = rows[group[0]]["kind"]
        if args.all or args.family or kind == "theorem":
            print(kind, " · ".join(n.removeprefix(PREFIX) for n in group))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
