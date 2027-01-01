"""Check the compiled import graph, including private proof dependencies."""
import re


def within(module, prefix):
    return module == prefix or module.startswith(prefix + ".")


def shared(module):
    if within(module, "Philosophy.Logic.Studies"):
        return False
    return within(module, "Philosophy.Foundation") or within(module, "Philosophy.Logic")


def reachable(graph, start, *, exported=False):
    seen = set()
    pending = [start]
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        for dep, public in graph[module].items():
            if public or not exported:
                pending.append(dep)
    return seen


def check_imports(graph, authored):
    library = reachable(graph, "Philosophy")
    tests = sorted(m for m in library if within(m, "Tests"))
    if tests:
        raise ValueError(f"Library depends on tests: {tests}")

    # A private import lets a proof use a lemma without advertising its module.
    # An authored declaration in the public inventory needs a public route too.
    public = reachable(graph, "Philosophy", exported=True)
    hidden = authored - public
    if hidden:
        raise ValueError(f"Missing public import from Philosophy for {sorted(hidden)}")

    # Concrete logic studies can compare historical readings. Reusable semantics
    # must build independently of arguments, critiques and their comparisons.
    for module in sorted(filter(shared, library)):
        for dep in sorted(reachable(graph, module)):
            if any(within(dep, "Philosophy." + area)
                   for area in ("Arguments", "Critiques", "Connections")):
                raise ValueError(f"Shared module {module} depends on {dep}. Move the application downstream.")


def check_layout(inventory, root):
    """Compare the files on disk with the two import trees the Lean audit saw."""
    counts = []
    for directory, field, entry in [("Philosophy", "modules", "Philosophy.lean"),
                                    ("Tests", "tests", "Tools/Inventory.lean")]:
        files = {p.relative_to(root).with_suffix("").parts for p in (root / directory).rglob("*.lean")}
        for parts in sorted(files):
            if any(not re.fullmatch(r"[A-Z][A-Za-z0-9]*", part) for part in parts):
                raise ValueError(f"Use UpperCamelCase for {'/'.join(parts)}.lean")
        names = {".".join(parts) for parts in files}
        compiled = set(inventory[field])
        if directory == "Philosophy":
            compiled.remove("Philosophy")
        if names - compiled:
            raise ValueError(f"Missing imports in {entry}: {sorted(names - compiled)}")
        if compiled - names:
            raise ValueError(f"Compiled modules without source: {sorted(compiled - names)}")
        counts.append(len(names))
    authored = {r["module"] for r in inventory["declarations"] if not r["generated"]}
    check_imports(inventory["imports"], authored)
    return tuple(counts)
