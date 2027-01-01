"""Read source locations and references from Lean's compiled .ilean files."""
from functools import lru_cache
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=16)
def index(module):
    path = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".ilean")
    return json.loads(path.read_text(encoding="utf-8"))


def locations(module):
    return index(module)["decls"]


@lru_cache(maxsize=16)
def references(module):
    """Lean 4.37 records alternating keys and values for references."""
    items = index(module)["references"]
    return {key[2]: info for key, info in zip(items[::2], items[1::2]) if len(key) == 3 and key[0] == 0}


def definition_line(module, name):
    """Return a one-based line. Some definitions appear only in the reference table."""
    try:
        span = locations(module).get(name)
    except FileNotFoundError:
        return None
    if span:
        return span[4] + 1
    definition = references(module).get(name, {}).get("definition")
    return definition[0] + 1 if definition else None
