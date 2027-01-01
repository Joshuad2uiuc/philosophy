"""Read validated catalog links without a build or a network connection."""
from pathlib import Path
import unicodedata


def normalize(text):
    folded = unicodedata.normalize("NFKD", text.casefold())
    return "".join(c for c in folded if not unicodedata.combining(c))


def find(records, query, kind=None):
    words = normalize(query).split()
    if not words:
        raise ValueError("Enter a name, question or declaration to find.")
    for row, path in records.values():
        if kind and row["kind"] != kind:
            continue
        fields = [path.as_posix(), row["title"], row["id"]]
        if row["kind"] == "source":
            fields.append(row["citation"])
        else:
            reading = records[row["reading"]][0] if row["kind"] == "result" else row
            fields.extend([row.get("declaration", ""), reading["title"], reading["id"]])
            for item in reading["commitments"]:
                fields.extend([item["claim"], item["role"]])
            for link in reading["sources"]:
                fields.extend([records[link["source"]][0]["title"], link["source"],
                               link["role"], link["locator"]])
        text = normalize(" ".join(fields))
        if all(word in text for word in words):
            yield row, path


def summary(row, path):
    return f'{row["id"]}  {row["kind"]} · {row["title"]}\n  {path}'


def citation(row, path):
    # Some short titles already contain the entire citation.
    if row["citation"].startswith(row["title"]):
        return summary(dict(row, title=row["citation"]), path)
    return summary(row, path) + "\n" + row["citation"]


def describe(records, key):
    """Resolve only catalog IDs and paths. Never open a path supplied as a query."""
    if key not in records:
        path = Path(key)
        key = next((uid for uid, (_, p) in records.items() if p == path), key)
    if key not in records:
        raise ValueError(f"Unknown catalog ID or path {key}. Try --find.")
    row, path = records[key]
    if row["kind"] == "source":
        lines = [citation(row, path), "", "Readings citing this source"]
        for reading, file in records.values():
            if any(link["source"] == key for link in reading.get("sources", [])):
                lines.append(summary(reading, file))
        return "\n".join(lines)

    lines = [summary(row, path)]
    if row["kind"] == "result":
        lines.extend([row["declaration"], ""])
        row, path = records[row["reading"]]
        lines.append(summary(row, path))
    for item in row["commitments"]:
        lines.append(f'  {item["role"]} · {item["claim"]}')
    for link in row["sources"]:
        source, file = records[link["source"]]
        via = f' via {records[link["via"]][0]["title"]}' if "via" in link else ""
        lines.extend(["", citation(source, file),
                      f'  {link["access"]}{via} · {link["locator"]}', f'  {link["role"]}'])
    if key == row["id"]:
        lines.extend(["", "Results for this reading"])
        for result, file in records.values():
            if result.get("reading") == key:
                lines.extend([summary(result, file), result["declaration"]])
    return "\n".join(lines)
