# Catalog records

Start with the [argument register](../Docs/Arguments.md), the [logic studies](../Docs/Logic.md) or the [cross-module comparisons](../Docs/Connections.md). A result points to a public Lean theorem and one proposed reading. Each reading records how sources inform the interpretation. The same declaration may contribute to multiple readings.

[Argument families](arguments/) can share records from [sources](sources/). The [logic studies](logics/), [Sleeping Beauty papers](epistemology/sleeping-beauty/) and [connections](connections/) also have their own records. Identifiers resolve across the entire catalog. Open a reading for the assumptions, role and location of the source evidence. Use the [trace tool](../Docs/Connections.md#following-a-proof) to follow a declaration back to its sources and proofs.

The [knowledge](epistemology/knowledge/), [agency](agency/) and [critique](critiques/) records support the [paper comparisons](../Docs/Connections.md) and [objection tables](../Docs/Comparisons.md). A proof can use a source indirectly while still depending directly on another Lean proof.

## Search and follow the evidence

From the repository root, the following commands use only Python 3.10 or newer. No build or network access is needed.

```sh
python3 Tools/catalog.py --find "knowability collapse" --kind result
python3 Tools/catalog.py --find "Fitch" --kind source
python3 Tools/catalog.py --show Catalog/arguments/knowability/results/original-collapse.json
```

Search matches all the words, ignoring case and accents. It includes paths, titles, IDs, declarations, commitments and linked source titles. Use `--kind source`, `--kind reading` or `--kind result` to focus the search. Increase `--limit` to see more than twelve matches.

Use `--show` with the printed path or the ID. From a source you can find readings that cite it. From a reading you can find results, and from a result you can check how the reading credits each source. This is a way to navigate the records. The [full check](../Docs/GettingStarted.md#check-a-contribution) also verifies the referenced theorem names against Lean.

## Add a record

Store one JSON object per file under this directory. Use a readable lower-case, hyphenated filename. Group related material by family when useful. Every record has `kind`, `title` and `id`. Use a lower-case, hyphenated UUIDv7 for the ID. Generate one with `python3 Tools/catalog.py --new-id`. The command uses [Python’s UUIDv7 generator](https://docs.python.org/3/library/uuid.html#uuid.uuid7) when available and the [RFC 9562 random layout](https://www.rfc-editor.org/rfc/rfc9562.html#section-5.7) on earlier supported versions. Use IDs for identity. Their order within one millisecond carries no meaning. IDs survive file moves. Give a substantively changed claim a new ID and document its relationship to the earlier claim.

| Kind | Additional required fields |
| --- | --- |
| `source` | `citation` with bibliographic authorship, work, edition and a stable reference where available |
| `reading` | `sources`, a nonempty array of source links, and `commitments`, an array of claims with their roles |
| `result` | `reading`, the reading ID, and `declaration`, a fully qualified public Lean theorem name chosen by the formalizer |

Every source link has four common fields.

- `source` references a source ID.
- `locator` gives a passage, page, section or other precise location.
- `role` describes the contribution, such as formulation, interpretation, objection or translation. Credit independent precedents even when found later.
- `access` is `direct` or `indirect`. For indirect evidence add a fifth field, `via`, giving the ID of the source you actually consulted. Include that source as a direct link in the same reading. Record any further steps in the chain in the locator.

Each commitment has `claim` and `role` strings. Its role belongs to the reading. It might be a meaning postulate for one interpretation and a local premise for another.

The [validator](../Tools/catalog.py) checks the fields, identifiers, typed links and compiled theorem names. It excludes declarations Lean identifies as generated or as projections. A named theorem can still be the wrong theorem. Run `./Tools/check.sh` after changes. [Synthetic tests](../Tools/test_catalog.py) demonstrate the format. Textual fidelity, attribution and the match between a declared theorem and its intended meaning require review.
