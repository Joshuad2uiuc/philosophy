# Catalog records

The catalog begins empty. It can describe work using Foundation or an independent semantics. A result points to a public Lean theorem. Each reading records how sources inform the interpretation.

Store one JSON object per file under this directory. Use a readable lower-case, hyphenated filename. Group related material by family when useful. Every record has `kind`, `title` and `id`. Use a lower-case, hyphenated UUIDv7 for the ID. Generate one with `python3 Tools/catalog.py --new-id` on Python 3.14+. IDs survive file moves. Give a substantively changed claim a new ID and document its relationship to the earlier claim.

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
