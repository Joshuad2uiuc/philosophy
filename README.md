# Philosophy in Lean

[![Check library](https://github.com/Joshuad2uiuc/philosophy-in-lean/actions/workflows/check.yml/badge.svg)](https://github.com/Joshuad2uiuc/philosophy-in-lean/actions/workflows/check.yml)

A public Lean 4 library for studying what follows from philosophical commitments and how the answer changes across interpretations.

**Logical pluralism.** A contributor can work within a logic, compare rival logics, or question the rules of inference themselves. Share definitions and proofs where their assumptions agree. Make the differences visible where they diverge.

This first release provides formalization tools and tests. The historical argument catalog is empty.

## Start here

| I want to… | Start with |
| --- | --- |
| Separate shared commitments from local premises | [Context](Philosophy/Foundation/Context.lean) |
| See how reclassifying a premise changes a later inference | [Context tests](Tests/Context.lean) |
| Work without Foundation | [Independent semantics](Tests/Independent.lean) |
| Credit an earlier interpretation or link a result | [Catalog format](Catalog/README.md) |
| Add a module or review a contribution | [Contributor guide](CONTRIBUTING.md) |

## Build

Install [Lean via elan](https://lean-lang.org/install/), Git and Python 3.10 or newer. The toolchain file selects Lean 4.37.1. From a checkout, run

```sh
lake exe cache get Foundation.Logic.Semantics
lake build
./Tools/check.sh
```

The first command downloads selected Mathlib artifacts to speed up the first build. The check script builds the library and tests with warnings treated as errors, audits declarations, validates the catalog and replays exported theorem terms.

## What a proof establishes

A result is relative to its specified semantics and assumptions. The default context module separates two questions. Can the premises hold together? Does every model of them satisfy the conclusion? Its `Support` structure requires evidence for both.

A further proof may discharge one premise. An objection may instead exhibit a model in which the premises hold and the conclusion fails. Neither operation by itself establishes how faithfully the model represents a text.

[Foundation](https://github.com/FormalizedFormalLogic/Foundation) provides the default semantics interface and brings in [Mathlib](https://github.com/leanprover-community/mathlib4). Other modules can use different semantics. See [design and research precedents](Docs/Design.md).
