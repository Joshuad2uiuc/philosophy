# Philosophy

[![Check library](https://github.com/Joshuad2uiuc/philosophy/actions/workflows/check.yml/badge.svg)](https://github.com/Joshuad2uiuc/philosophy/actions/workflows/check.yml)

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
| Work with an agent | [Computational hermeneutics skill](skills/computational-hermeneutics/SKILL.md) |
| Understand what the checks can miss | [Adversarial review](Docs/Review.md) |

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

## Acknowledgments and influences

**David Fuenmayor and Christoph Benzmüller** provided the central inspiration for this project. Their paper [*A Computational-Hermeneutic Approach for Conceptual Explicitation*](https://arxiv.org/abs/1906.06582) describes how to move back and forth between a text and its formal reconstruction. When a proof succeeds too easily or a counterexample turns up, the next step may be to reconsider what a term means.

Their [discussion of Rudolf Carnap’s meaning postulates](https://arxiv.org/pdf/1906.06582#page=4) inspired the distinction between shared commitments and local premises in [Context](Philosophy/Foundation/Context.lean). The [LogiKEy framework](https://doi.org/10.1016/j.artint.2020.103348) of Christoph Benzmüller, Xavier Parent and Leendert van der Torre shaped the library’s commitment to logical pluralism.

- [Lean](https://lean-lang.org/) checks the proofs. [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies the default semantics interface and brings in [Mathlib](https://github.com/leanprover-community/mathlib4).
- [OpenAI Mathematics](https://github.com/openai/math/tree/main/lean), [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) and [Anthropic’s Golden Library research](https://www.anthropic.com/research/tools-for-a-golden-library) informed how the project distinguishes proof checking from review of a statement against its sources.
- [PhilPapers](https://philpapers.org/help/categorization.html) and the [Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/contents.html) inspired multiple ways to find related work. [The Stacks Project](https://stacks.math.columbia.edu/tags) inspired the use of permanent identifiers that survive file moves.

See the [design notes](Docs/Design.md) for implementation details and the [catalog guide](Catalog/README.md) for crediting individual interpretations and formalizations.

## License

Philosophy is licensed under the [Apache License, Version 2.0](LICENSE).
