# Philosophy

[![Check library](https://github.com/Joshuad2uiuc/philosophy/actions/workflows/check.yml/badge.svg)](https://github.com/Joshuad2uiuc/philosophy/actions/workflows/check.yml)

A public Lean 4 library for studying what follows from philosophical commitments and how the answer changes across interpretations.

**Logical pluralism.** A contributor can work within a logic, compare rival logics, or question the rules of inference themselves. Share definitions and proofs where their assumptions agree. Make the differences visible where they diverge.

**[Read your first proof](Docs/GettingStarted.md)** · **[Browse one hundred arguments](Docs/Arguments.md)** · **[Follow a proof across papers](Docs/Connections.md)** · **[Compare logics](Docs/Logic.md)**

## Start here

| I want to… | Start with |
| --- | --- |
| See why a premise matters | [Can a necessary claim be false here?](Docs/GettingStarted.md#use-philosophy-in-a-lean-project) |
| Read an argument without installing Lean | [Fitch’s paradox](Docs/GettingStarted.md#does-knowable-mean-known) · [Catalog lookup](Docs/GettingStarted.md#look-up-a-reading) |
| Compare interpretations | [Cogito](Docs/Cogito.md) · [Ontological arguments](Docs/Comparisons.md#ontological-arguments) |
| Reuse a result in my own project | [Lake setup](Docs/GettingStarted.md#use-philosophy-in-a-lean-project) · [Shared proofs](Docs/Foundations.md) |
| Correct a source or challenge a reading | [Report a correction](https://github.com/Joshuad2uiuc/philosophy/issues/new?template=correction.yml) · [Contribute](CONTRIBUTING.md) |

<details>
<summary>More examples, design notes and review guides</summary>

| I want to… | Start with |
| --- | --- |
| Start with the same two reports in four logics | [The parcel example](Docs/LogicExamples.md) |
| Check whether a premise already gives the conclusion | [The Cogito, the happiness of fish and other cases](Docs/Premises.md) |
| Find a system by its Stanford Encyclopedia entry | [Logic by SEP entry](Docs/Stanford.md) |
| Try six objections against five ontological readings | [Gaunilo, Kant and Hume](Docs/Comparisons.md#ontological-arguments) |
| Ask what a philosophical system can derive | [Bulgakov on Fichte, Hegel and Spinoza](Docs/Bulgakov.md) |
| Follow the Ford example across three papers | [Gettier, Clark and Goldman](Docs/Knowledge.md) |
| Ask when multiple realization yields alternatives | [Putnam, Fodor and List](Docs/Agency.md) |
| Supply a premise missing from another proof | [Leibniz and Descartes](Docs/Perfections.md) |
| Compare the proposed readings of Descartes | [Cogito](Docs/Cogito.md) |
| Inspect modal assumptions in the ontological argument | [Gödel and Scott](Docs/Ontological.md) |
| Follow an inference from one paper to another | [Sleeping Beauty](Docs/SleepingBeauty.md) |
| Allow gaps, contradictions or both | [LP, FDE and classical consequence](Docs/Bilateral.md) |
| Test whether a new premise can defeat a reason | [Hlobil and Brandom](Docs/Reasons.md) and [the wet match](Docs/Logic/match-nmms.md) |
| Reuse proofs across rival treatments of contradiction | [What a second scan can undo](Docs/Logic/repairs.md) |
| Find a boundary between two formalizations | [Transfers and counterexamples](Docs/Connections.md) |
| Revisit simpler models of the same arguments | [Boolean](Docs/Boolean.md) and [constructive](Docs/Persistence.md) tests |
| Separate shared commitments from local premises | [Context](Philosophy/Foundation/Context.lean) |
| See how reclassifying a premise changes a later inference | [Context tests](Tests/Context.lean) |
| Work without Foundation | [Independent semantics](Tests/Independent.lean) |
| Credit an earlier interpretation or link a result | [Catalog format](Catalog/README.md) |
| Reuse a modal proof across two readings | [Compiled example](Tests/Relational.lean) |
| Find reusable mathematics across all 100 families | [Scott proofs, information recovery and paths](Docs/Foundations.md) · [Checked examples by family](Docs/FoundationRegister.md) |
| Design a shared concept | [Library design](DESIGN.md) |
| Add a module or review a contribution | [Contributor guide](CONTRIBUTING.md) · [Review guide](Docs/Reviewing.md) |
| Work with an agent | [Computational hermeneutics skill](skills/computational-hermeneutics/SKILL.md) |
| Understand what the checks can miss | [Adversarial review](Docs/Review.md) |

</details>

## Build

Install [Lean via elan](https://lean-lang.org/install/), Git and Python 3.10 or newer. The toolchain file selects Lean 4.37.1. From a checkout, run

```sh
lake exe cache get Foundation.Logic.Semantics
./Tools/check.sh
```

The first command downloads selected Mathlib artifacts to speed up the first build. The check script builds the library and tests with warnings treated as errors, checks public imports, audits axioms and validates the catalog. Both the Lean kernel and Lean4Lean replay all named library and test theorems, including private helpers. [What the checks cover](Docs/Design.md#proof-replay).

For a smaller first build, run `lake build Tests.FirstSteps --wfail`. To trace a dependency after the full check, run

```sh
python3 Tools/proof_trace.py Pust.three_policies --to Elga.restriction --sources
```

## Repository structure

[`Docs/`](Docs/) explains the arguments in plain language. [`Catalog/`](Catalog/) records the sources, interpretations and results. [`Philosophy/`](Philosophy/) contains the Lean definitions and proofs.

| Path | What lives here |
| --- | --- |
| [`Philosophy.lean`](Philosophy.lean) | The public entry point for `import Philosophy`. |
| [`Philosophy/Logic/`](Philosophy/Logic/) and [`Philosophy/Foundation/`](Philosophy/Foundation/) | Shared logical definitions, semantics and tools for reasoning from assumptions. [`Logic/Studies/`](Philosophy/Logic/Studies/) explores particular systems. |
| [`Philosophy/Arguments/`](Philosophy/Arguments/) | Argument families. Most pair a module like [`Knowability.lean`](Philosophy/Arguments/Knowability.lean) with a [folder of the same name](Philosophy/Arguments/Knowability/) for reconstructions, readings and comparisons. |
| [`Philosophy/Epistemology/`](Philosophy/Epistemology/) and [`Philosophy/Agency/`](Philosophy/Agency/) | Studies grouped by subject, such as knowledge, justification and free will. |
| [`Philosophy/Critiques/`](Philosophy/Critiques/) and [`Philosophy/Connections/`](Philosophy/Connections/) | Objections to specific readings and proofs that connect results across studies. |
| [`Philosophy/Examples/`](Philosophy/Examples/) | Worked examples from the [guide to comparing logics](Docs/LogicExamples.md). |
| [`Tests/`](Tests/) | Examples, counterexamples and checks that published theorems still work for other modules. |
| [`Tools/`](Tools/) | Scripts for searching the catalog, tracing proofs and running the checks. |
| [`skills/`](skills/) | Instructions for agents working on formalizations and reviews. |

To trace [Fitch’s paradox](Docs/GettingStarted.md#does-knowable-mean-known) across these folders, open its [result record](Catalog/arguments/knowability/results/original-collapse.json). The `declaration` field names the [Lean theorem](Philosophy/Arguments/Knowability/Reconstruction.lean#L124). The `reading` ID points to the [assumptions and source passages](Catalog/arguments/knowability/readings/original.json).

## Acknowledgments and influences

**David Fuenmayor and Christoph Benzmüller** provided the central inspiration for this project. Their paper [*A Computational-Hermeneutic Approach for Conceptual Explicitation*](https://arxiv.org/abs/1906.06582) describes how to move back and forth between a text and its formal reconstruction. When a proof succeeds too easily or a counterexample turns up, the next step may be to reconsider what a term means.

Their [discussion of Rudolf Carnap’s meaning postulates](https://arxiv.org/pdf/1906.06582#page=4) inspired the distinction between shared commitments and local premises in [Context](Philosophy/Foundation/Context.lean). The [LogiKEy framework](https://doi.org/10.1016/j.artint.2020.103348) of Christoph Benzmüller, Xavier Parent and Leendert van der Torre shaped the library’s commitment to logical pluralism.

- [Lean](https://lean-lang.org/) checks the proofs. [Foundation](https://github.com/FormalizedFormalLogic/Foundation) supplies the default semantics interface and brings in [Mathlib](https://github.com/leanprover-community/mathlib4).
- [MathEconLib](https://github.com/matheconlib/matheconlib) inspired our [design principles](DESIGN.md#attribution), [review process and proposal forms](Docs/Reviewing.md#credit) and [Lean stability checks](Tests/ApiStability.lean). We thank Daniel Lyng, Scott Duke Kominers, Bo Cowgill, Ruiz Chen and the MathEconLib contributors.
- [OpenAI Mathematics](https://github.com/openai/math/tree/main/lean), [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) and [Anthropic’s Golden Library research](https://www.anthropic.com/research/tools-for-a-golden-library) informed how the project distinguishes proof checking from review of a statement against its sources.
- [PhilPapers](https://philpapers.org/help/categorization.html) and the [Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/contents.html) inspired multiple ways to find related work. [The Stacks Project](https://stacks.math.columbia.edu/tags) inspired the use of permanent identifiers that survive file moves.

See the [design notes](Docs/Design.md) for implementation details and the [catalog guide](Catalog/README.md) for crediting individual interpretations and formalizations.

The [reading guides](Docs/Arguments.md#scope-and-credit) describe how OpenAI Codex agents assisted with the formalizations, source research and checks. The interpretations still need independent human review.

## Citation and license

Cite [the software](CITATION.cff) at the revision you used. For a particular claim, include the permanent result ID from the [catalog](Catalog/README.md), the reading and the cited scholars.

Philosophy is licensed under the [Apache License, Version 2.0](LICENSE).
