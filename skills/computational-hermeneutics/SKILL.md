---
name: computational-hermeneutics
description: Reconstruct, compare or challenge philosophical readings using source evidence, explicit assumptions, Lean proofs and countermodels. Use for interpretive questions and philosophical formalization reviews. Skip for routine build or formatting changes.
---

# Computational hermeneutics

Use the iterative method inspired by [David Fuenmayor and Christoph Benzmüller](https://arxiv.org/abs/1906.06582). A surprising proof or countermodel is a reason to revisit the text, definitions and inference rules.

## Establish the question

Identify the passage, speaker, edition, translation and relevant prior interpretations. Record precise locations and distinguish direct consultation from reports through an intermediary. Credit the people who supplied the reading, formalization and objections. If evidence is missing, say what can only be treated as a hypothetical reconstruction. Keep private material out of public files.

Define the scope. For a corpus, record which texts and variants were examined before making any coverage claim. Give the conclusion in ordinary language and identify a stronger conclusion that would go beyond it.

## Reconstruct and challenge

1. Map each inferential move to a source or label it as an interpreter's addition. Specify the vocabulary, logic, domain, evaluation point, shared meaning postulates, local premises and goal. Give ambiguous terms rival readings where evidence warrants them.
2. Predict what should follow and a nearby inference that should fail. State which choices distinguish the readings. Keep the target fixed while testing it. Record any change to the target as a separate proposal.
3. Use an existing semantics where it fits. In this repository, [Context](../../Philosophy/Foundation/Context.lean) works for sets of premises. An [independent semantics](../../Tests/Independent.lean) is also legitimate. When switching logics, say which inference or translation licenses reuse.
4. Check joint satisfiability and consequence separately. Inspect definitions for a concealed conclusion. Drop or weaken premises and seek a model satisfying the remaining premises while falsifying the goal. A failed proof search leaves the question open. A finite search alone cannot establish unrestricted validity.
5. Trace support or objections between claims only under compatible readings. To discharge an assumption, prove it from the remaining commitments and recheck their satisfiability. List the commitments still doing work. If a claim changes roles, replace the local context and test what survives.
6. When a result surprises you, trace it to a textual, semantic or logical choice. Record the old choice, the evidence for revision and its cost. Rerun affected inferences and negative cases. Compare rivals on the same evidence, including what they explain and what they wrongly predict. Preserve unresolved alternatives.

## Report the result

Separate what the source says, what the reconstruction adds, what was checked and what remains disputed. Give a witness or countermodel where available. State the smallest next test that could distinguish unresolved readings.

For repository changes, follow the [catalog rules](../../Catalog/README.md) and [contributor guide](../../CONTRIBUTING.md). Run `./Tools/check.sh` in a trusted checkout. Report skipped or failed checks. Cite declarations and include the strongest limitation in the PR. Never claim independent human review on the basis of automated checks.
