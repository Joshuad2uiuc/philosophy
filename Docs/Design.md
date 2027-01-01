# How the pieces fit

For decisions about shared definitions and their clients, see the [library design principles](../DESIGN.md).

## What travels between contexts?

A formula can be accepted for the sake of one inference or treated as a shared commitment across several inferences. In a semantics that uses sets of premises, moving it between those roles can preserve every consequence in the initial context. Replacing the local premises then exposes the difference.

[Context](../Philosophy/Foundation/Context.lean) keeps the roles separate. Its `withLocals` operation replaces local premises. [The tests](../Tests/Context.lean) check equal initial premise sets, a surviving inference, a countermodel to the other inference and a vacuous consequence. The theorem `support_of_discharge` lets a separate result justify an assumption under a fixed semantics.

A context in this module uses sets. A contributor studying order, multiplicity or defeasible inference may need a different representation. [Independent](../Tests/Independent.lean) gives a small example of developing semantics with Lean alone. It tests exactly when a modal rule holds and supplies a failure case. No assumption about reflexivity is imposed on the rest of the library.

## Finding and checking results

Lean imports organize code. Catalog records link public theorems to readings and sources. The [argument register](Arguments.md) groups hypotheses and results by question. The [comparison guide](Connections.md) traces reuse between papers and formal settings. The [PhilPapers categorization project](https://philpapers.org/help/categorization.html) and [Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/contents.html) are useful precedents.

The generated `.lake/inventory.json` records exported declarations, project references in types and bodies, and global axiom dependencies. The standard allowlist is `propext`, `Classical.choice` and `Quot.sound`. Hypotheses must still be read in the statement. A mention in a proof does not establish necessity. Removing a premise and finding a countermodel answers a stronger question.

The [proof trace](../Tools/proof_trace.py) follows body references. The inventory looks through internal and private helper bodies such as simplification proofs to the next public declarations. This prevents an elaboration detail from making a dependency disappear. A path reports that a proof uses a result, even if a different proof could dispense with it.

The check script partitions the public roots by the encoded length of the declaration names to respect command-line limits. It checks the presence of every requested root in its batch and replays exported public theorem terms through the Lean kernel and Lean4Lean. The tests use the ordinary Lean build and the same axiom audit. They stay outside the catalog and the second replay. See the [review](Review.md) for tested boundaries. The local scripts assume a trusted checkout. For stronger assurance on a compatible Linux system with bubblewrap, run `lake check --paranoid` as a separate sandboxed check.

## Intellectual and technical precedents

- [Fuenmayor and Benzmüller](https://arxiv.org/abs/1906.06582) on iterative interpretation and meaning postulates, and [LogiKEy](https://github.com/cbenzmueller/LogiKEy) on logical pluralism.
- [Foundation](https://github.com/FormalizedFormalLogic/Foundation) and [Mathlib](https://github.com/leanprover-community/mathlib4) for reusable formal logic and mathematics. The Lake manifest records exact revisions.
- [The Stacks Project](https://stacks.math.columbia.edu/tags) for references that survive reorganization.
- [OpenAI Mathematics](https://github.com/openai/math/tree/main/lean), [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) and [the Golden Library](https://github.com/formal-math-library/quantum-topology) for separating targets, evidence and source review.

The initial Lean modules, tooling and documentation were developed with assistance from OpenAI Codex.
