[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Questions.lean) · [Client tests](../../Tests/StudyQuestions.lean) · [Assumptions](../../Catalog/logics/studies/readings/dynamic-semantics.json)

# Dynamic predicate logic and pronoun reference

**When can a later pronoun pick up an individual introduced earlier in the discourse?**

A discourse relates input and output assignments of individuals to variables. Introducing an individual can reset a variable. Tests leave the assignment alone, and sequencing passes an output to the next clause.

## If the current folder is blue, can a red folder be introduced and then picked out as red?

Yes. The introduction changes the referent before the color test. Reversing the clauses tests the blue folder first and fails.

[`Discourse.order_matters`](../../Philosophy/Logic/Studies/Questions.lean#L178) · [Record](../../Catalog/logics/studies/results/dynamic-semantics-discourse-order-matters.json)

## Does double negation of the red folder introduction leave the same referent available?

No. The double negation succeeds because a red folder exists, but it returns the original assignment. The next color test still encounters blue.

[`Discourse.witness_lost`](../../Philosophy/Logic/Studies/Questions.lean#L189) · [Record](../../Catalog/logics/studies/results/dynamic-semantics-discourse-witness-lost.json)

## If a reader borrows a book, do they get a receipt for it?

On the strong reading, every borrowing pair must be covered by a receipt. One reader borrows books 1 and 2 and gets a receipt for book 1 alone. Every borrower has some receipt, yet the conditional fails.

[`Discourse.missed_receipt`](../../Philosophy/Logic/Studies/Questions.lean#L237) · [Record](../../Catalog/logics/studies/results/dynamic-semantics-discourse-missed-receipt.json)

## Scope

The examples stipulate which variables the pronouns use. The loan conditional checks every borrowing pair and leaves other readings of natural language quantification open.

## Sources and credit

- [SEP · Dynamic Semantics](https://plato.stanford.edu/entries/dynamic-semantics/#SpecDynaPredLogi), §2.2, Specifying Dynamic Predicate Logic. Rick Nouwen, Adrian Brasoveanu, Jan van Eijck and Albert Visser present atomic resets, sequential conjunction and negation as a test of failure.
- [SEP · Dynamic Semantics](https://plato.stanford.edu/entries/dynamic-semantics/#ExamDonkSent), §2.3, Example, donkey sentences. The authors explain how two pronouns can track the individuals in each pair introduced by a conditional antecedent. The library example adapts that reading.
- [Dynamic Predicate Logic](https://stokhof.org/wp-content/uploads/2020/05/groenendijk-stokhof_dpl-1.pdf), §§3.1–3.2, Definitions 2–3, pp. 54–55. Supplies the relational semantics, the universal test over antecedent outputs and truth as the existence of a successful output.

## Compare

[Question entailment and overlapping answers](questions.md) · [Hilbert’s epsilon calculus](epsilon-calculus.md)
