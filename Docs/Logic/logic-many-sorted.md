[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Quantifiers.lean) · [Client tests](../../Tests/StudyQuantifiers.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-many-sorted.json)

# Many-sorted quantification

**How can a language with just one domain keep student and adviser quantifiers apart?**

A sort selects a range of objects in a common domain. Sorts may overlap. The translation gives each sort a fresh predicate, represented by a binary relation that ignores its second argument.

## Can sort predicates preserve truth even when quantifiers nest?

Yes. Require the sort as a condition on each universal claim and as a conjunct for each existential witness. Induction on formulas verifies the translation at every assignment.

[`relativize_correct`](../../Philosophy/Logic/Studies/Quantifiers.lean#L185) · [Record](../../Catalog/logics/studies/results/logic-many-sorted-relativize-correct.json)

## Can dropping only the adviser restriction turn a false claim true?

Yes. One student and one different adviser each advise only themselves. Removing the adviser restriction lets the student count as their own adviser.

[`eraseGuard`](../../Philosophy/Logic/Studies/Quantifiers.lean#L204) · [Record](../../Catalog/logics/studies/results/logic-many-sorted-eraseguard.json)

## Scope

This is a liberal relational fragment with sorted binders. The translation also works for empty ranges. The study does not enforce sort checking of terms or reconstruct a sorted model from an arbitrary one-sorted theory.

## Sources and credit

- [SEP · Many-Sorted Logic](https://plato.stanford.edu/entries/logic-many-sorted/#FundIdea), §1.2, Fundamental Ideas. María Manzano and Víctor Aranda distinguish liberal relations from relations that require particular argument sorts. Their standard nonemptiness condition holds in the adviser example.
- [SEP · Many-Sorted Logic](https://plato.stanford.edu/entries/logic-many-sorted/#ReduManySortLogiOneSortLogi), §6.1, Reduction of Many-sorted Logic to One-sorted Logic. The authors describe relativizing quantifiers and credit earlier treatments by Wang, Feferman and Enderton. The checked translation addresses satisfaction in corresponding interpretations.

## Compare

[Classical first-order quantification](logic-classical.md)
