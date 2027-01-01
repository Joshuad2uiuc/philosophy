[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Intensions.lean) · [Client tests](../../Tests/StudyIntensions.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-massexpress.json)

# Mass expressions and the parts of a sum

**Can all uses of a mass noun be captured by taking parts of a single total quantity?**

Portions are nonempty collections of material units. Inclusion expresses parthood and union expresses summation in one fixed situation. A noun selects some portions.

## When do the accepted portions coincide with all parts of one sum?

Exactly when the noun applies to sums of two accepted portions and to every nonempty part of an accepted portion, and some finite sum of accepted portions covers all the others.

[`Mass.representation_iff`](../../Philosophy/Logic/Studies/Intensions.lean#L134) · [Record](../../Catalog/logics/studies/results/logic-massexpress-mass-representation-iff.json)

## Can wood and furniture cover exactly the same stock and still differ?

Yes. Each of two tables has two wooden components. Both nouns apply to the stock and survive taking sums, but a loose component counts as wood alone. Ordinary parthood therefore overgenerates furniture.

[`Mass.same_stock`](../../Philosophy/Logic/Studies/Intensions.lean#L161) · [Record](../../Catalog/logics/studies/results/logic-massexpress-mass-same-stock.json)

## Can the finite cover requirement be dropped?

No. Accept a portion of numbered units whenever its indices have a finite upper bound. Every single unit qualifies and both closure rules hold. A total containing every unit would violate the bound.

[`Mass.bounded_without_total`](../../Philosophy/Logic/Studies/Intensions.lean#L183) · [Record](../../Catalog/logics/studies/results/logic-massexpress-mass-bounded-without-total.json)

## Scope

The model uses ordinary parts at a chosen scale. Alternative part relations can change the answer. The closure conditions do not define the grammatical mass and count distinction.

## Sources and credit

- [SEP · The Logic of Mass Expressions](https://plato.stanford.edu/entries/logic-massexpress/#SemCri), §1.2, Semantic criteria. David Nicolas traces cumulative reference to Quine and discusses the limits of distributing a mass predicate to parts.
- [SEP · The Logic of Mass Expressions](https://plato.stanford.edu/entries/logic-massexpress/#PurMerApp), §2, The purely mereological approach. Nicolas presents the single-sum proposal and Parsons’s wood and furniture objection. The two-table inventory is our test.
- [Do Mass Nouns Constitute a Semantically Uniform Class?](https://doi.org/10.17161/KWPL.1808.591), Discussion of concrete nouns, subsections on distributive and cumulative reference in the manuscript · [manuscript](https://www.sfu.ca/~jeffpell/Ling480.08/Nicolas_Mass_Nouns1.pdf). Nicolas distinguishes combining portions in a fixed situation from changing the situation and considers a noun-specific notion of part.

## Compare

[Plural quantification and the Geach–Kaplan sentence](plural-quant.md) · [Generalized quantifiers and strict majorities](generalized-quantifiers.md)
