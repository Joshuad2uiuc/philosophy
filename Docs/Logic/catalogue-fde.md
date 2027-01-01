[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Information.lean) · [Client tests](../../Tests/InformationExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/catalogue-fde.json)

# A disputed catalogue entry

**Two catalogue extracts disagree about whether a book is listed. What can we infer before anyone checks the shelf?**

In first-degree entailment (FDE), a field can have a yes, a no, both or neither. A match needs two yes answers or two no answers across the catalogue and shelf fields. A mismatch needs opposite answers.

## If the shelf check returns one answer, can it support both a match and a mismatch?

Yes. If the book is on the shelf, one extract matches and the other disagrees. A negative check swaps their roles. Either comparison has support exactly when the shelf field has at least one answer.

[`Catalogue.patterns`](../../Philosophy/Examples/Information.lean#L52) · [`Catalogue.archive_models`](../../Philosophy/Examples/Information.lean#L67) · [Record](../../Catalog/logics/studies/results/catalogue-fde-catalogue-patterns.json)

## Does evidence against a match establish a mismatch?

No. Leave the shelf field blank. The conflicting extracts supply evidence against both ways of matching, but neither supplies the missing shelf answer needed to exhibit a mismatch.

[`Catalogue.missing_check`](../../Philosophy/Examples/Information.lean#L90) · [Record](../../Catalog/logics/studies/results/catalogue-fde-catalogue-missing-check.json)

## Which field must a rule against blanks cover?

It must cover the shelf field. Requiring a shelf answer is enough to guarantee both comparisons. Requiring answers everywhere else still lets the shelf check go missing.

[`Catalogue.repair_iff`](../../Philosophy/Examples/Information.lean#L101) · [Record](../../Catalog/logics/studies/results/catalogue-fde-catalogue-repair-iff.json)

## Does the disagreement imply that someone donated the book?

No. Even if every field must have an answer, the donation field can say no alone. LP requires an answer everywhere and gives the same result. Classical logic permits no record satisfying the conflict, so every conclusion follows vacuously.

[`Catalogue.no_explosion`](../../Philosophy/Examples/Information.lean#L124) · [`Catalogue.lp_outcomes`](../../Philosophy/Examples/Information.lean#L70) · [`Catalogue.classical_outcomes`](../../Philosophy/Examples/Information.lean#L84) · [Record](../../Catalog/logics/studies/results/catalogue-fde-catalogue-no-explosion.json)

## Scope

The example tests what the records support. It cannot establish which extract is accurate or where the book is.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ManyValuLogi), §3.6, Many-Valued Logics. Graham Priest, Koji Tanaka and Zach Weber present the Logic of Paradox (LP) and Dunn’s four-valued semantics for first-degree entailment (FDE).
- [First-degree entailment and binary consequence systems](https://kdpu.edu.ua/shramko/files/2020_Journal_of_Applied_Logics_First-degree_Entailment_and_Binary_Consequence_Systems.pdf#page=4), §1, pp. 1224–1226, Definitions 1 and 2 and Observation 3. Yaroslav Shramko presents the four values and a test for preserving truth from one premise. Here the test applies to all premises taken together.

## Compare

[Kleene’s logic of order (KO)](kleene-order.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md) · [Which depot has the parcel?](parcel-lp.md) · [Quantifiers in LP and first-degree entailment](quantified-lp.md) · [Russell’s class and self-membership](russell-lp.md) · [Two questions about a parcel](parcel.md) · [Two reports of a train departure](dispatch-fde.md) · [A lookout today and a sea battle tomorrow](battle-fde.md)
