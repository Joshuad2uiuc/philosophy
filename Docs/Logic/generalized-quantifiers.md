[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Plurality.lean) · [Client tests](../../Tests/StudyPlurality.lean) · [Assumptions](../../Catalog/logics/studies/readings/generalized-quantifiers.json)

# Generalized quantifiers and strict majorities

**Which changes to the two arguments of a determiner preserve truth?**

A determiner relates two predicates, the group under discussion and the property attributed to it. On a finite roster without repetitions, most requires strictly more group members with the property than without it.

## When can the two predicates be interchanged?

For a conservative determiner, symmetry is equivalent to depending only on the intersection. Conservativity lets us discard members of the second predicate outside the first. Symmetry lets us repeat that reduction on the other side.

[`Determiner.symmetry_iff_intersection`](../../Philosophy/Logic/Studies/Plurality.lean#L115) · [Record](../../Catalog/logics/studies/results/generalized-quantifiers-determiner-symmetry-iff-intersection.json)

## If most voters support the motion, do most support it or abstain?

Yes. Enlarging the property while keeping the voters fixed cannot decrease the positive count or increase the negative count.

[`Determiner.most_right_increasing`](../../Philosophy/Logic/Studies/Plurality.lean#L178) · [Record](../../Catalog/logics/studies/results/generalized-quantifiers-determiner-most-right-increasing.json)

## Can adding voters first erase a majority and then restore it?

Yes. Start with one supporter, add an opponent, then add a second supporter. The vote passes, ties, then passes. The same roster shows why reversing the two arguments can change the result.

[`Determiner.most_restrictor_reversal`](../../Philosophy/Logic/Studies/Plurality.lean#L196) · [Record](../../Catalog/logics/studies/results/generalized-quantifiers-determiner-most-restrictor-reversal.json)

## Scope

The structural result concerns one domain and decidable predicates. The counts use finite rosters and a strict majority, so ties fail.

## Sources and credit

- [SEP · Generalized Quantifiers](https://plato.stanford.edu/entries/generalized-quantifiers/#Cons), §11, Conservativity, (22)–(23). Dag Westerståhl states when the second argument may be restricted to the first without affecting truth.
- [SEP · Generalized Quantifiers](https://plato.stanford.edu/entries/generalized-quantifiers/#SymmMono), §13, Symmetry and Monotonicity, (27), Fact 7 and discussion after (28). Westerståhl relates symmetry to dependence on the intersection and distinguishes the two argument positions of most.
- [Some Results on Quantifiers](https://doi.org/10.1305/ndjfl/1093870575), §1, p. 152, and §4 before Theorem 4.1. The strict comparison for most follows the Barwise and Cooper approach presented by Westerståhl.

## Compare

[Plural quantification and the Geach–Kaplan sentence](plural-quant.md) · [Mass expressions and the parts of a sum](logic-massexpress.md)
