[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Quantifiers.lean) · [Client tests](../../Tests/StudyQuantifiers.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-free.json)

# Positive and negative free logic

**Can a universal claim always be applied to an empty name?**

In the positive interpretation, names can pick out objects beyond the inner domain of the quantifiers. In the negative interpretation, a name can lack a value, in which case any atom containing it is false.

## When can a name instantiate every universal truth in the positive reading?

Exactly when it picks out an inner object. For an outer name, every inner object differs from its bearer. Substituting that very name falsifies the claim.

[`positiveRule`](../../Philosophy/Logic/Studies/Quantifiers.lean#L134) · [Record](../../Catalog/logics/studies/results/logic-free-positiverule.json)

## What detects a bad instance in the negative reading?

Self-identity suffices. Every quantified object is identical to itself, yet an undefined name fails that test. A defined name works for every body.

[`negativeRule`](../../Philosophy/Logic/Studies/Quantifiers.lean#L143) · [Record](../../Catalog/logics/studies/results/logic-free-negativerule.json)

## With one existing object, can an empty name be self-identical without an existing witness?

Yes in the positive model, where the name picks out an outer object. The negative model makes self-identity false. Both deny that some quantified object equals the named one.

[`emptyName`](../../Philosophy/Logic/Studies/Quantifiers.lean#L157) · [Record](../../Catalog/logics/studies/results/logic-free-emptyname.json)

## Scope

The two readings use object assignments in place of substitution by standard names. The tests cover identity and binary relations, leaving out descriptions, function terms and truth-value gaps.

## Sources and credit

- [SEP · Free Logic](https://plato.stanford.edu/entries/logic-free/#meinongian-semantics), §2.1, Meinongian Semantics, definitions 3–4. Norbert Gratzl, Edi Pavlović and John Nolt distinguish the domain of quantification from the larger domain available to atomic formulas.
- [SEP · Free Logic](https://plato.stanford.edu/entries/logic-free/#negative-semantics), §2.3, Negative Semantics, definitions 11–12. The negative valuation requires denoting terms for a true relation or identity statement.
- [A More Unified Approach to Free Logics](https://doi.org/10.1007/s10992-020-09564-7), Abstract, p. 117. The authors identify self-identity as a test separating the two approaches.

## Compare

[Intensional logic and the scope of possibility](logic-intensional.md) · [Quantified modal logic and the Barcan formulas](quantified-modal.md) · [Quantifiers and ontological commitment](logic-ontology.md)
