[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Variation.lean) · [Client tests](../../Tests/StudyVariation.lean) · [Assumptions](../../Catalog/logics/studies/readings/bolzano-logic.json)

# Bolzano’s deducibility under variation

**How does changing which terms may vary affect what follows from a group of premises?**

Each substitution replaces a term uniformly throughout the premises and conclusions. At least one allowed substitution must make them all true, and every substitution verifying the premises must verify all the conclusions.

## Does a two-step chain from x through y to z warrant a direct link from x to z?

Yes for strict numerical order. If the relation also varies, immediate succession links 0 to 1 and 1 to 2 but skips the direct link. Adding transitivity as a premise restores the deduction.

[`Order.varying_relation`](../../Philosophy/Logic/Studies/Variation.lean#L149) · [Record](../../Catalog/logics/studies/results/bolzano-logic-order-varying-relation.json)

## What if only the middle number can vary and the endpoints move from 4 and 6 to 4 and 5?

The first pair admits 5 as a witness. Between 4 and 5 each inequality can be satisfied separately, but no natural number satisfies both. Truth preservation remains and deducibility fails.

[`Order.adjacent`](../../Philosophy/Logic/Studies/Variation.lean#L176) · [Record](../../Catalog/logics/studies/results/bolzano-logic-order-adjacent.json)

## A number at least 2 is positive. May we combine that step with the inference from positive and below 2 to either 1 or 2?

Both steps work separately. Combining them requires a number at least 2 and below 2, so there is no verifying substitution. Changing the upper bound to 3 preserves both steps and lets 2 verify the combined premises.

[`Cut.two_bounds`](../../Philosophy/Logic/Studies/Variation.lean#L220) · [Record](../../Catalog/logics/studies/results/bolzano-logic-cut-two-bounds.json)

## Scope

We represent substitutions by numbers and relations on numbers. This tests Bolzano’s general deducibility without deciding which ideas are logical, how ideas are individuated or what grounds a truth.

## Sources and credit

- [SEP · Bolzano’s Logic](https://plato.stanford.edu/entries/bolzano-logic/#PropPropForm), §6.1, Propositions and propositional forms. Paul Rusnock and Jan Šebestik explain how the selection of variable ideas and their allowed replacements determines the variants considered.
- [SEP · Bolzano’s Logic](https://plato.stanford.edu/entries/bolzano-logic/#RelaAmonSevePropVariPart), §6.3, Relations among several propositions with variable parts. Rusnock and Šebestik present compatibility and deducibility in terms of verifying substitutions and summarize the restrictions on varying fewer ideas.
- [SEP · Bolzano’s Logic](https://plato.stanford.edu/entries/bolzano-logic/#DeduClosCons), §6.5, Deducibility more closely considered. The comparison between varying numbers and also varying the order relation motivates the shortcut problem. We use natural numbers to expose a further restriction on intermediate values.
- [Wissenschaftslehre II](https://www.dml.cz/handle/10338.dmlcz/400483), §155, pp. 113–114, no. 19 on p. 120 and no. 24 on p. 122. The definition requires compatibility. We test what must be assumed about the combined premises when an intermediate conclusion is used with additional premises.
- [Bolzano, (the Appropriate) Relevant Logic, and Grounding Rules for Implication](https://doi.org/10.1093/oso/9780192847973.003.0011), Author manuscript, Restricted Cut and Transitivity. Poggiolesi states the compatibility condition on the combined premises and distinguishes this restricted rule from ordinary chaining.

## Compare

[Port-Royal logic and the extension of an idea](port-royal-logic.md) · [Aristotelian syllogisms and Stoic alternatives](logic-ancient.md)
