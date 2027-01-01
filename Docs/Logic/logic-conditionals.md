[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Conditionals.lean) · [Client tests](../../Tests/StudyConditionals.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-conditionals.json)

# Strict and variably strict conditionals

**How does changing the antecedent change which worlds count when evaluating a conditional?**

Fix a base world and the alternatives under consideration. A strict conditional checks every antecedent world. A selection rule checks the chosen antecedent worlds. The ordering comparison tests both the closest worlds and a rule that can work without a closest world.

## Must one of these predictions hold, that pressing the switch would light the lamp or that pressing it would leave the lamp dark?

With a unique closest press, one of the two conditionals holds. If a powered press and an outage press tie, neither conditional holds. Both rankings still put the actual unpressed world strictly first.

[`Switch.tie_break`](../../Philosophy/Logic/Studies/Conditionals.lean#L104) · [Record](../../Catalog/logics/studies/results/logic-conditionals-switch-tie-break.json)

## If pressing the switch would light the lamp, would pressing it during an outage also light it?

No. The closest press has power. Adding the outage leaves only the dark world. A strict conditional allows strengthening, but its original premise already fails in this model.

[`Switch.blackout`](../../Philosophy/Logic/Studies/Conditionals.lean#L115) · [Record](../../Catalog/logics/studies/results/logic-conditionals-switch-blackout.json)

## Can a possible antecedent have no closest world?

Yes. Suppose the line is longer by 1/n for some positive integer n. A larger n always gives a closer match. Testing only minima then accepts even a contradiction, while the ordering rule requires a genuine antecedent witness at each cutoff and rejects it.

[`Length.shrinking_excess`](../../Philosophy/Logic/Studies/Conditionals.lean#L187) · [Record](../../Catalog/logics/studies/results/logic-conditionals-length-shrinking-excess.json)

## Scope

We fix eligibility before ranking the alternatives. All three switch states remain eligible, including the outage. Using the entry’s rule that a world must outrank another to be eligible would exclude the outage under the first ordering and both presses under the tie.

## Sources and credit

- [SEP · The Logic of Conditionals](https://plato.stanford.edu/entries/logic-conditionals/#StriCond), §3.1, Strict conditionals. Paul Egré and Hans Rott present strict implication over a fixed accessibility relation.
- [SEP · The Logic of Conditionals](https://plato.stanford.edu/entries/logic-conditionals/#MainSema), §3.2.1, Main semantics, clauses (VSC)-sf, (VSC)-o-L and (VSC)-o. Selection, closest worlds and a more general ordering rule supply the three semantic tests. The comparison asks exactly when the two ordering rules agree for every consequent.
- [SEP · The Logic of Conditionals](https://plato.stanford.edu/entries/logic-conditionals/#FramCorrProp), §3.2.2, Frame correspondence properties, Table 5. The entry connects conditional excluded middle with the selection of at most one world.
- [SEP · The Logic of Conditionals](https://plato.stanford.edu/entries/logic-conditionals/#LogiForCond), §3.3, Logics for conditionals, Table 6 and the discussion of monotonicity. The comparison of Stalnaker’s C2 and Lewis’s systems motivates separating uniqueness from strengthening the antecedent.
- [A Theory of Conditionals](https://doi.org/10.1007/978-94-009-9117-0_2), Selection function, conditions 1–4, especially condition 3. Selecting one world and selecting the actual world when it satisfies the antecedent motivate separate tests.
- [Counterfactuals](https://joelvelasco.net/teaching/4310/Lewis-Counterfactuals_1.pdf), §1.4, The Limit Assumption, pp. 19–21. Lewis’s line example motivates the sequence of positive excesses shrinking toward zero.

## Compare

[Normal modal logic from K to S5](logic-modal.md)
