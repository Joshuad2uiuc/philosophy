[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Defaults.lean) · [Client tests](../../Tests/StudyDefaults.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-ai.json)

# Circumscription in logic-based AI

**How much can a system infer by keeping exceptions to a minimum?**

Compare candidate models that agree on designated fixed data. One improves another if its set of exceptions is a proper subset of the other’s. A prediction must hold in every model that survives this comparison.

## An open door can close only if an exception occurs. After someone walks to a desk, should the system expect the door to stay open?

Yes, if the final door position can vary during comparison. An open outcome needs no exception. Fixing the position protects a closed outcome from this comparison. A separate observation that the door closed forces an exception even when variation is allowed.

[`Door.frame_choice`](../../Philosophy/Logic/Studies/Defaults.lean#L202) · [Record](../../Catalog/logics/studies/results/logic-ai-door-frame-choice.json)

## When two lamps go dark, must their shared power supply have failed?

No. A failed supply and two blown bulbs give two minimal sets of faults. Neither set contains the other. Minimizing the number of faults adds a preference that selects a supply failure.

[`Lamps.two_lamps`](../../Philosophy/Logic/Studies/Defaults.lean#L252) · [Record](../../Catalog/logics/studies/results/logic-ai-lamps-two-lamps.json)

## Scope

This fragment minimizes one predicate on a common domain. Which facts remain fixed and which changes count as exceptions must be chosen for each problem.

## Sources and credit

- [SEP · Logic-Based Artificial Intelligence](https://plato.stanford.edu/entries/logic-ai/#EarlForm), §3.3, The Earliest Formalisms. Richmond Thomason describes John McCarthy’s circumscription as a method for selecting models by minimizing sets.
- [SEP · Logic-Based Artificial Intelligence](https://plato.stanford.edu/entries/logic-ai/#NonmTreaInerPackProb), §4.5, Nonmonotonic Treatments of Inertia and a Package of Problems. Thomason explains persistence as a default using Reiter’s rules. The door illustration takes up the same question using circumscription.
- [Applications of Circumscription to Formalizing Common Sense Knowledge](https://www-formal.stanford.edu/jmc/applications/node2.html), A New Version of Circumscription, definition and discussion of parameters. McCarthy distinguishes symbols that can vary during minimization from parameters held fixed. The illustrations use a fixed-domain model comparison.

## Compare

[Belief revision by ranked worlds](logic-belief-revision.md) · [Preferential and ranked nonmonotonic logic](logic-nonmonotonic.md)
