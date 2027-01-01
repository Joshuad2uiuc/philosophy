[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/HigherOrder.lean) · [Client tests](../../Tests/StudyHigherOrder.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-higher-order.json)

# Second-order and higher-order quantification

**Which properties must be available to recognize a path or distinguish two predicates?**

Second-order variables range over a selected family of unary predicates. The full family includes every predicate. At third order a test takes a predicate as its argument.

## Can quantification over properties express reachability by a finite path?

Yes. Every set containing the start and closed under steps must contain the destination. For the converse, the full range lets us test the set of reachable points itself. A path may have zero steps.

[`fullPaths`](../../Philosophy/Logic/Studies/HigherOrder.lean#L74) · [Record](../../Catalog/logics/studies/results/logic-higher-order-fullpaths.json)

## Does a family that distinguishes every pair of ports also detect every missing route?

No. The only boat goes from dock to beach. With just singletons, the empty set and the whole set, the only closed set containing the dock includes the island. The full range also tests the dock and beach together, ruling out the island.

[`island`](../../Philosophy/Logic/Studies/HigherOrder.lean#L89) · [Record](../../Catalog/logics/studies/results/logic-higher-order-island.json)

## Can a third-order test distinguish two predicates that agree at every individual?

No. Under propositional and functional extensionality, pointwise agreement makes the predicates equal. Testing each point is as discriminating as allowing every property of predicates.

[`pointTests`](../../Philosophy/Logic/Studies/HigherOrder.lean#L110) · [Record](../../Catalog/logics/studies/results/logic-higher-order-pointtests.json)

## Scope

This is an extensional semantic fragment in Lean. The restricted example lacks comprehension and makes no claim to be a Henkin model. There is no proof calculus or completeness result here.

## Sources and credit

- [SEP · Second-order and Higher-order Logic](https://plato.stanford.edu/entries/logic-higher-order/#SemaSecoOrdeLogi), §3, The Semantics of Second-Order Logic. Jouko Väänänen gives the full range of relations for second-order variables. The study uses the unary case.
- [SEP · Second-order and Higher-order Logic](https://plato.stanford.edu/entries/logic-higher-order/#GeneModeHenkMode), §9.1, General models and Henkin models, definitions 12–13. Väänänen distinguishes a designated range in a general model from the further requirements on Henkin models.
- [SEP · Second-order and Higher-order Logic](https://plato.stanford.edu/entries/logic-higher-order/#HighOrdeLogiVisVisTypeTheo), §12, Higher Order Logic vis-à-vis Type Theory. The next type level allows properties of sets. The point-evaluation example uses this change of type.
- [Foundation second-order semantics](https://github.com/FormalizedFormalLogic/Foundation/blob/9a1b8963da1e9669ce60034a7fa761ea9593bc2c/Foundation/SecondOrder/Tarski/Basic.lean), FFL.SecondOrder.Tarski.Struc and Semiformula.EvalAux. Foundation already evaluates second-order formulas using a designated family of sets. This study independently compares ranges in Lean and adds tests on predicates.

## Compare

[Russell’s class and self-membership](russell-lp.md) · [Frege’s Basic Law V for concept extensions](frege-logic.md) · [Finite Hume’s principle and the logicist program](logicism.md) · [Infinitary logic](logic-infinitary.md)
