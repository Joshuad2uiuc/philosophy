[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Paradox.lean) · [Client tests](../../Tests/ParadoxExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/russell-lp.json)

# Russell’s class and self-membership

**Suppose a class contains exactly those objects that do not contain themselves. Does it contain itself?**

Call the class R. For each object x, give “x belongs to R” the full value of “x does not belong to itself.” In LP each membership claim may be true only, false only or both.

## What happens when we put R in place of x?

Membership of R in itself must agree with its own denial. In LP this forces both membership and nonmembership.

[`Russell.diagonal`](../../Philosophy/Examples/Paradox.lean#L105) · [Record](../../Catalog/logics/studies/results/russell-lp-russell-diagonal.json)

## Could we insist on a single answer just for R’s membership in itself?

No. Truth alone would require falsity alone and conversely. Allowing both answers elsewhere cannot repair that conflict.

[`Russell.no_bivalent_diagonal`](../../Philosophy/Examples/Paradox.lean#L110) · [Record](../../Catalog/logics/studies/results/russell-lp-russell-no-bivalent-diagonal.json)

## Does every object then both belong and fail to belong to R?

No. In a model with three objects, the empty object belongs to R, an object that contains itself stays out, and R alone has both statuses. All three obey the same rule.

[`Russell.column`](../../Philosophy/Examples/Paradox.lean#L135) · [`Russell.model`](../../Philosophy/Examples/Paradox.lean#L127) · [Record](../../Catalog/logics/studies/results/russell-lp-russell-column.json)

## Scope

The example imposes one membership rule on a chosen domain. It gives no general right to form classes and leaves the rest of set theory open.

## Sources and credit

- [Bertrand Russell, The Principles of Mathematics, 1903](https://fair-use.org/bertrand-russell/the-principles-of-mathematics/s101), Chapter X, The Contradiction, §101, paragraph 3. Russell asks whether the relevant classes form “a class as one” and concludes that they do not. The LP model explores a different response to his puzzle.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#SetTheo), §2.3.2, Set Theory. Graham Priest, Koji Tanaka and Zach Weber substitute the class itself into its membership condition. We isolate that one step.
- [The Logic of Paradox](https://grahampriest.net/?ddownload=793), §III, pp. 224–225, truth values and negation. Priest’s table for negation determines what happens when a membership claim has the same value as its own denial.

## Compare

[Quantifiers in LP and first-degree entailment](quantified-lp.md) · [A disputed catalogue entry](catalogue-fde.md) · [Frege’s Basic Law V for concept extensions](frege-logic.md) · [Finite Hume’s principle and the logicist program](logicism.md) · [Second-order and higher-order quantification](logic-higher-order.md)
