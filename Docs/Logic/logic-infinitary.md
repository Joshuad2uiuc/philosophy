[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Infinitary.lean) · [Client tests](../../Tests/StudyInfinitary.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-infinitary.json)

# Infinitary logic

**What changes when a single formula can require countably many conditions?**

The propositional fragment of L(ω₁,ω) here allows negation, binary conjunction and conjunctions indexed by natural numbers. Each sentence letter receives a truth condition. Countable disjunction is defined by duality.

## Can every finite sample of requirements have a model while the whole theory has none?

Yes. Require each numbered switch to be on and deny that all are on together. For any finite selection turn on every switch below a bound exceeding every individually requested index. Leave the switch at that bound off.

[`noncompact_switches`](../../Philosophy/Logic/Studies/Infinitary.lean#L94) · [Record](../../Catalog/logics/studies/results/logic-infinitary-noncompact-switches.json)

## Can one finite formula express that every switch is on?

No. Every finite formula depends on a bounded initial segment. Turning off just one switch beyond that segment preserves its verdict while changing the countable conjunction.

[`no_finite_equivalent`](../../Philosophy/Logic/Studies/Infinitary.lean#L124) · [Record](../../Catalog/logics/studies/results/logic-infinitary-no-finite-equivalent.json)

## If a signal returns in every tail of a sequence, must it eventually stay on?

An alternating signal returns in every tail but never stays on. The reverse implication holds for all sequences. The two conditions exchange the order of countable conjunction and disjunction.

[`recurrence_without_permanence`](../../Philosophy/Logic/Studies/Infinitary.lean#L156) · [Record](../../Catalog/logics/studies/results/logic-infinitary-recurrence-without-permanence.json)

## Scope

The counterexample concerns ordinary compactness for finite subsets. No infinitary quantifier blocks, cardinal generalizations of compactness or proof systems are covered.

## Sources and credit

- [SEP · Infinitary Logic](https://plato.stanford.edu/entries/logic-infinitary/#1), §1, Definition and Basic Properties of Infinitary Languages. John L. Bell gives the formation rules and interpretation of infinitary conjunctions and their duals.
- [SEP · Infinitary Logic](https://plato.stanford.edu/entries/logic-infinitary/#3), §3, The Compactness Property, opening definition. Bell distinguishes ordinary finite-subset compactness from its cardinal generalizations.
- [The Determined Property of Baire in Reverse Math](https://arxiv.org/pdf/1809.03940#page=10), p. 10, discussion of formulas of L(ω₁,ω) as well-founded trees. The tree presentation motivates the inductive syntax. The switch examples use variable sentence letters in place of fixed truth values.

## Compare

[Second-order and higher-order quantification](logic-higher-order.md)
