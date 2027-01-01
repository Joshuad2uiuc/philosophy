[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Programs.lean) · [Client tests](../../Tests/StudyPrograms.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-action.json)

# The logic of action and the frame problem

**When a vase falls, what lets us conclude that the one beside it is still intact?**

Each vase can be held or broken, and its fragility is fixed. Dropping requires holding, ends the hold and breaks a fragile vase. Repair requires damage. A successor rule specifies exactly when an object is broken after each action.

## When can I drop a vase and then repair it, ending with an intact vase?

I must hold the vase. Given that, the plan works exactly when the vase is fragile or already broken. An intact sturdy vase survives the drop, leaving the repair unavailable.

[`Vase.drop_repair_iff`](../../Philosophy/Logic/Studies/Programs.lean#L94) · [Record](../../Catalog/logics/studies/results/logic-action-vase-drop-repair-iff.json)

## Can a long sequence of drops and repairs of other vases change this vase’s condition?

No. Each permitted step preserves both damage and intactness for this vase, so every finite sequence does too.

[`Vase.untouched`](../../Philosophy/Logic/Studies/Programs.lean#L101) · [Record](../../Catalog/logics/studies/results/logic-action-vase-untouched.json)

## What if the list specifies every required effect but allows unexplained new damage?

Start with two intact fragile vases and drop the first. Both possible outcomes for the second now satisfy the rules, even though the full successor rule kept it intact.

[`Vase.extra_break`](../../Philosophy/Logic/Studies/Programs.lean#L124) · [Record](../../Catalog/logics/studies/results/logic-action-vase-extra-break.json)

## Scope

This adaptation treats the listed preconditions as necessary and sufficient. It tracks holding as a changeable property and excludes effects on neighboring objects unless the rule is weakened.

## Sources and credit

- [SEP · The Logic of Action](https://plato.stanford.edu/entries/logic-action/#RepReaAboAct), §4.1, Representing and reasoning about actions, successor state axiom and vase example. Krister Segerberg, John-Jules Meyer and Marcus Kracht present McCarthy and Hayes’s frame problem and illustrate Reiter’s solution with dropping and repairing a vase.
- [Natural Actions, Concurrency and Continuous Time in the Situation Calculus](https://www.cs.toronto.edu/kr/publications/natural.pdf), §3.1, Successor State Axioms, especially equation (16). The successor rule combines causes of a property with persistence in the absence of a terminating cause. The examples here use one action at a time.

## Compare

[Logic of agency (STIT)](stit.md) · [Propositional dynamic logic and repetition](logic-dynamic.md)
