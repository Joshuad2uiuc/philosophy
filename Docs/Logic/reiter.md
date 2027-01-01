[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Extensions.lean) · [Client tests](../../Tests/StudyExtensions.lean) · [Assumptions](../../Catalog/logics/studies/readings/reiter.json)

# Reiter’s default logic

**Can adding a fact that every extension already supports change what follows?**

Each default has a prerequisite, a justification and a conclusion. For a proposed extension, test whether the justification is consistent with it. Generate consequences from the facts using the enabled rules as their prerequisites become available. An extension must reproduce itself.

## Suppose we presume p by default, and presume ¬p only once p ∨ q follows. With no initial facts, which belief wins?

The only extension accepts p and therefore p ∨ q. If we try to block p, nothing establishes the disjunction needed to start the competing rule.

[`Caution.before`](../../Philosophy/Logic/Studies/Extensions.lean#L161) · [Record](../../Catalog/logics/studies/results/reiter-caution-before.json)

## Now add the already supported disjunction p ∨ q as a fact. Must every extension still accept p?

No. The original extension remains, and the disjunction now enables the competing rule from the start. A rival extension accepts ¬p and q. This is a failure of cautious monotony.

[`Caution.after`](../../Philosophy/Logic/Studies/Extensions.lean#L188) · [Record](../../Catalog/logics/studies/results/reiter-caution-after.json)

## Can a single rule leave us with no extension at all?

Yes. Suppose p is possible and the only rule concludes ¬p whenever p is consistent with the candidate. Applying it destroys that consistency. Blocking it leaves no basis for ¬p.

[`self_defeat`](../../Philosophy/Logic/Studies/Extensions.lean#L132) · [Record](../../Catalog/logics/studies/results/reiter-self-defeat.json)

## Scope

We represent a closed theory by its possible worlds. The least theory leaves the most worlds open. These are propositional rules with one justification each. The examples use independent letters and skeptical consequence requires support in every extension.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#DefaLogi), §3.4 Default logic, fixed points and the examples of nonexistence and failure of cautious monotony. Christian Strasser and G. Aldo Antonelli present Reiter’s fixed point and credit the cautious monotony example to David Makinson. We retain the added disjunction in the rival extension, so accepting ¬p there also gives q.
- [A Logic for Default Reasoning](https://doi.org/10.1016/0004-3702%2880%2990014-4), §2.2, Definition 1 and Theorem 2.1, pp. 89–90. The candidate controls the consistency checks. The least closed set of consequences controls the prerequisites. We reverse inclusion by working with sets of worlds.

## Compare

[A match that got wet](match-nmms.md) · [Preferential and ranked nonmonotonic logic](logic-nonmonotonic.md) · [Moore’s autoepistemic logic](autoepistemic.md) · [Dung’s abstract argumentation](dung.md)
