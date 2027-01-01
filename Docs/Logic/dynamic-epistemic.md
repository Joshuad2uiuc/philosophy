[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Knowledge.lean) · [Client tests](../../Tests/StudyKnowledge.lean) · [Assumptions](../../Catalog/logics/studies/readings/dynamic-epistemic.json)

# Public announcement logic

**Can a truthful announcement change whether its own content is true?**

Everyone trusts the public message. We keep precisely the worlds where the message was true before it was uttered. Facts about the scene persist, and claims about knowledge are evaluated again on the surviving worlds.

## If both children see mud, what can a parent add by saying that someone is muddy?

Each already knows there is mud. Before the announcement one child can imagine being clean and the other could then imagine both clean. Removing that last possibility makes the fact common knowledge.

[`Mud.before_and_after`](../../Philosophy/Logic/Studies/Knowledge.lean#L156) · [Record](../../Catalog/logics/studies/results/dynamic-epistemic-mud-before-and-after.json)

## A parent announces that at least one child is muddy. What can they infer when neither steps forward to say whether they are muddy?

A sole muddy child would see a clean face and know immediately. The public silence therefore lets both children identify their own mud in the second round.

[`Mud.second_round`](../../Philosophy/Logic/Studies/Knowledge.lean#L213) · [Record](../../Catalog/logics/studies/results/dynamic-epistemic-mud-second-round.json)

## Can someone truthfully tell a listener that it is raining and the listener does not know it?

Yes. A listener without a window initially allows rain and dry weather. Once told the conjunction, the listener rules out dry weather. The claim about ignorance becomes false.

[`rain`](../../Philosophy/Logic/Studies/Knowledge.lean#L113) · [Record](../../Catalog/logics/studies/results/dynamic-epistemic-rain.json)

## Scope

These examples cover truthful public communication. The children see one another but cannot see themselves, and their simultaneous responses are public.

## Sources and credit

- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi), §2.1 Public Announcement Logic. Alexandru Baltag and Bryan Renne explain public restriction and its truth condition, following work by Plaza.
- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#CommKnow), §2.2.1 Common knowledge. Gives the interpretation of common knowledge through reachable worlds.
- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#MoorSent), §2.3 Moore sentences. Provides the rain example and explains why announcing ignorance can destroy it.
- [The secret of my success](https://link.springer.com/content/pdf/10.1007/s11229-006-8493-6.pdf#page=14), §4, Muddy Children, pp. 212–215, especially Figure 2 on p. 213. Their analysis of three children motivates this two-child reconstruction.

## Compare

[Action models and product update](action-models.md) · [Knowledge, belief and pooled information](logic-epistemic.md) · [Justification logic with explicit reasons](logic-justification.md)
