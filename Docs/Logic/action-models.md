[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Actions.lean) · [Client tests](../../Tests/StudyActions.lean) · [Assumptions](../../Catalog/logics/studies/readings/action-models.json)

# Action models and product update

**Can I know that someone learned the answer without knowing the answer myself?**

A world survives with an event when that event’s precondition held there before the update. An agent considers a pair possible when both its world and its event are possible for that agent. Events leave the underlying facts unchanged.

## Does a single public event give the same result as deleting the worlds where the announcement was false?

Yes. Everyone recognizes the only event. Dropping its label preserves the surviving worlds and every nested knowledge test in the fragment. Both update boxes hold vacuously when the announcement cannot occur.

[`public_restriction`](../../Philosophy/Logic/Studies/Actions.lean#L87) · [Record](../../Catalog/logics/studies/results/action-models-public-restriction.json)

## An outsider sees a reader get a truthful answer about p but cannot read it. What does the outsider learn?

The actual message says p. The reader now knows p. The outsider knows the reader can tell whether p holds, yet cannot tell whether p holds or conclude that the reader knows p.

[`Message.semi_private`](../../Philosophy/Logic/Studies/Actions.lean#L179) · [Record](../../Catalog/logics/studies/results/action-models-message-semi-private.json)

## What if the same message arrives in complete secrecy and the outsider is sure no information was sent?

The reader still knows p. The outsider remains unsure about p and falsely believes the reader is unsure too. The outsider considers only events that convey nothing, excluding the actual delivery.

[`Message.completely_private`](../../Philosophy/Logic/Studies/Actions.lean#L208) · [Record](../../Catalog/logics/studies/results/action-models-message-completely-private.json)

## Scope

The two message examples start with both agents unsure whether p. The reader distinguishes the events. In the completely private example the outsider rules out the actual event, so we interpret the outsider’s judgments as beliefs. The public comparison covers facts, negation, conjunction and nested individual modalities.

## Sources and credit

- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#ActiModeDescCompInfoScen), §3.1 Action models describe complex informational scenarios, Figure 3 and the product update definition. Alexandru Baltag and Bryan Renne describe a completely private announcement. The outsider takes a dummy event that carries no information to be the only possibility.
- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#ExamActiMode), §3.2 Examples of action models, Figures 4 and 5. The public action uses one event. The semi-private action uses two truthful reports that the outsider cannot distinguish.
- [SEP · Dynamic Epistemic Logic](https://plato.stanford.edu/entries/dynamic-epistemic/#LogiEpisActi), §3.3 The Logic of Epistemic Actions, satisfaction and executability. The action box requires the postcondition when the actual event can occur.
- [The Logic of Public Announcements, Common Knowledge, and Private Suspicions](https://ir.cwi.nl/pub/4497/04497D.pdf), §§2.1–2.2, pp. 11–12, especially equation (2.2). The authors combine world and event relations, test preconditions and inherit the valuation. We use the library’s predicate for surviving worlds to represent the restricted product.

## Compare

[Public announcement logic](dynamic-epistemic.md) · [Knowledge, belief and pooled information](logic-epistemic.md)
