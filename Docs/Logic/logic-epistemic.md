[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Knowledge.lean) · [Client tests](../../Tests/StudyKnowledge.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-epistemic.json)

# Knowledge, belief and pooled information

**When do belief and knowledge agree, and what can a group infer that nobody knows alone?**

Knowledge and belief each require truth at every alternative allowed by their own relation. Pooling observations intersects the agents’ relations. Common knowledge requires truth along every finite chain of their combined alternatives.

## Can taking each belief to be known erase the distinction between the attitudes?

Yes. Assume every state has at least one belief alternative, all such alternatives are open for knowledge and any two knowledge alternatives from one state can reach one another. Believing oneself to know then entails knowing. If the agent also believes they know everything they believe, the attitudes coincide.

[`collapse`](../../Philosophy/Logic/Studies/Knowledge.lean#L41) · [Record](../../Catalog/logics/studies/results/logic-epistemic-collapse.json)

## Can an agent still be wrong if we drop the requirement to believe they know everything they believe?

Yes. An agent trusts a monitor stuck in the on position. Both states of the light remain open for knowledge. With the light off, the agent falsely believes it is on and does not believe they know it is on.

[`faulty_monitor`](../../Philosophy/Logic/Studies/Knowledge.lean#L51) · [Record](../../Catalog/logics/studies/results/logic-epistemic-faulty-monitor.json)

## Can two children determine together that both foreheads are muddy?

Yes. Each sees just the other child and cannot rule out a clean forehead of their own. Only the actual pair of muddy foreheads fits both observations.

[`Mud.pooled`](../../Philosophy/Logic/Studies/Knowledge.lean#L144) · [Record](../../Catalog/logics/studies/results/logic-epistemic-mud-pooled.json)

## Scope

The interaction principles are optional. The group examples use two ideal observers whose observations partition the possible scenes.

## Sources and credit

- [SEP · Epistemic Logic](https://plato.stanford.edu/entries/logic-epistemic/#PrinKnowBeli), §2.6 Principles of Knowledge and Belief, KB1–KB3 and the collapse argument. Rasmus Rendsvig, John Symons and Yanjing Wang discuss the principles credited to Hintikka and Lenzen and the results of Voorbraak, Kraus and Lehmann, and van der Hoek.
- [SEP · Epistemic Logic](https://plato.stanford.edu/entries/logic-epistemic/#NotiGrouKnow), §3.2 Notions of Group Knowledge. Defines distributed and common knowledge by two different constructions on the individual relations.

## Compare

[Action models and product update](action-models.md) · [Public announcement logic](dynamic-epistemic.md) · [Justification logic with explicit reasons](logic-justification.md)
