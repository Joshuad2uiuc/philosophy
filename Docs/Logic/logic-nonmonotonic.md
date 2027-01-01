[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Defaults.lean) · [Client tests](../../Tests/StudyDefaults.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-nonmonotonic.json)

# Preferential and ranked nonmonotonic logic

**When can new evidence overturn an otherwise reasonable prediction?**

A conclusion follows by default if it holds in every surviving state that no survivor outranks. Smoothness requires each defeated state to have an undefeated one above it. A numerical ranking also compares every pair of states or ties them.

## What happens to a commuter’s expected arrival time after a train stoppage and then news of a replacement bus?

The usual train arrives on time. After the stoppage, waiting ranks ahead of the alternatives and predicts a delay. Once a bus is confirmed, a direct ride outranks a detour, restoring the prediction of an on-time arrival.

[`Commute.disrupted_service`](../../Philosophy/Logic/Studies/Defaults.lean#L91) · [Record](../../Catalog/logics/studies/results/logic-nonmonotonic-commute-disrupted-service.json)

## If the preferred deliveries are punctual and one is in the evening, can an evening booking still defeat the prediction?

Yes. Suppose only the morning delivery outranks a late evening run. An evening booking removes that competitor, so the late run survives alongside a punctual one. Giving both punctual runs the same better rank preserves the prediction.

[`Delivery.evening_evidence`](../../Philosophy/Logic/Studies/Defaults.lean#L152) · [Record](../../Catalog/logics/studies/results/logic-nonmonotonic-delivery-evening-evidence.json)

## Scope

The ordering comes from the modeler. Ranking can preserve a prediction by supplying a comparison that the evidence alone leaves open.

## Sources and credit

- [SEP · Non-monotonic Logic](https://plato.stanford.edu/entries/logic-nonmonotonic/#SeleSema), §3.6, Selection semantics, especially §§3.6.1–3.6.3. Christian Strasser and G. Aldo Antonelli explain preferential consequence, its core rules and the stronger rule of rational monotony for ranked structures.
- [Nonmonotonic Reasoning, Preferential Models and Cumulative Logics](https://arxiv.org/pdf/cs/0202021#page=27), §5.2, Preferential Models, Definition 16. The authors require a smooth strict partial order on states. Here predicates give the truth conditions at each state directly.

## Compare

[A match that got wet](match-nmms.md) · [Reiter’s default logic](reiter.md) · [Belief revision by ranked worlds](logic-belief-revision.md) · [Circumscription in logic-based AI](logic-ai.md)
