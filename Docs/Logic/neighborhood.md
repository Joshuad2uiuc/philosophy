[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/ModalAlternatives.lean) · [Client tests](../../Tests/StudyModalAlternatives.lean) · [Assumptions](../../Catalog/logics/studies/readings/neighborhood.json)

# Neighborhood semantics for evidence

**If one report supports a premise and another supports an implication, does any report support the conclusion?**

Each report is a nonempty set of possibilities. The box requires some report to imply the claim. Belief requires the claim to hold wherever a maximal compatible collection of reports can all be true.

## Exactly when does the evidence box satisfy distribution?

Every two reports must have an available report whose possibilities lie inside both. Such a report combines a premise and an implication. Conversely, distribution applied to the claims expressed by the reports supplies that common refinement.

[`Evidence.distribution_iff`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L55) · [Record](../../Catalog/logics/studies/results/neighborhood-evidence-distribution-iff.json)

## A detector sounds and a second report rules out false alarms. Is there a single report establishing fire?

No. The signal alone allows fog and the reliability report allows a quiet, clear day. Together they leave only fire. This supports belief in fire even though the evidence box fails for fire.

[`Evidence.alarm`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L109) · [Record](../../Catalog/logics/studies/results/neighborhood-evidence-alarm.json)

## Does a report that the switch is on settle what to believe?

A competing report says it is off. Both positions have evidence, but each is ruled out by one maximal compatible collection. Neither is believed.

[`Evidence.disagreement`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L142) · [Record](../../Catalog/logics/studies/results/neighborhood-evidence-disagreement.json)

## Scope

Reports are the same at every world. Following the encyclopedia, we require a compatible collection to share a common point. In the finite examples this agrees with requiring every finite subcollection to share a point. The two tests can differ on infinite sets of worlds.

## Sources and credit

- [SEP · Modal Logic](https://plato.stanford.edu/entries/logic-modal/#ModLog), §2 Modal Logics, the distribution axiom of K. James Garson gives the standard distribution principle tested here under a different reading of the box.
- [SEP · Philosophical Aspects of Multi-Modal Logic](https://plato.stanford.edu/entries/phil-multimodallogic/#BeliTermEvid), §2.5 Beliefs in Terms of Evidence. Sonja Smets and Fernando Velázquez-Quesada describe Montague–Scott neighborhoods and the distinction between basic evidence and belief in van Benthem and Pacuit’s evidence logic.
- [Dynamic Logics of Evidence-Based Beliefs](https://pacuit.org/api/files/pubs/journal/dynevbel.pdf), pp. 63–64, Definitions 2.2 and 2.4. The uniform case motivates the evidence and belief tests. The alarm and switch scenarios are our examples.

## Compare

[Impossible worlds and limits on inference](impossible-worlds.md) · [Multi-modal logic and product frames](phil-multimodallogic.md)
