[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Adaptive.lean) · [Client tests](../../Tests/StudyAdaptive.lean) · [Assumptions](../../Catalog/logics/studies/readings/adaptive.json)

# Adaptive logic with two ways to handle conflicts

**When should we withdraw an inference that depends on consistent reports, and when can we use it again?**

In Priest’s LP, call an atom with support both for and against it a conflict. Reliability allows conflicts only on atoms in minimal lists where the premises force at least one conflict and no proper sublist suffices. Minimal Abnormality keeps a model when no other model of the premises has a strictly smaller set of conflicts by inclusion.

## The signal is off, and either the signal is on or the breaker tripped. Can we infer a trip?

Provisionally, yes. The remaining reports say power is on, either power is off or the relay is on, and either the relay is off or the signal is on. We can now locate a conflict somewhere among power, relay and signal. Both strategies allow the signal alone to conflict while the breaker stays put.

[`Chain.withdrawal`](../../Philosophy/Logic/Studies/Adaptive.lean#L170) · [`Chain.chain`](../../Philosophy/Logic/Studies/Adaptive.lean#L135) · [Record](../../Catalog/logics/studies/results/adaptive-chain-withdrawal.json)

## Either the sensor or the switch failed. Either the battery or the switch failed. Both sensor and battery failures are denied, and at least one of those two records conflicts. Must the switch have failed?

Minimal Abnormality says yes. Either isolated conflict leaves the other route to the switch intact. Reliability allows both conflicts together, so the switch can be working. That model loses under minimization because a single conflict suffices.

[`Equipment.two_routes`](../../Philosophy/Logic/Studies/Adaptive.lean#L260) · [`Equipment.sensor_line`](../../Philosophy/Logic/Studies/Adaptive.lean#L201) · [`Equipment.battery_line`](../../Philosophy/Logic/Studies/Adaptive.lean#L204) · [Record](../../Catalog/logics/studies/results/adaptive-equipment-two-routes.json)

## What changes if another report confirms battery failure?

The battery conflict is now unavoidable. Once we discover this, the longer list of possible conflicts ceases to be minimal and the sensor route becomes usable again. Both strategies infer switch failure. Ordinary LP still permits the same working switch with two conflicts.

[`Equipment.restored`](../../Philosophy/Logic/Studies/Adaptive.lean#L335) · [`Equipment.rediscovery`](../../Philosophy/Logic/Studies/Adaptive.lean#L304) · [`line_sound`](../../Philosophy/Logic/Studies/Adaptive.lean#L59) · [Record](../../Catalog/logics/studies/results/adaptive-equipment-restored.json)

## Scope

The examples check provisional marks for Reliability and compare the final models of both strategies. They use atomic conflicts and leave completeness of a full proof procedure open.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#AdapLogi), §3.4, Adaptive Logics. Graham Priest, Koji Tanaka and Zach Weber distinguish changing the premises from learning more about their consequences. The first case uses their five premises with LP as the underlying logic.
- [Tutorial on Inconsistency-Adaptive Logics](https://users.ugent.be/~dbatens/publ/A2015D_IALtut.pdf), §5, stages 8–9 and Definitions 1–2, §6 on LPm, §7 on rule RC and Definition 3, §8, Definitions 7–11. Batens supplies the rule for marking lines and the two model selection strategies. We use the library’s minimal LP models for Minimal Abnormality and adapt the equipment example to test the difference.

## Compare

[Which depot has the parcel?](parcel-lp.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Priest’s minimally inconsistent LP](minimal-lp.md)
