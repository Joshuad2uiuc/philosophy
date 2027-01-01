[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Discussion.lean) · [Client tests](../../Tests/StudyDiscussion.lean) · [Assumptions](../../Catalog/logics/studies/readings/maximal-fragments.json)

# Rescher–Manor consequence from maximal consistent subsets

**What can we infer from conflicting reports if one maximal consistent subset is enough?**

Four reports say that the sensor is online and detects smoke, that it is online and smoke implies an alarm, that it is offline, and that it is raining. A weak consequence follows classically from some consistent subset to which no further report can be added consistently.

## Can the reports support the combined claim that the alarm sounds and it rains?

Yes. The two online reports and the weather report form a maximal consistent subset. The smoke observation triggers the alarm rule, and the weather report supplies rain.

[`Alarm.alarm_and_rain`](../../Philosophy/Logic/Studies/Discussion.lean#L176) · [Record](../../Catalog/logics/studies/results/maximal-fragments-alarm-alarm-and-rain.json)

## Can a smaller subset still count as maximal and leave the alarm silent?

Yes. The outage and rain reports already exclude both online reports. They admit a silent alarm, so the alarm is a weak consequence that fails the test for inevitability.

[`Alarm.outage_alternative`](../../Philosophy/Logic/Studies/Discussion.lean#L181) · [Record](../../Catalog/logics/studies/results/maximal-fragments-alarm-outage-alternative.json)

## Can we combine the separately supported conclusions that the alarm sounds and the sensor is offline?

No. Even though those two facts could both be true, any consistent fragment that establishes the outage admits a silent alarm. No single maximal fragment establishes both.

[`Alarm.no_crossing`](../../Philosophy/Logic/Studies/Discussion.lean#L193) · [Record](../../Catalog/logics/studies/results/maximal-fragments-alarm-no-crossing.json)

## Scope

Each compound report is indivisible. All assignments to the four Boolean facts are available. The example compares weak and inevitable consequence without ranking reports by credibility.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#NonAdjuSyst), §3.2, Non-Adjunctive Systems. Graham Priest, Koji Tanaka and Zach Weber give the inclusion test for maximality and the inference from one such subset.
- [On inference from inconsistent premisses](https://doi.org/10.1007/BF00154005), Abstract. Rescher and Manor distinguish weak consequence from at least one maximal consistent subset and inevitable consequence from every such subset.

## Compare

[Jaśkowski’s discussive logic](discussive.md) · [Preservationist forcing by minimum consistent covers](preservation.md)
