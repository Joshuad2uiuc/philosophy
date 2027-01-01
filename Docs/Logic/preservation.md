[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Discussion.lean) · [Client tests](../../Tests/StudyDiscussion.lean) · [Assumptions](../../Catalog/logics/studies/readings/preservation.json)

# Preservationist forcing by minimum consistent covers

**Which consequences survive every way of covering the reports by as few consistent groups as possible?**

The four premises are an online smoke report, an online report that smoke implies an alarm, an outage report and a rain report. Each minimum cover must have some group that classically entails the proposed conclusion. The group can vary with the cover.

## Does every minimum cover force an alarm?

Yes. Two groups suffice, and the outage rules out one group for each online report. Both online reports must therefore share the other group, where smoke triggers the alarm rule.

[`Alarm.forced_alarm`](../../Philosophy/Logic/Studies/Discussion.lean#L245) · [Record](../../Catalog/logics/studies/results/preservation-alarm-forced-alarm.json)

## If the alarm and rain are each forced, is their conjunction forced?

No. Put rain with the outage. That group permits silence and the online group permits dry weather. Neither entails the conjunction, even though a maximal consistent subset can establish it.

[`Alarm.separated_weather`](../../Philosophy/Logic/Studies/Discussion.lean#L259) · [Record](../../Catalog/logics/studies/results/preservation-alarm-separated-weather.json)

## What breaks if the cover may use one extra group?

Separate the smoke observation from the rule and leave the outage with rain. Each of the three groups permits a silent alarm. Requiring support in every such larger cover would lose the alarm conclusion.

[`Alarm.extra_cell`](../../Philosophy/Logic/Studies/Discussion.lean#L279) · [Record](../../Catalog/logics/studies/results/preservation-alarm-extra-cell.json)

## Scope

The example keeps each compound report intact. The proof allows overlapping groups and the counterexamples use disjoint groups. This test concerns finite covers without information transfer between groups.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#Pres), §3.3, Preservationism. Graham Priest, Koji Tanaka and Zach Weber present Ray Jennings and Peter Schotch’s level and forcing relation using the minimum number of consistent groups.
- [On Paraconsistency](https://www.blackwellpublishing.com/content/BPL_Images/Content_store/WWW_Content/9780631216711/039.pdf#page=18), p. 645. Brown gives the version requiring a supporting group in every minimum partition. The concrete witnesses here are partitions, and the positive proof covers overlapping groups too.

## Compare

[Jaśkowski’s discussive logic](discussive.md) · [Rescher–Manor consequence from maximal consistent subsets](maximal-fragments.md)
