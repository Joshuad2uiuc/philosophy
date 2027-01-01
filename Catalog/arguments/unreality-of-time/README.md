# McTaggart · The unreality of time

Does giving each tense a date resolve McTaggart’s difficulty, or does it presuppose the succession under dispute?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/UnrealityOfTime/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/UnrealityOfTime/Readings.lean) · [Comparison](../../../Philosophy/Arguments/UnrealityOfTime/Comparison.lean) · [Revision](../../../Philosophy/Arguments/UnrealityOfTime.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The difficulty recurs](readings/original.json) | An explanation is possible within the given number of steps if and only if some chain of at most that many steps reaches a primitive level, possibly the starting level itself. | [`stopping_rule`](results/original-stopping-rule.json) |
| [Tenses assessed at different dates](readings/contrast.json) | Keeping the assessment date lets a reader recover every tense. Giving every date the same code makes this impossible. The event dated zero is present exactly at zero. | [`indexed_reply`](results/contrast-indexed-reply.json) |

## Alternative assumptions

* [Does a coherent tense table single out now?](readings/alternatives.json)
* [Can an incorrect clock still stop the formal regress?](readings/boundary.json)

## Related arguments

Does distinguishing dates answer the regress if the direction of time itself is in question?

* [Orientation · Betweenness allows either direction and a single ordered pair determines which.](readings/exchange-orientation.json)
* [Fixed · Every event has successive tense witnesses without conflict at a fixed date.](readings/exchange-fixed.json)
* [Limit · The endpoint is present there in either direction. Which tense witness is absent depends on d.](readings/exchange-limit.json)
* [Joint · Higher profiles recover all lower tenses iff s distinguishes the two orientations.](readings/exchange-joint.json)
* [End · A finite explanation exists iff p and s false ≠ s true.](readings/exchange-end.json)
* [Frame · Event offsets move backwards while tense values and relative order agree.](readings/exchange-frame.json)

## Comparing interpretations

Ordinary stationarity leaves room for the very change McTaggart invokes.

Grant the positions and assessment dates under discussion. Each test asks what follows under these facts, with a difference in distance from the present counted as a change in temporal position. A pair of event descriptions can differ in date without changing their mutual order. No denotes failure of implication.

| Case | Claim to test | [Change of tense](readings/comparison-change-of-tense.json) | [Change of ordinary state](readings/comparison-change-of-ordinary-state.json) | [Ordinary change or varying remoteness](readings/comparison-ordinary-change-or-varying-remoteness.json) |
| --- | --- | --- | --- | --- |
| The event dates are fixed. The date of assessment moves forward. | The earlier of two events thereby becomes the later. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [no](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| Ordinary properties stay fixed. A designated event changes from future to present. | There is a genuine change. | [yes](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [yes](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| All ordinary properties stay fixed. Queen Anne’s death is the only recorded event. It remains past on both of two successive days. | There is a genuine change. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [yes](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| A single persisting ball is green, then blue. | There is a genuine change. | [no](results/comparison-change-of-tense-first.json) | [yes](results/comparison-change-of-ordinary-state-second.json) | [yes](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| The object stays green throughout. A predicate changes its verdict solely because a date has been reached. | An ordinary color alteration occurs. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [no](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| Every region is inactive for the same interval and no ordinary properties change. A single recorded earlier event recedes from the present. | The interval still contains a genuine change. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [yes](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| There is no visible change on any local clock. | It follows that no time passes. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [no](results/comparison-ordinary-change-or-varying-remoteness-third.json) |
| Only local freezes are directly observed. Their timing fits both the regular law and Shoemaker’s schedule omitting a simultaneous freeze. | A simultaneous freeze is deductively established. | [no](results/comparison-change-of-tense-first.json) | [no](results/comparison-change-of-ordinary-state-second.json) | [no](results/comparison-ordinary-change-or-varying-remoteness-third.json) |

## Revisiting the inference

**Common ground** — Within one temporal series, changing remoteness can witness a change even when the tense label stays fixed.

**Assumption under review** — All events in the archive belong to the temporal series of the assessed interval.

| Case | Claim to test | [Ordinary change](readings/revision-ordinary-change.json) | [Broader change](readings/revision-broader-change.json) | [Fixed alignment](readings/revision-fixed-alignment.json) | [Established comparability](readings/revision-established-comparability.json) |
| --- | --- | --- | --- | --- | --- |
| No ordinary properties change. The investigator assesses dates 0 and 1 at home. The sole recorded event occurred at date −1 on this same line. | The record supplies a witness to change over the home interval. | [no](results/revision-ordinary-change-literal.json) | [yes](results/revision-broader-change-literal.json) | [yes](results/revision-fixed-alignment-distinction.json) | [yes](results/revision-established-comparability-robust-test.json) |
| Keep the home dates and constant ordinary features. The only recorded event is dated −1 in an independent series. Neither simultaneous nor earlier or later relations connect the two series. | The record supplies a witness to change over the home interval. | [no](results/revision-ordinary-change-literal.json) | [yes](results/revision-broader-change-literal.json) | [no](results/revision-fixed-alignment-distinction.json) | [no](results/revision-established-comparability-robust-test.json) |

[Proposed reading](readings/reconsideration.json) — Remoteness presupposes temporal comparability. Its variation can be secure even with an uncertain offset.

A date from an independent series cannot witness a local change merely because its numeral can be subtracted.

**Limit** — The comparison allows translations only. Whether an alignment exists remains a premise.

**Proofs** — [`varies`](results/reconsideration-varies.json) · [`prior`](results/reconsideration-prior.json)

## Sources

* [Hunan Rostomyan, McTaggart’s Argument for the Unreality of Time, A Temporal Logical Analysis](../../sources/hunan-rostomyan-mctaggarts-argument-for-the-unreality-of-time-a-temporal-logical.json)
* [J. M. E. McTaggart, The Unreality of Time, Mind 17 (1908)](../../sources/j-m-e-mctaggart-the-unreality-of-time-mind-17-1908.json)
* [Matt Farr, Perceiving Direction in Directionless Time](../../sources/matt-farr-perceiving-direction-in-directionless-time.json)
* [Sydney Shoemaker, Time Without Change (1969)](../../sources/sydney-shoemaker-time-without-change-1969.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
