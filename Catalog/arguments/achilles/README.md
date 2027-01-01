# Zeno · Achilles and the tortoise

If Achilles reaches the tortoise’s previous position at each checkpoint, must the runners meet at the limit of those checkpoints?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Achilles/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Achilles/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Achilles/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Achilles.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A temporary lead](readings/original.json) | The runners occupy the same position at the finish if and only if the signed gap approaches its value at the finish as time approaches the finish from below. | [`Race.endpoint_criterion`](results/original-race-endpoint-criterion.json) |
| [The endpoint needs a rule](readings/contrast.json) | The checkpoints approach the finish. Every scheduled catch-up occurs and the tortoise follows the usual slower path at every earlier time. It stays ahead at every time, and its position at the finish differs from its limit from the left. | [`Race.jumping_race`](results/contrast-race-jumping-race.json) |

## Alternative assumptions

* [Does a speed limit force Achilles to meet and pass the tortoise?](readings/alternatives.json)
* [Does covering more distance over every equal interval force a finite catch-up?](readings/boundary.json)

## Related arguments

Can Achilles reach every previous position and pass the slower runner without an available instant of equality?

* [Scheduled · Does a meeting time belong to T?](readings/exchange-scheduled.json)
* [Individual · Does a meeting time belong to T?](readings/exchange-individual.json)
* [Closing · There is an available meeting time.](readings/exchange-closing.json)
* [Traverse · If rate v permits every crossing, so does 2v.](readings/exchange-traverse.json)
* [Mixed · The closing speed 3/4 permits traversal of the initial gap and a meeting.](readings/exchange-mixed.json)

## Comparing interpretations

When does repeating the pursuit itself block completion in any finite time?

Ask whether the description rules out completion within any single finite time by requiring unbounded elapsed times for finite prefixes. Achilles runs at speed 1 between stops, starting at 0. His rival starts at 1 and never stops, advancing at speed 1/2. Each pursuit reaches the place the rival occupied at the last departure. Positive rests count separately before the next departure. A no withholds this obstacle to success. It does not assert an actual meeting.

| Case | Claim to test | [Divided surface](readings/comparison-divided-surface.json) | [Elapsed time](readings/comparison-elapsed-time.json) | [Actual endings](readings/comparison-actual-endings.json) |
| --- | --- | --- | --- | --- |
| A single race. At the end of every pursuit the slower runner still leads. No rest. | Completion in finite time is excluded. | [no](results/comparison-divided-surface-ordinary.json) | [no](results/comparison-elapsed-time-ordinary.json) | [no](results/comparison-actual-endings-ordinary.json) |
| Achilles must halt for at least one unit at every checkpoint, ending each pursuit. | Completion in finite time is excluded. | [yes](results/comparison-divided-surface-per-rest.json) | [yes](results/comparison-elapsed-time-per-rest.json) | [yes](results/comparison-actual-endings-per-rest.json) |
| Each leg really ends in a rest. The rest lengths are 1/2, 1/4, 1/8 and so on. | Completion in finite time is excluded. | [yes](results/comparison-divided-surface-minimal.json) | [no](results/comparison-elapsed-time-minimal.json) | [yes](results/comparison-actual-endings-minimal.json) |
| Each leg really ends in a positive rest of unspecified length. | Completion in finite time is excluded. | [yes](results/comparison-divided-surface-any-positive.json) | [no](results/comparison-elapsed-time-any-positive.json) | [yes](results/comparison-actual-endings-any-positive.json) |
| Each leg ends in a positive rest. Each successive nonoverlapping pair of rests totals at least one unit. | Completion in finite time is excluded. | [yes](results/comparison-divided-surface-per-pair.json) | [yes](results/comparison-elapsed-time-per-pair.json) | [yes](results/comparison-actual-endings-per-pair.json) |
| Actual boundaries of different grains mark all pursuit points. The runner passes over them without any mandated halt. | The crossings exclude completion in finite time. | [yes](results/comparison-divided-surface-material.json) | [no](results/comparison-elapsed-time-material.json) | [no](results/comparison-actual-endings-material.json) |

## Revisiting the inference

**Common ground** — A finite bound on all finite arrival times answers the objection that the schedule itself demands unlimited time.

**Assumption under review** — The runner has a fixed speed while moving.

| Case | Claim to test | [Elapsed time](readings/revision-elapsed-time.json) | [Actual endings](readings/revision-actual-endings.json) | [Measured running times](readings/revision-measured-running-times.json) |
| --- | --- | --- | --- | --- |
| No rests. The successive legs have lengths one half, one quarter, one eighth and so on. The speed on each equals the length of that leg per unit time. | The finite arrival times have no common finite upper bound. | [no](results/revision-elapsed-time-inherited.json) | [no](results/revision-actual-endings-inherited.json) | [yes](results/revision-measured-running-times-revised.json) |
| The same marked legs without rest. Speed alternates between one and one half. | The finite arrival times have no common finite upper bound. | [no](results/revision-elapsed-time-inherited.json) | [no](results/revision-actual-endings-inherited.json) | [no](results/revision-measured-running-times-revised.json) |

[Proposed reading](readings/reconsideration.json) — The pause bound is enough only where running times already have a bound. Charge both in the general case.

Identical lengths and rests allow unbounded costs or a budget of less than two. A positive minimum speed is unnecessary.

**Limit** — The comparison concerns all finite prefixes and leaves the existence of a final arrival open.

**Proofs** — [`exact_time`](results/reconsideration-exact-time.json) · [`recover`](results/reconsideration-recover.json)

## Sources

* [Aristotle, Physics, trans. Henry Mendell](../../sources/aristotle-physics-trans-henry-mendell.json)
* [Aristotle, Physics, trans. R. P. Hardie and R. K. Gaye](../../sources/aristotle-physics-trans-r-p-hardie-and-r-k-gaye.json)
* [Aristotle, Physics](../../sources/aristotle-physics.json)
* [Barbara Sattler, Time Is Double the Trouble](../../sources/barbara-sattler-time-is-double-the-trouble.json)
* [Caleb Cohoe, Why Continuous Motions Cannot Be Composed of Sub-motions](../../sources/caleb-cohoe-why-continuous-motions-cannot-be-composed-of-sub-motions.json)
* [Jacob Rosen, Zeno Beach](../../sources/jacob-rosen-zeno-beach.json)
* [Paul Benacerraf, Tasks, Super-Tasks, and the Modern Eleatics, 1962](../../sources/paul-benacerraf-tasks-super-tasks-and-the-modern-eleatics-1962.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
