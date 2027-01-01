# Goodman · Grue

Should a rule for predicting an emerald’s colour be neutral between green and grue now, or judged by what it eventually learns?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Grue/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Grue/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Grue/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Grue.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Equal fit before the cutoff](readings/original.json) | For some assignment, recoding the input before making predictions gives a different result from recoding the predictions afterwards. | [`no_neutral_prediction`](results/original-no-neutral-prediction.json) |
| [Learning the whole sequence](readings/contrast.json) | Both rules use only observed colours. Starting with green and continuing the latest colour eventually identifies every allowed sequence. Always forecasting blue for the unseen stones fails on this class. | [`eventual_learning`](results/contrast-eventual-learning.json) |

## Alternative assumptions

* [Does allowing only one hypothesis change force a forecast that eventual learning alone leaves unsettled?](readings/alternatives.json)
* [Can a learner treat green and grue symmetrically and still settle on a complete history?](readings/boundary.json)

## Related arguments

Can the record of earlier projections distinguish green from grue while giving a new name for green its due?

* [Literal · Give green an advantage without losing earlier uses under a synonym.](readings/exchange-literal.json)
* [Seen · Recover synonym credit and distinguish the candidates on the available instances.](readings/exchange-seen.json)
* [Actual · Distinguish the candidates in a way determined by the sample and the same history.](readings/exchange-actual.json)
* [Stable · Prefer green given its greater record and reverse advice when both the record and colors are translated.](readings/exchange-stable.json)
* [Bayne · Can direct projections favor green while coextension confers equal credit on geen?](readings/exchange-bayne.json)

## Comparing interpretations

When does a positive instance license projecting the specified law despite its rivals?

Yes means presumptively projectible, never deductively true. Require support, no violation, unsettled instances and defeat of all eligible conflicting rivals. Use the longer-chain qualification in Goodman p. 101 n. 11. Lists are closed. Except where varied all candidates are eligible. In chains A, B, … only consecutive candidates conflict. Entrenchment increases strictly at each step in one predicate role with the other equal.

| Case | Claim to test | [Undefeated](readings/comparison-undefeated.json) | [All rivals defeated](readings/comparison-all-rivals-defeated.json) | [Guarded parity](readings/comparison-guarded-parity.json) | [Parity without a clearance condition](readings/comparison-parity-without-a-clearance-condition.json) | [Recursive elimination](readings/comparison-recursive-elimination.json) |
| --- | --- | --- | --- | --- | --- | --- |
| A has a positive case, no violation, an outstanding instance and no rivals. | Project A. | [yes](results/comparison-undefeated-first.json) | [yes](results/comparison-all-rivals-defeated-first.json) | [yes](results/comparison-guarded-parity-short.json) | [yes](results/comparison-parity-without-a-clearance-condition-short.json) | [yes](results/comparison-recursive-elimination-short.json) |
| A has positive cases only but all its instances have been checked. | Project A. | [no](results/comparison-undefeated-first.json) | [no](results/comparison-all-rivals-defeated-first.json) | [no](results/comparison-guarded-parity-short.json) | [no](results/comparison-parity-without-a-clearance-condition-short.json) | [no](results/comparison-recursive-elimination-short.json) |
| An observed green emerald is green and grue. The two laws conflict over the fresh stone. Green has a more entrenched consequent. | Project the grue law. | [no](results/comparison-undefeated-first.json) | [no](results/comparison-all-rivals-defeated-first.json) | [no](results/comparison-guarded-parity-short.json) | [no](results/comparison-parity-without-a-clearance-condition-short.json) | [no](results/comparison-recursive-elimination-short.json) |
| The same pair, with green better entrenched. | Project the green law. | [yes](results/comparison-undefeated-first.json) | [yes](results/comparison-all-rivals-defeated-first.json) | [yes](results/comparison-guarded-parity-short.json) | [yes](results/comparison-parity-without-a-clearance-condition-short.json) | [yes](results/comparison-recursive-elimination-short.json) |
| A black raven is a positive instance of black and of black-before-cutoff or white-after. Both rival laws have equal standing and conflict on an outstanding raven. | Use the positive instance to license projecting black. | [yes](results/comparison-undefeated-support-use.json) | [no](results/comparison-all-rivals-defeated-support-use.json) | [no](results/comparison-guarded-parity-support-use.json) | [yes](results/comparison-parity-without-a-clearance-condition-support-use.json) | [no](results/comparison-recursive-elimination-support-use.json) |
| Keep the same rival predictions and observation but give black the more entrenched consequent. | License projecting black. | [yes](results/comparison-undefeated-support-use.json) | [yes](results/comparison-all-rivals-defeated-support-use.json) | [yes](results/comparison-guarded-parity-support-use.json) | [yes](results/comparison-parity-without-a-clearance-condition-support-use.json) | [yes](results/comparison-recursive-elimination-support-use.json) |
| Three-member chain A, B, C. | Project A. | [yes](results/comparison-undefeated-depth.json) | [yes](results/comparison-all-rivals-defeated-depth.json) | [yes](results/comparison-guarded-parity-lengths.json) | [yes](results/comparison-parity-without-a-clearance-condition-lengths.json) | [yes](results/comparison-recursive-elimination-lengths.json) |
| Four-member chain A through D. | Project A. | [yes](results/comparison-undefeated-depth.json) | [no](results/comparison-all-rivals-defeated-depth.json) | [no](results/comparison-guarded-parity-lengths.json) | [no](results/comparison-parity-without-a-clearance-condition-lengths.json) | [no](results/comparison-recursive-elimination-lengths.json) |
| Five-member chain A through E. | Project A. | [yes](results/comparison-undefeated-depth.json) | [no](results/comparison-all-rivals-defeated-depth.json) | [yes](results/comparison-guarded-parity-lengths.json) | [yes](results/comparison-parity-without-a-clearance-condition-lengths.json) | [yes](results/comparison-recursive-elimination-lengths.json) |

## Revisiting the inference

**Common ground** — An eligible hypothesis can be projected when its live conflicts have been removed.

**Assumption under review** — The conflict relation is independently supplied on a fixed domain of emeralds.

| Case | Claim to test | [Live only](readings/revision-live-only.json) | [Cleared](readings/revision-cleared.json) | [Shared sample](readings/revision-shared-sample.json) |
| --- | --- | --- | --- | --- |
| At t, examined emeralds are green and examined rubies red. Both samples are nonempty. H7 about red rubies outranks H6 about green emerubies. Only those laws compete over an unexamined ruby. | Project red of that ruby. | [yes](results/revision-live-only-comparison.json) | [yes](results/revision-cleared-comparison.json) | [yes](results/revision-shared-sample-missed.json) |
| No ruby has been examined. Green emeralds and blue sapphires have been examined. The two corresponding hybrid laws have equal standing and alone predict colors of one unexamined ruby. | Project green of that ruby from H6. | [yes](results/revision-live-only-comparison.json) | [no](results/revision-cleared-comparison.json) | [yes](results/revision-shared-sample-missed.json) |

[Proposed reading](readings/reconsideration.json) — Require clearance of eligible rivals. Derive a clash by a common unexamined object with opposed predictions.

The red law can override the hybrid. A second hybrid can block the green forecast without sharing a single positive instance.

**Limit** — The two-law rosters are closed. Distinct colors are assumed incompatible, and comparative standing is given.

**Proofs** — [`no_joint`](results/reconsideration-no-joint.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Carl G. Hempel, Studies in the Logic of Confirmation I (1945)](../../sources/carl-g-hempel-studies-in-the-logic-of-confirmation-i-1945-2.json)
* [John Earman and Wesley C. Salmon, The Confirmation of Scientific Hypotheses, in Introduction to the Philosophy of Science](../../sources/john-earman-and-wesley-c-salmon-the-confirmation-of-scientific-hypotheses-in.json)
* [Nelson Goodman, Fact, Fiction, and Forecast, 4th ed. (1983)](../../sources/nelson-goodman-fact-fiction-and-forecast-4th-ed-1983.json)
* [Oliver Schulte, Means-Ends Epistemology, manuscript (2001)](../../sources/oliver-schulte-means-ends-epistemology-manuscript-2001.json)
* [Steven R. Bayne, Projection, Entrenchment, and Causation](../../sources/steven-r-bayne-projection-entrenchment-and-causation.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
