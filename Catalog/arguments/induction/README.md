# Hume · Induction

Does predicting that the next loaf will nourish me require settling whether every later loaf will?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Induction/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Induction/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Induction/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Induction.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A shared presupposition](readings/original.json) | The evidence e grounds neither the principle u nor the target claim p. | [`hume`](results/original-hume.json) |
| [Local warrants](readings/contrast.json) | There is a history in which all the observed loaves nourish, the next loaf also nourishes and uniformity fails. | [`Bread.forecast_weaker`](results/contrast-bread-forecast-weaker.json) |

## Alternative assumptions

* [Can a local license for the next loaf be distinguished from assuming the forecast itself?](readings/alternatives.json)
* [What is repeated when a hundred similar trials carry more weight than one?](readings/boundary.json)

## Related arguments

Does a mutually supported set of material facts answer Hume’s demand for a reason to expect the next loaf to nourish?

* [Uniform · Neither UP nor the forecast has finite grounding.](readings/exchange-uniform.json)
* [Diverse · Does the failure of the shared uniformity requirement suffice for finite grounding of the forecast?](readings/exchange-diverse.json)
* [Objective · Can a forecast have a true license here without a certificate for the license?](readings/exchange-objective.json)
* [Reciprocal · The network supports the forecast exactly if d entails each of a and b.](readings/exchange-reciprocal.json)
* [Pool · Is the forecast defensible while UP remains undefended and the forecast lacks finite grounding?](readings/exchange-pool.json)
* [Rivals · Does extra evidence defeat one defense or conflict with its licenses?](readings/exchange-rivals.json)
* [Filtered · Can one compatible forecast remain without finite grounding or guaranteed success?](readings/exchange-filtered.json)

## Comparing interpretations

What does vindication of a forecasting method establish about the immediate forecast?

For factual questions yes requires entailment by the cited evidence without assuming its extension. For method questions yes requires eventual error-free predictions on every eventually steady binary stream. All finite histories are permitted. A no withholds the consequence.

| Case | Claim to test | [Always right](readings/comparison-always-right.json) | [Act on eventual success](readings/comparison-act-on-eventual-success.json) | [Separate horizons](readings/comparison-separate-horizons.json) | [Prompt response](readings/comparison-prompt-response.json) |
| --- | --- | --- | --- | --- | --- |
| All loaves so far nourished. The next loaf looks the same. | The next loaf must nourish. | [no](results/comparison-always-right-grounded.json) | [no](results/comparison-act-on-eventual-success-proxy-tests.json) | [no](results/comparison-separate-horizons-grounded.json) | [no](results/comparison-prompt-response-grounded.json) |
| All loaves through the next one nourish. | Every subsequent loaf must nourish. | [no](results/comparison-always-right-strong.json) | [no](results/comparison-act-on-eventual-success-strong.json) | [no](results/comparison-separate-horizons-strong.json) | [no](results/comparison-prompt-response-strong.json) |
| A positive history plus an independent guarantee that the very next loaf has the same nourishing effect as its predecessor. | The next loaf nourishes. | [yes](results/comparison-always-right-grounded.json) | [yes](results/comparison-act-on-eventual-success-proxy-tests.json) | [yes](results/comparison-separate-horizons-grounded.json) | [yes](results/comparison-prompt-response-grounded.json) |
| The record is positive. The agent is disposed to repeat the projection because of custom. | The disposition by itself establishes the outcome. | [no](results/comparison-always-right-grounded.json) | [no](results/comparison-act-on-eventual-success-proxy-tests.json) | [no](results/comparison-separate-horizons-grounded.json) | [no](results/comparison-prompt-response-grounded.json) |
| After the first observation predict the most recently observed outcome. | The method meets the pragmatic demand. | [no](results/comparison-always-right-impossible.json) | [yes](results/comparison-act-on-eventual-success-limit-last.json) | [yes](results/comparison-separate-horizons-limit-last.json) | [yes](results/comparison-prompt-response-immediate.json) |
| Follow the same rule except at a chosen positive time, when the opposite is predicted. | The method meets the pragmatic demand. | [no](results/comparison-always-right-impossible.json) | [yes](results/comparison-act-on-eventual-success-contrary.json) | [yes](results/comparison-separate-horizons-contrary.json) | [no](results/comparison-prompt-response-immediate.json) |
| Ignore all evidence and predict nourishment forever. | The method meets the pragmatic demand. | [no](results/comparison-always-right-impossible.json) | [no](results/comparison-act-on-eventual-success-constant-fails.json) | [no](results/comparison-separate-horizons-constant-fails.json) | [no](results/comparison-prompt-response-immediate.json) |
| The last-outcome rule meets the pragmatic demand and all observations so far are positive. The stream eventually stabilizes at an unspecified time. | The next loaf is thereby certain to nourish. | [no](results/comparison-always-right-grounded.json) | [yes](results/comparison-act-on-eventual-success-proxy-tests.json) | [no](results/comparison-separate-horizons-grounded.json) | [no](results/comparison-prompt-response-grounded.json) |

## Revisiting the inference

**Common ground** — Separate the long-run performance of a method from a guarantee of its next forecast. In the new context ask only for comparative support for acting on its tip now.

**Assumption under review** — Withdraw the assumption that every earlier loaf nourished. Treat the same observations as equally relevant regardless of their order.

| Case | Claim to test | [Long-run performance](readings/revision-long-run-performance.json) | [Prompt performance](readings/revision-prompt-performance.json) | [Two requirements](readings/revision-two-requirements.json) | [Comparative forecast](readings/revision-comparative-forecast.json) |
| --- | --- | --- | --- | --- | --- |
| The first two loaves nourish and the third does not. Use the procedure reversing the third observation at that date alone. | Favor the procedure’s present tip of nourishment on this record. | [yes](results/revision-long-run-performance-before.json) | [no](results/revision-prompt-performance-before.json) | [yes](results/revision-two-requirements-tests.json) | [yes](results/revision-comparative-forecast-targets.json) |
| Only the first loaf fails to nourish. Use the same procedure when the third observation has just been made. | Favor the procedure’s present tip of non-nourishment on this record. | [yes](results/revision-long-run-performance-before.json) | [no](results/revision-prompt-performance-before.json) | [no](results/revision-two-requirements-tests.json) | [no](results/revision-comparative-forecast-targets.json) |

[Proposed reading](readings/reconsideration.json) — Use eventual success for adoption. When observations have equal relevance, compare their counts to judge a present tip.

The same method can give a supported tip on one record and an unsupported one on its reordering.

**Limit** — A comparative count assumes equal relevance. The procedure can lag behind a change however quickly the process itself settles.

**Proofs** — [`before`](results/reconsideration-before.json) · [`homogeneous`](results/reconsideration-homogeneous.json)

## Sources

* [David Hume, A Treatise of Human Nature](../../sources/david-hume-a-treatise-of-human-nature.json)
* [David Hume, An Enquiry concerning Human Understanding](../../sources/david-hume-an-enquiry-concerning-human-understanding-2.json)
* [Hans Reichenbach, Experience and Prediction](../../sources/hans-reichenbach-experience-and-prediction.json)
* [John D. Norton, A Material Dissolution of the Problem of Induction, Synthese 191, 2014](../../sources/john-d-norton-a-material-dissolution-of-the-problem-of-induction-synthese-191-2014.json)
* [John D. Norton, A Material Theory of Induction, Philosophy of Science 70, 2003](../../sources/john-d-norton-a-material-theory-of-induction-philosophy-of-science-70-2003.json)
* [John D. Norton, The Large-Scale Structure of Inductive Inference](../../sources/john-d-norton-the-large-scale-structure-of-inductive-inference.json)
* [Peter Millican, Miracles and Probabilities: Making Sense of Hume’s Maxim, 2003](../../sources/peter-millican-miracles-and-probabilities-making-sense-of-humes-maxim-2003.json)
* [Wesley Salmon, The Problem of Induction](../../sources/wesley-salmon-the-problem-of-induction.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
