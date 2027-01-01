# Hume · Miracles and testimony

Can enough people agreeing about a miracle overcome a very low initial probability?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Miracles/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Miracles/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Miracles/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Miracles.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Independent witnesses](readings/original.json) | After n positive reports, the claim carries strictly more than half the combined weight of the claim and its negation. | [`eventually`](results/original-eventually.json) |
| [One story travelling widely](readings/contrast.json) | With conditionally independent reports, four positives fall short and five suffice. With a 1% chance that everyone repeats one source and a 99% chance of conditional independence, no run of unanimous positive reports suffices. | [`five_reports`](results/contrast-five-reports.json) |

## Alternative assumptions

* [Do five positive reports count the same when some are copies?](readings/alternatives.json)
* [Do independent, individually confirming reports suffice to overcome low prior odds?](readings/boundary.json)

## Related arguments

When does testimony to a rival miracle count like a direct denial of the first?

* [Alibi · Can a report supporting an incompatible alternative diminish the first event's odds?](readings/exchange-alibi.json)
* [Direct · Does the rival report have the same force as a direct denial?](readings/exchange-direct.json)
* [Relevance · When does the rival report count against the first event?](readings/exchange-relevance.json)
* [Doctrines · Does support for opposing doctrines force testimony to the second sign to reduce the credibility of the first sign?](readings/exchange-doctrines.json)
* [Pool · Relate the weights after repeated testimony to the archived series of independent reports.](readings/exchange-pool.json)
* [Separate · Recover an adverse effect from opposed signs under a restriction on their joint frequencies.](readings/exchange-separate.json)
* [Verdict · Does an adverse rival report defeat a majority for the first event?](readings/exchange-verdict.json)
* [Dominance · Can one doctrine dominate after reports on both sides?](readings/exchange-dominance.json)

## Comparing interpretations

Does the observed affirmative testimony warrant assent to the reported event?

Use integer conditional frequencies per stated denominator. Prior weights are for the event and its negation. A yes licenses assent, here requiring posterior probability strictly above one half. Negative means withhold that assent, including ties. Treat multiple reports as one joint body of evidence for each comparison.

| Case | Claim to test | [Joint false report](readings/comparison-joint-false-report.json) | [Posterior comparison](readings/comparison-posterior-comparison.json) | [Conditional false alarm](readings/comparison-conditional-false-alarm.json) |
| --- | --- | --- | --- | --- |
| Prior 1 to 9. Hit 9 and alarm 1 out of 10. | Assent after one positive. | [yes](results/comparison-joint-false-report-revised.json) | [no](results/comparison-posterior-comparison-revised.json) | [no](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 9. Hit 10 and alarm 1 out of 10. | Assent after one positive. | [yes](results/comparison-joint-false-report-revised.json) | [yes](results/comparison-posterior-comparison-revised.json) | [no](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 99. Hit 10 and alarm 9 out of 1000. | Assent after one positive. | [yes](results/comparison-joint-false-report-revised.json) | [no](results/comparison-posterior-comparison-revised.json) | [yes](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 99. Hit 990 and alarm 9 out of 1000. | Assent after one positive. | [yes](results/comparison-joint-false-report-revised.json) | [yes](results/comparison-posterior-comparison-revised.json) | [yes](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 99. Hit 990 and alarm 15 out of 1000. | Assent after one positive. | [no](results/comparison-joint-false-report-revised.json) | [no](results/comparison-posterior-comparison-revised.json) | [no](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 95. Hit 9 and alarm 1 out of 10. Two conditionally independent positives. | Assent on those two reports together. | [yes](results/comparison-joint-false-report-revised.json) | [no](results/comparison-posterior-comparison-revised.json) | [yes](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 95. Same 9 and 1 out of 10. Three conditionally independent positives. | Assent on the three reports together. | [yes](results/comparison-joint-false-report-revised.json) | [yes](results/comparison-posterior-comparison-revised.json) | [yes](results/comparison-conditional-false-alarm-revised.json) |
| Prior 1 to 95. Same 9 and 1 out of 10. The three positives are exact copies of one report. | Assent on the three reports together. | [no](results/comparison-joint-false-report-revised.json) | [no](results/comparison-posterior-comparison-revised.json) | [no](results/comparison-conditional-false-alarm-revised.json) |

## Revisiting the inference

**Common ground** — Keep the comparison between event and error after hearing unanimous reports, with every witness equally reliable alone.

**Assumption under review** — Drop the assumption that distinct noncopied reports must be independent once we condition on occurrence or nonoccurrence.

| Case | Claim to test | [Independent posterior](readings/revision-independent-posterior.json) | [Independent alarm](readings/revision-independent-alarm.json) | [Posterior with common influence](readings/revision-posterior-with-common-influence.json) |
| --- | --- | --- | --- | --- |
| Prior odds 1 to 95. Given the event three witnesses independently report yes at nine tenths. Without it, nineteen occasions in twenty give independent alarm rates of one tenth. The remaining occasion synchronizes responses through shared enthusiasm with all yes one tenth of the time. We hear all yes. | Give the event a strict posterior majority. | [yes](results/revision-independent-posterior-pooled.json) | [yes](results/revision-independent-alarm-pooled.json) | [yes](results/revision-posterior-with-common-influence-results.json) |
| Same individual rates, hit process and observations. Without the event, half the occasions follow independent reporting and half have synchronized responses to common enthusiasm. The synchronized round is unanimously positive one time in ten. | Give the event a strict posterior majority. | [yes](results/revision-independent-posterior-pooled.json) | [yes](results/revision-independent-alarm-pooled.json) | [no](results/revision-posterior-with-common-influence-results.json) |

[Proposed reading](readings/reconsideration.json) — Apply the product rule only across draws independent under each hypothesis.

Three affirmative reports suffice privately here and fail in the crowd. A fresh audience can restore warrant.

**Limit** — The frequencies and strict threshold are experimental assumptions. Different mechanisms can change the outcome.

**Proofs** — [`many_groups`](results/reconsideration-many-groups.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [D. Gillies, A Bayesian Proof of a Humean Principle (1991)](../../sources/d-gillies-a-bayesian-proof-of-a-humean-principle-1991.json)
* [David Hume, An Enquiry concerning Human Understanding](../../sources/david-hume-an-enquiry-concerning-human-understanding-3.json)
* [J. H. Sobel, Hume’s Theorem on Testimony Sufficient to Establish a Miracle (1991)](../../sources/j-h-sobel-humes-theorem-on-testimony-sufficient-to-establish-a-miracle-1991.json)
* [John Earman, Bayes, Hume, Price, and Miracles (2002)](../../sources/john-earman-bayes-hume-price-and-miracles-2002.json)
* [John Earman, Hume’s Abject Failure (2000)](../../sources/john-earman-humes-abject-failure-2000.json)
* [Peter Millican, Hume, Miracles, and Probabilities](../../sources/peter-millican-hume-miracles-and-probabilities.json)
* [Richard Price, Four Dissertations (1767)](../../sources/richard-price-four-dissertations-1767.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
