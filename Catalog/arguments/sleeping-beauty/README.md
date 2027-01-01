# Elga and Lewis · Sleeping Beauty

Can betting settle whether Sleeping Beauty should give Heads one half or one third on waking?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SleepingBeauty/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SleepingBeauty/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SleepingBeauty/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SleepingBeauty.lean)

[Elga, Lewis and Pust](../../../Docs/SleepingBeauty.md)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [When fair odds apply](readings/original.json) | Consider the probabilities of Monday given tails, heads given Monday and heads upon waking without knowing the day. No weighting makes all three equal to one half. For each pair, some weighting makes both equal to one half. | [`minimal_conflict`](results/original-minimal-conflict.json) |
| [What the bets pay for](readings/contrast.json) | Some stake guarantees a strict loss in either outcome exactly when the number of winning settlements times the unit payout is less than the sum of the two settlement counts times the unit price. | [`book_iff`](results/contrast-book-iff.json) |

## Alternative assumptions

* [What changes if Beauty can buy only one later ticket?](readings/alternatives.json)
* [Does a half after hearing Monday imply a third on waking?](readings/boundary.json)

## Related arguments

If learning Monday raises the probability of Heads, does that show Beauty received news like a successful prophet’s advice?

* [Increase · Is the same increase diagnostic of either starting distribution?](readings/exchange-increase.json)
* [Reference · Would a rise from waking establish that trials receiving Monday news disproportionately favor Heads?](readings/exchange-reference.json)
* [Prophet · What outcome discrimination would permit departures from Sunday odds?](readings/exchange-prophet.json)
* [Dreams · What does learning of a waking today do?](readings/exchange-dreams.json)
* [Discard · Can Monday raise Heads exactly to chance?](readings/exchange-discard.json)
* [Preserve · Can Lewis’s increase occur with a fair dream prior?](readings/exchange-preserve.json)

## Comparing interpretations

Does the predicted future credence satisfy Reflection for the specified way of locating Beauty?

Yes means numerical agreement for each future answer that can occur. Conditional on each answer, the current Heads fraction in that group equals the reported value. Weights are HM, TM, TT in that order. A report is a prospective credence, not a wager. For a randomly selected encounter the calculation tests an extension of the principle. Normative applicability under suspected erasure remains open.

| Case | Claim to test | [Overall mean](readings/comparison-overall-mean.json) | [Mean by day](readings/comparison-mean-by-day.json) | [Conditional Reflection](readings/comparison-conditional-reflection.json) |
| --- | --- | --- | --- | --- |
| From Sunday predict the unannounced first waking. Weights (1,1,0), both answers 1/3. | The forecast satisfies Reflection. | [no](results/comparison-overall-mean-coarse.json) | [no](results/comparison-mean-by-day-calendar.json) | [no](results/comparison-conditional-reflection-value.json) |
| Same first waking, both answers 1/2. | The forecast satisfies Reflection. | [yes](results/comparison-overall-mean-coarse.json) | [yes](results/comparison-mean-by-day-calendar.json) | [yes](results/comparison-conditional-reflection-value.json) |
| From Sunday predict the answer after being told Monday. Weights (1,1,0), both answers 2/3. | The forecast satisfies Reflection. | [no](results/comparison-overall-mean-coarse.json) | [no](results/comparison-mean-by-day-calendar.json) | [no](results/comparison-conditional-reflection-value.json) |
| Select an awakening from pooled fair trials. Weights (1,1,1), every answer 1/3. | The forecast satisfies the numerical test. | [yes](results/comparison-overall-mean-coarse.json) | [no](results/comparison-mean-by-day-calendar.json) | [yes](results/comparison-conditional-reflection-value.json) |
| Select one awakening uniformly within each fair trial. Weights (2,1,1), every answer 1/3. | The forecast satisfies the numerical test. | [no](results/comparison-overall-mean-coarse.json) | [no](results/comparison-mean-by-day-calendar.json) | [no](results/comparison-conditional-reflection-value.json) |
| Weights (2,1,1). Reveal the day. Monday answers 2/3, Tuesday answer zero. | The forecast satisfies the numerical test. | [yes](results/comparison-overall-mean-coarse.json) | [yes](results/comparison-mean-by-day-calendar.json) | [yes](results/comparison-conditional-reflection-value.json) |
| Weights (1,1,1). Reveal the day. Monday answers 1/2, Tuesday answer zero. | The forecast satisfies the numerical test. | [yes](results/comparison-overall-mean-coarse.json) | [yes](results/comparison-mean-by-day-calendar.json) | [yes](results/comparison-conditional-reflection-value.json) |
| A forecast with imperfect future assessment. Weights (1,1,0). HM reports 2/3 and TM reports 1/3. | The forecast satisfies Reflection. | [yes](results/comparison-overall-mean-coarse.json) | [yes](results/comparison-mean-by-day-calendar.json) | [no](results/comparison-conditional-reflection-value.json) |

## Revisiting the inference

**Common ground** — Check the weighted contribution of prospective assessments against the probability at the standpoint being forecast.

**Assumption under review** — All relevant alternatives are occasions on which Beauty actually gives a report.

| Case | Claim to test | [Mean of speaking occasions](readings/revision-mean-of-speaking-occasions.json) | [Agreement by answer](readings/revision-agreement-by-answer.json) | [First waking](readings/revision-first-waking.json) | [Sunday alternatives](readings/revision-sunday-alternatives.json) |
| --- | --- | --- | --- | --- | --- |
| Sunday's chance is one half. Weight the two days equally and the two outcomes equally on each day. Every actual waking answer is one third. Include the potential conditional probability of Heads on the silent Heads Tuesday, namely one. | The weighted assessments recover Sunday's unconditioned chance. | [yes](results/revision-mean-of-speaking-occasions-actual-only.json) | [yes](results/revision-agreement-by-answer-actual-only.json) | [no](results/revision-first-waking-actual-only.json) | [yes](results/revision-sunday-alternatives-slots.json) |
| Same schedule and three actual answers. Discard the silent alternative and renormalize equally over the three waking occasions. | The weighted assessments recover Sunday's unconditioned chance. | [yes](results/revision-mean-of-speaking-occasions-actual-only.json) | [yes](results/revision-agreement-by-answer-actual-only.json) | [no](results/revision-first-waking-actual-only.json) | [no](results/revision-sunday-alternatives-slots.json) |

[Proposed reading](readings/reconsideration.json) — Distinguish calibration among speakers from recovering a prior across day and coin alternatives.

With equal day weights and one silent Heads possibility valued at certainty, three reports of one third recover one half. Their own mean stays one third.

**Limit** — The silent entry is a potential conditional assessment. No actual credence is attributed to an unconscious subject.

**Proofs** — [`actual_only`](results/reconsideration-actual-only.json) · [`exactness`](results/reconsideration-exactness.json)

## Sources

* [Self-locating belief and the Sleeping Beauty problem](../../epistemology/sleeping-beauty/elga-2000.json)
* [Sleeping Beauty: reply to Elga](../../epistemology/sleeping-beauty/lewis-2001.json)
* [Bas C. van Fraassen, Belief and the Will (1984)](../../sources/bas-c-van-fraassen-belief-and-the-will-1984.json)
* [Joseph Y. Halpern, Sleeping Beauty Reconsidered (2004 manuscript)](../../sources/joseph-y-halpern-sleeping-beauty-reconsidered-2004-manuscript.json)
* [Lennart Ackermans, Sleeping Beauty, Why Everyone Should Be a Thirder (2024 manuscript)](../../sources/lennart-ackermans-sleeping-beauty-why-everyone-should-be-a-thirder-2024-manuscript.json)
* [Mikaël Cozic, Imaging and Sleeping Beauty (2007)](../../sources/mikael-cozic-imaging-and-sleeping-beauty-2007.json)
* [Nick Bostrom, Sleeping Beauty and Self-Location, A Hybrid Model](../../sources/nick-bostrom-sleeping-beauty-and-self-location-a-hybrid-model.json)
* [Paul Bartha, How to Put Self-Locating Information in Its Place](../../sources/paul-bartha-how-to-put-self-locating-information-in-its-place.json)
* [Peter Grünwald and Joseph Y. Halpern, Updating Probabilities (2003)](../../sources/peter-grunwald-and-joseph-y-halpern-updating-probabilities-2003.json)
* [Simon M. Huttegger, In Defense of Reflection](../../sources/simon-m-huttegger-in-defense-of-reflection.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
