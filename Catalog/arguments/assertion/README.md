# Heidegger · Assertion and practical interpretation

If a carpenter’s tool choices and reports always agree, can we tell which supports the other?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Assertion/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Assertion/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Assertion/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Assertion.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Interpretation in use](readings/original.json) | Handling has priority when both modes yield the correct answer for every job while linked and only handling still does so when the link is cut. No test using only the decisions attainable while linked can identify handling priority correctly for every set of correct starting decisions. | [`no_extensional_test`](results/original-no-extensional-test.json) |
| [Learning from a report](readings/contrast.json) | With the link active, both settings yield every correct decision and assertion, agreeing on every attainable answer. With the link cut, only handling remains complete in the workshop and only assertion remains complete in the manual. | [`reversal`](results/contrast-reversal.json) |

## Alternative assumptions

* [Does direct experience of unsuitable tools establish practical priority?](readings/alternatives.json)
* [Can two reports from the workshop settle which jobs a hammer will suit without revealing which skill came first?](readings/boundary.json)

## Related arguments

What licenses moving from a tool’s rejection to an assertion about its physical weight?

* [Known · When do all practical contrasts recover strict physical order?](readings/exchange-known.json)
* [Score · When does any one-score upper-bound representation exist?](readings/exchange-score.json)
* [Mass · Can the physical comparison with a successful tool decide all fit judgments for its job?](readings/exchange-mass.json)
* [Return · Does exact recovery of the weight order determine practical priority?](readings/exchange-return.json)

## Comparing interpretations

Has the transition lost the practical distinction needed to decide whether to keep using the tool?

Yes when at least two live situations indistinguishable to the recipient after the transition call for opposite decisions. No when the recipient can still determine the choice for every live situation. Use only the communicated content and specified background. By default the tool weighs 3 and the job limit could be 2 or 4. At or below the limit it fits, above the limit it must be exchanged. The worker knows how to decide beforehand.

| Case | Claim to test | [Declarative expression](readings/comparison-declarative-expression.json) | [Isolated measurement](readings/comparison-isolated-measurement.json) | [Recovering the judgment](readings/comparison-recovering-the-judgment.json) |
| --- | --- | --- | --- | --- |
| The partner observes the worker keep or replace the hammer as appropriate. | Infer loss. | [no](results/comparison-declarative-expression-grammar-cases.json) | [no](results/comparison-isolated-measurement-reading-cases.json) | [no](results/comparison-recovering-the-judgment-delivery-cases.json) |
| A complete declarative sentence says whether this hammer is too heavy for the current job. Both responses are transmitted correctly. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [no](results/comparison-isolated-measurement-reading-cases.json) | [no](results/comparison-recovering-the-judgment-delivery-cases.json) |
| A declarative assertion about the hammer specifies its physical weight alone. The job is unknown. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [yes](results/comparison-isolated-measurement-reading-cases.json) | [yes](results/comparison-recovering-the-judgment-delivery-cases.json) |
| The same sentence about heaviness is used as a deliberative warning about difficulty of wielding it. It is warranted and sent at both limits, even on the harder yet feasible job. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [no](results/comparison-isolated-measurement-reading-cases.json) | [yes](results/comparison-recovering-the-judgment-delivery-cases.json) |
| The team uses the same sentence about heaviness only as a practical verdict for exchange and sends an explicit all-clear otherwise. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [no](results/comparison-isolated-measurement-reading-cases.json) | [no](results/comparison-recovering-the-judgment-delivery-cases.json) |
| There is no sentence. An isolated reading on the scale gives physical weight alone and the limit remains unknown. | Infer loss. | [no](results/comparison-declarative-expression-grammar-cases.json) | [yes](results/comparison-isolated-measurement-reading-cases.json) | [yes](results/comparison-recovering-the-judgment-delivery-cases.json) |
| The job limit is publicly fixed at 2. Weights 2 and 3 are both live. The declarative report gives the physical weight alone. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [yes](results/comparison-isolated-measurement-reading-cases.json) | [no](results/comparison-recovering-the-judgment-delivery-cases.json) |
| Both default jobs remain live. Someone elsewhere receives both the physical weight report and the actual limit from the work order. The assertion itself concerns only the physical property. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [yes](results/comparison-isolated-measurement-reading-cases.json) | [no](results/comparison-recovering-the-judgment-delivery-cases.json) |
| As in relay but the relay omits the limit and there is no other way of learning it. | Infer loss. | [yes](results/comparison-declarative-expression-grammar-cases.json) | [yes](results/comparison-isolated-measurement-reading-cases.json) | [yes](results/comparison-recovering-the-judgment-delivery-cases.json) |

## Revisiting the inference

**Common ground** — Test the tool against the current task. A split in the appropriate choices matters even if the original words stay the same.

**Assumption under review** — Withdraw the assumption that the job stays fixed through uptake and that possible decoding alone measures the listener's practical access.

| Case | Claim to test | [Recipient](readings/revision-recipient.json) | [Isolated property](readings/revision-isolated-property.json) | [Current response](readings/revision-current-response.json) |
| --- | --- | --- | --- | --- |
| A weight 3 hammer and either limit 2 or 4. The worker sends the right practical verdict for the first job. Reassignment to either job is possible and announced. The recipient uses the transmitted verdict even after reassignment, without checking again. | There is a live change of job on which the recipient loses the practical distinction. | [no](results/revision-recipient-old.json) | [no](results/revision-isolated-property-old.json) | [yes](results/revision-current-response-compare.json) |
| Same jobs, report and announced reassignments. The recipient tests the hammer on the assigned work and uses an accurate practical check of weight against its current limit. | There is a live change of job on which the recipient loses the practical distinction. | [no](results/revision-recipient-old.json) | [no](results/revision-isolated-property-old.json) | [no](results/revision-current-response-compare.json) |

[Proposed reading](readings/reconsideration.json) — Recoverability of a transmitted judgment suffices for information about its original task. Use a response test to assess a change of task.

The informed listener can keep repeating an obsolete verdict. Updating the decision on current evidence avoids that specific failure.

**Limit** — An accurate response could come from a memorized procedure. It cannot establish full appropriation of a practice.

**Proofs** — [`unchanged`](results/reconsideration-unchanged.json)

## Sources

* [Eschen, Pinet and Sigayret, Consecutive-ones](../../sources/eschen-pinet-and-sigayret-consecutive-ones.json)
* [Hubert Dreyfus, Being-in-the-World](../../sources/hubert-dreyfus-being-in-the-world.json)
* [Hubert Dreyfus, The Return of the Myth of the Mental (2007)](../../sources/hubert-dreyfus-the-return-of-the-myth-of-the-mental-2007.json)
* [Martin Heidegger, Being and Time, trans. John Macquarrie and Edward Robinson (1962)](../../sources/martin-heidegger-being-and-time-trans-john-macquarrie-and-edward-robinson-1962.json)
* [Sacha Golob, Logic, Language and the Question of Method in Heidegger](../../sources/sacha-golob-logic-language-and-the-question-of-method-in-heidegger.json)
* [Santiago Rey, McDowell’s Unexpected Philosophical Ally (2012)](../../sources/santiago-rey-mcdowells-unexpected-philosophical-ally-2012.json)
* [Stephen Mulhall, Heidegger and Being and Time, 2nd ed](../../sources/stephen-mulhall-heidegger-and-being-and-time-2nd-ed.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
