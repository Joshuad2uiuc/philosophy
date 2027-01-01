# Hegel · Sense-certainty

Can the word now in an inscription refer to a particular night even when a reader cannot tell which night it was?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SenseCertainty/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SenseCertainty/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SenseCertainty/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SenseCertainty.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [What survives in words](readings/original.json) | The descriptions true on the chosen date single it out if and only if every rule preserving the stock always takes “now” written on that date to refer to it. Singling it out means that no other date satisfies all those descriptions. | [`identification`](results/original-identification.json) |
| [Reference supplied by context](readings/contrast.json) | The stored reading stays fixed at the writing time. Knowing whether it was night cannot always recover that time. Knowing the answer to each exact date question can. | [`memory_and_words`](results/contrast-memory-and-words.json) |

## Alternative assumptions

* [Can repeated readings distinguish playback from a stored reference without identifying the writing time?](readings/alternatives.json)
* [Can one writing interval explain opposite answers about night?](readings/boundary.json)

## Related arguments

Does the generality of “now” force a night inscription to refer to noon when reread?

* [New · Can an origin-blind reading preserve both reports?](readings/exchange-new.json)
* [Token · Can a reusable rule return the original moment while a reader cannot identify it?](readings/exchange-token.json)
* [Symmetric · When must every preserving general rule return o?](readings/exchange-symmetric.json)
* [Sequence · Does a convention respecting temporal succession have to keep the written night at noon?](readings/exchange-sequence.json)

## Comparing interpretations

A particular occasion may be available for a later inference even when its calendar date cannot be recovered from the words.

The disputed inference combines two true reports as premises about the occasion introduced by the first. It is warranted if any further predicate true of the second occasion may be attributed to the first under every history the evidence leaves open. No indicates absence of that guarantee.

| Case | Claim to test | [Unique date](readings/comparison-unique-date.json) | [Classification](readings/comparison-classification.json) | [Linked reference](readings/comparison-linked-reference.json) | [Actual reference](readings/comparison-actual-reference.json) |
| --- | --- | --- | --- | --- | --- |
| Only a night classification is given. Two separate nights are possible. | The reader can identify the date. | [no](results/comparison-unique-date-first.json) | [no](results/comparison-classification-second.json) | [no](results/comparison-linked-reference-third.json) | [no](results/comparison-actual-reference-fourth.json) |
| A new assertion at noon uses now again after the earlier inscription at night. | The new assertion can supply a premise about the original occasion. | [no](results/comparison-unique-date-first.json) | [no](results/comparison-classification-second.json) | [no](results/comparison-linked-reference-third.json) | [no](results/comparison-actual-reference-fourth.json) |
| The later use of then refers back to the original now in every live history, with two nights possible. | The premises may be combined. | [no](results/comparison-unique-date-first.json) | [yes](results/comparison-classification-second.json) | [yes](results/comparison-linked-reference-third.json) | [yes](results/comparison-actual-reference-fourth.json) |
| Two reports classify their respective dates as night. They in fact concern different nights. Each could concern either of those two nights for all the evidence shows. | The premises may be combined. | [no](results/comparison-unique-date-first.json) | [yes](results/comparison-classification-second.json) | [no](results/comparison-linked-reference-third.json) | [no](results/comparison-actual-reference-fourth.json) |
| Two unconnected reports in fact concern the same night. The evidence also fits different nights. | The premises may be combined. | [no](results/comparison-unique-date-first.json) | [yes](results/comparison-classification-second.json) | [no](results/comparison-linked-reference-third.json) | [yes](results/comparison-actual-reference-fourth.json) |
| Two successive uses of then each preserve the preceding reference in all live cases. Either of two nights could be the common date. | A predicate of the final occasion can be carried back to the first. | [no](results/comparison-unique-date-first.json) | [yes](results/comparison-classification-second.json) | [yes](results/comparison-linked-reference-third.json) | [yes](results/comparison-actual-reference-fourth.json) |
| Both reports carry the same reliable unique timestamp. | The premises may be combined. | [yes](results/comparison-unique-date-first.json) | [yes](results/comparison-classification-second.json) | [yes](results/comparison-linked-reference-third.json) | [yes](results/comparison-actual-reference-fourth.json) |

## Revisiting the inference

**Common ground** — A warranted reuse of an occasion for arbitrary predications requires its identity across the relevant links.

**Assumption under review** — A demonstrated link between two records suffices to identify their topic with the present of consultation.

| Case | Claim to test | [Linked reference](readings/revision-linked-reference.json) | [Actual reference](readings/revision-actual-reference.json) | [Further present link](readings/revision-further-present-link.json) | [Updated links](readings/revision-updated-links.json) |
| --- | --- | --- | --- | --- | --- |
| A register and inscription both indicate a meeting beginning at noon. It is noon. A trusted signal heard only at the start rules out every alternative current time. | The records can supply the premise that the meeting starts now. | [yes](results/revision-linked-reference-inherited.json) | [yes](results/revision-actual-reference-inherited.json) | [yes](results/revision-further-present-link-start.json) | [yes](results/revision-updated-links-final-tests.json) |
| Same records and actual noon. Without a timing signal the professor leaves open both noon and an earlier night as the current time. | The records alone warrant saying the meeting starts now. | [yes](results/revision-linked-reference-inherited.json) | [yes](results/revision-actual-reference-inherited.json) | [no](results/revision-further-present-link-start.json) | [no](results/revision-updated-links-final-tests.json) |

[Proposed reading](readings/reconsideration.json) — Carrying both reports into a present inference requires agreement on all jointly possible triples.

A signal can locate the professor in time and can additionally authenticate an ambiguous inscription. Those are separate achievements.

**Limit** — Composition assumes every pairing through a shared middle date is admissible. Further dependence would require richer evidence.

**Proofs** — [`application`](results/reconsideration-application.json) · [`final_return`](results/reconsideration-final-return.json)

## Sources

* [David Kaplan, Demonstratives, in Themes from Kaplan (1989)](../../sources/david-kaplan-demonstratives-in-themes-from-kaplan-1989.json)
* [G. W. F. Hegel, Phenomenology of Spirit (1807)](../../sources/g-w-f-hegel-phenomenology-of-spirit-1807.json)
* [John Perry, The Problem of the Essential Indexical (1979)](../../sources/john-perry-the-problem-of-the-essential-indexical-1979.json)
* [Kenneth R. Westphal, Hegel’s Phenomenological Method and Analysis of Consciousness](../../sources/kenneth-r-westphal-hegels-phenomenological-method-and-analysis-of-consciousness.json)
* [Ludwig Feuerbach, Towards a Critique of Hegel’s Philosophy (1839)](../../sources/ludwig-feuerbach-towards-a-critique-of-hegels-philosophy-1839.json)
* [Robert Brandom, A Pragmatist Semantic Reading of Hegel](../../sources/robert-brandom-a-pragmatist-semantic-reading-of-hegel.json)
* [Robert Brandom, Expressive vs. Explanatory Deflationism About Truth (2020 manuscript)](../../sources/robert-brandom-expressive-vs-explanatory-deflationism-about-truth-2020-manuscript.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
