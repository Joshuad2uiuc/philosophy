# The sorites · Where does the heap end?

When no one can say which grain makes a heap, is the boundary unsettled or simply unknown?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Sorites/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Sorites/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Sorites/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Sorites.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Agreement across sharpenings](readings/original.json) | There is a count i below n at which every reading classifies i grains as a nonheap and i + 1 grains as a heap if and only if all readings agree at every grain count. | [`unanimous_iff`](results/original-unanimous-iff.json) |
| [An unrecognizable transition](readings/contrast.json) | The actual reading has exactly one crossing among all counts. It starts below the specified endpoint, and at least one reading lacks a crossing there. | [`hidden_cut`](results/contrast-hidden-cut.json) |

## Alternative assumptions

* [Does disagreement about a heap’s boundary suffice to make a correct judgment unsafe?](readings/alternatives.json)
* [Does the grain after the first silence force a verdict?](readings/boundary.json)

## Related arguments

Can Chrysippus tell when to stop, if a judgment must also be known safe before he gives it?

* [Plain · Does failure to give a common transition exclude an actual transition?](readings/exchange-plain.json)
* [Fine · Test whether a true existential crossing claim requires one shared witness.](readings/exchange-fine.json)
* [Local · Which answers withstand any one neighboring change?](readings/exchange-local.json)
* [Once · Where do denials stop and what reply survives one further grain?](readings/exchange-once.json)
* [Iter · How does demanding safety of safety change both stopping points?](readings/exchange-iter.json)
* [Morning · Find a cold case where one is in no position to know it.](readings/exchange-morning.json)
* [Lift · When must a last eligible denial be one the speaker cannot know to be eligible?](readings/exchange-lift.json)
* [Up · Does an upward shift in usage alone erode the range of denials?](readings/exchange-up.json)
* [Select · Can a speaker abandon still eligible denials before the disputed point?](readings/exchange-select.json)

## Comparing interpretations

A single adjacent comparison can warrant a further denial without licensing the whole sequence.

Ask what must hold in every compatible use respecting the clear endpoints. Focused comparison of extremely similar counts can temporarily keep them together. A denial at a new time needs renewed warrant unless there is explicit agreement to preserve it. No indicates a failure of inference.

| Case | Claim to test | [Accepted classification](readings/comparison-accepted-classification.json) | [Attended similarity](readings/comparison-attended-similarity.json) | [Bounded change](readings/comparison-bounded-change.json) |
| --- | --- | --- | --- | --- |
| Two adjacent counts are saliently similar. It is accepted that the smaller makes no heap. | The larger makes no heap on this occasion. | [yes](results/comparison-accepted-classification-first.json) | [yes](results/comparison-attended-similarity-second.json) | [yes](results/comparison-bounded-change-third.json) |
| Two adjacent counts are saliently similar now. The smaller happens to make no heap. Nobody has agreed upon a verdict. | The larger makes no heap now. | [no](results/comparison-accepted-classification-first.json) | [yes](results/comparison-attended-similarity-second.json) | [yes](results/comparison-bounded-change-third.json) |
| It is accepted that a certain count makes no heap. The similarity to the next count goes unnoticed. | The next count also makes no heap. | [yes](results/comparison-accepted-classification-first.json) | [no](results/comparison-attended-similarity-second.json) | [no](results/comparison-bounded-change-third.json) |
| The smaller count makes no heap. There is no acceptance of this verdict or attention to the similarity. | The larger also makes no heap. | [no](results/comparison-accepted-classification-first.json) | [no](results/comparison-attended-similarity-second.json) | [no](results/comparison-bounded-change-third.json) |
| An intermediate count was correctly denied yesterday. The same speaker compares it with its successor today with no commitment to the old verdict. | The old denial is still true of that count. | [no](results/comparison-accepted-classification-first.json) | [no](results/comparison-attended-similarity-second.json) | [no](results/comparison-bounded-change-third.json) |
| Two occasions agree about the count they share. On each, the respective adjacent pair is judged alike. The initial count makes no heap. | The third count makes no heap on the second occasion. | [yes](results/comparison-accepted-classification-first.json) | [yes](results/comparison-attended-similarity-second.json) | [yes](results/comparison-bounded-change-third.json) |
| One fixed time and criterion, a definite nonheap below a definite heap. | At least one successive conditional fails. | [yes](results/comparison-accepted-classification-first.json) | [yes](results/comparison-attended-similarity-second.json) | [yes](results/comparison-bounded-change-third.json) |
| In a chain with two or more steps, each pair is separately judged alike on its own occasion. The endpoints remain clear. The expressed property stays the same through ellipsis. | All the denials can be chained to the endpoint. | [no](results/comparison-accepted-classification-first.json) | [no](results/comparison-attended-similarity-second.json) | [no](results/comparison-bounded-change-third.json) |

## Revisiting the inference

**Common ground** — When two adjacent options are the same for present purposes a denial for the lesser carries to the greater.

**Assumption under review** — Attention to the resemblance on its own makes the quantities alike for present purposes.

| Case | Claim to test | [Accepted classification](readings/revision-accepted-classification.json) | [Attended similarity](readings/revision-attended-similarity.json) | [Attended practical comparison](readings/revision-attended-practical-comparison.json) | [Practical comparison only](readings/revision-practical-comparison-only.json) |
| --- | --- | --- | --- | --- | --- |
| Two live amounts one grain apart receive equal attention. The lesser is insufficient. No shared commitment. Discriminating by hand costs three units for one of benefit. | The greater amount is insufficient. | [no](results/revision-accepted-classification-inherited.json) | [yes](results/revision-attended-similarity-inherited.json) | [yes](results/revision-attended-practical-comparison-test.json) | [yes](results/revision-practical-comparison-only-attention.json) |
| Again both amounts are live and their resemblance is considered privately. The lesser is insufficient. An automatic dispenser makes discrimination cost one unit for three of benefit. | The greater amount must also be insufficient. | [no](results/revision-accepted-classification-inherited.json) | [yes](results/revision-attended-similarity-inherited.json) | [no](results/revision-attended-practical-comparison-test.json) | [no](results/revision-practical-comparison-only-attention.json) |

[Proposed reading](readings/reconsideration.json) — A noticed comparison protects a pair only under the stated practical constraint.

Measuring by hand and using the automatic meter can support different inferences even when the two amounts are equally salient.

**Limit** — An unnoticed but costly live comparison separates the last two views. A simultaneous demand to protect every pair is incompatible with the endpoints.

**Proofs** — [`revised`](results/reconsideration-revised.json) · [`old_rule`](results/reconsideration-old-rule.json)

## Sources

* [Cicero, Academica](../../sources/cicero-academica.json)
* [Delia Graff Fara, Shifting Sands](../../sources/delia-graff-fara-shifting-sands.json)
* [Diana Raffman and Dominic Hyde, Sorites Paradox, Stanford Encyclopedia of Philosophy](../../sources/diana-raffman-and-dominic-hyde-sorites-paradox-stanford-encyclopedia-of-philosophy.json)
* [Jason Stanley, Context, Interest Relativity, and the Sorites](../../sources/jason-stanley-context-interest-relativity-and-the-sorites.json)
* [Kit Fine, Vagueness, Truth and Logic (1975)](../../sources/kit-fine-vagueness-truth-and-logic-1975.json)
* [Timothy Williamson, Imagination, Stipulation and Vagueness (1997)](../../sources/timothy-williamson-imagination-stipulation-and-vagueness-1997.json)
* [Timothy Williamson, Knowledge and Its Limits](../../sources/timothy-williamson-knowledge-and-its-limits.json)
* [Timothy Williamson, Vagueness](../../sources/timothy-williamson-vagueness.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
