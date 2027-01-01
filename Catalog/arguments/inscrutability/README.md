# Quine · Inscrutability of reference

If one gesture points to a rabbit’s ear and another to its tail, can two different translations justify counting just one?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Inscrutability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Inscrutability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Inscrutability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Inscrutability.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Translating sameness along with the noun](readings/original.json) | Agreement holds for every old interpretation that treats sameness as identity if and only if both conditions hold. Every old object has a representative, and two representatives count as the same exactly when they map to the same object. | [`uniform_iff`](results/original-uniform-iff.json) |
| [What goes wrong with literal identity](readings/contrast.json) | Grouping by rabbit preserves every formula’s truth for every assignment of parts mapped to rabbits. The rabbit reading treats the gestures as picking out the same object and rejects a count of at least two objects of the indicated kind. Literal identity of parts reverses both answers. Grouping the parts also rejects the count. | [`rabbit_test`](results/contrast-rabbit-test.json) |

## Alternative assumptions

* [Can two gesture reports agree separately but conflict as a pair?](readings/alternatives.json)
* [Do locally equivalent manuals agree when we identify an animal again?](readings/boundary.json)

## Related arguments

Does an ear and tail counting as one rabbit preserve ordinary judgments about a white ear?

* [Contrast · Does a white ear imply a white rabbit under the proposed shared extension?](readings/exchange-contrast.json)
* [Single · Can changing sameness alone preserve both a white ear and no white rabbit?](readings/exchange-single.json)
* [Adjective · Does contextual color alone prevent every spurious white rabbit?](readings/exchange-adjective.json)
* [Nominal · Does matching both terms to one grouping recover the two intended compound tests?](readings/exchange-nominal.json)
* [Tagged · Can one manual count a single rabbit, recognize a white ear but no white rabbit, and distinguish joint from separate witnesses?](readings/exchange-tagged.json)

## Comparing interpretations

Is this manual still a candidate for best interpretation?

Require agreement on the stated observations. Of those manuals retain each for which none does at least as well on both components and better on at least one. Pairs give independent eligibility scores for the noun and the sameness expression, higher is better. Without a stated exchange rate the scores supply only comparative judgments.

| Case | Claim to test | [Preserved responses](readings/comparison-preserved-responses.json) | [Fixed scales](readings/comparison-fixed-scales.json) | [Comparative ranks](readings/comparison-comparative-ranks.json) |
| --- | --- | --- | --- | --- |
| The manual treats each part as a separate individual with literal identity where two gestures indicate one rabbit. It does better on both eligibility measures. | Keep that manual. | [no](results/comparison-preserved-responses-literal.json) | [no](results/comparison-fixed-scales-literal.json) | [no](results/comparison-comparative-ranks-literal.json) |
| Translate identity as belonging to one rabbit and coordinate all remaining vocabulary. Both manuals are equally eligible in each respect. | Keep the part manual. | [yes](results/comparison-preserved-responses-group.json) | [yes](results/comparison-fixed-scales-group.json) | [yes](results/comparison-comparative-ranks-group.json) |
| Two coordinated manuals fit. The whole interpretation scores (3,2), the part interpretation (1,2). | Keep the part manual. | [yes](results/comparison-preserved-responses-noun.json) | [no](results/comparison-fixed-scales-noun.json) | [no](results/comparison-comparative-ranks-noun.json) |
| The whole scores (3,1) and the part scores (1,2) with perfect fit. | Keep the part manual. | [yes](results/comparison-preserved-responses-trade.json) | [yes](results/comparison-fixed-scales-trade.json) | [yes](results/comparison-comparative-ranks-trade.json) |
| The manuals from noun each report both terms equally eligible inside their own translated theories. External scores remain unchanged. | Keep the part manual. | [yes](results/comparison-preserved-responses-internal.json) | [no](results/comparison-fixed-scales-internal.json) | [no](results/comparison-comparative-ranks-internal.json) |
| Two complete interpretations exchanged by a symmetry preserve all best scores and every sentence. | Keep the image under symmetry. | [yes](results/comparison-preserved-responses-mirror.json) | [yes](results/comparison-fixed-scales-mirror.json) | [yes](results/comparison-comparative-ranks-mirror.json) |
| Three fully coordinated manuals score (0,4), (4,0) and (1,1). | Keep the third manual. | [yes](results/comparison-preserved-responses-middle.json) | [no](results/comparison-fixed-scales-middle.json) | [yes](results/comparison-comparative-ranks-middle.json) |
| Three fully coordinated manuals score (0,4), (4,0) and (2,2). | Keep the third manual. | [yes](results/comparison-preserved-responses-line.json) | [yes](results/comparison-fixed-scales-line.json) | [yes](results/comparison-comparative-ranks-line.json) |

## Revisiting the inference

**Common ground** — Retain a coordinated manual when it fits the specified common response test and survives the given ranking.

**Assumption under review** — Every elicited individual assent is part of a stable community response.

| Case | Claim to test | [Agreement](readings/revision-agreement.json) | [Ordinal eligibility](readings/revision-ordinal-eligibility.json) | [Matched comparisons](readings/revision-matched-comparisons.json) |
| --- | --- | --- | --- | --- |
| Tied grades and complete agreement on the older trials. An additional poor view gets assent only from a witness who recently spotted a rabbit. Matched controls without that private information withhold assent as the manual predicts. | Keep the manual under the common response criterion. | [no](results/revision-agreement-raw.json) | [no](results/revision-ordinal-eligibility-raw.json) | [yes](results/revision-matched-comparisons-revised.json) |
| Same agreement and grades. With the local rabbit-fly visible all informants consistently assent on this poor view. The manual predicts no assent. There is no independent variation in knowledge of that clue. | Keep the manual under the same common response criterion. | [no](results/revision-agreement-raw.json) | [no](results/revision-ordinal-eligibility-raw.json) | [no](results/revision-matched-comparisons-revised.json) |

[Proposed reading](readings/reconsideration.json) — Require exact fit after omitting marked private trials only when another informant or session supplies an unmarked response to the same stimulation.

A recent glimpse may be controlled. A shared response to the rabbit-fly survives any marking scheme of this kind.

**Limit** — The marker and equivalence of stimuli must be independently warranted. No estimate of the community disposition from a sample follows.

**Proofs** — [`ranking`](results/reconsideration-ranking.json) · [`unchanged`](results/reconsideration-unchanged.json)

## Sources

* [David Lewis, Putnam’s Paradox](../../sources/david-lewis-putnams-paradox.json)
* [Gareth Evans, Identity and Predication (1975)](../../sources/gareth-evans-identity-and-predication-1975.json)
* [Hartry Field, Quine and the Correspondence Theory (1974)](../../sources/hartry-field-quine-and-the-correspondence-theory-1974.json)
* [J. Robert G. Williams, Eligibility and Inscrutability](../../sources/j-robert-g-williams-eligibility-and-inscrutability.json)
* [Jerry Fodor, The Elm and the Expert](../../sources/jerry-fodor-the-elm-and-the-expert.json)
* [Robert Williams, Gavagai Again, manuscript (2007)](../../sources/robert-williams-gavagai-again-manuscript-2007.json)
* [W. V. Quine, Ontological Relativity and Other Essays (1969)](../../sources/w-v-quine-ontological-relativity-and-other-essays-1969.json)
* [W. V. Quine, Ontological Relativity, Journal of Philosophy 65 (1968)](../../sources/w-v-quine-ontological-relativity-journal-of-philosophy-65-1968.json)
* [W. V. Quine, Word and Object (1960)](../../sources/w-v-quine-word-and-object-1960.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
