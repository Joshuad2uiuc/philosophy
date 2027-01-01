# Williamson · The argument against luminosity

Can you know you feel cold in the last cold moment if your confidence barely changes when the feeling ends?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Luminosity/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Luminosity/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Luminosity/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Luminosity.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A margin for knowledge](readings/original.json) | The condition holds at some stage before n and fails at the very next stage. At the earlier of those two stages the subject neither knows that the condition holds nor is in a position to know it. | [`countercase`](results/original-countercase.json) |
| [When belief ends with the feeling](readings/contrast.json) | Cold gives way to warmth while confidence drops one unit per step. Knowledge is factive, ability to know yields knowledge, and every cold moment is known to be cold. Nearby beliefs are safe, yet knowledge fails to ensure cold at the next step or at every nearby step whose confidence is at most one unit lower. | [`berker_model`](results/contrast-berker-model.json) |

## Alternative assumptions

* [How much mismatch can the two belief and feeling cutoffs tolerate?](readings/alternatives.json)
* [When can nearby mistakes defeat luminosity despite perfect alignment on the actual morning?](readings/boundary.json)

## Related arguments

If feeling cold and outright belief end together, can the practical use of the remaining confidence still defeat knowledge?

* [Morning · Locate a cold case immediately before warmth where both knowledge and access fail.](readings/exchange-morning.json)
* [Aligned · Can the final cold case remain known without nearby false belief?](readings/exchange-aligned.json)
* [Shared · When is the margin valid for every factive profile at a fixed pattern of reliance?](readings/exchange-shared.json)
* [Use · Does warranted practical use carry the inference all the way to loss of access?](readings/exchange-use.json)
* [Act · Can the same behavior support different verdicts of practical safety?](readings/exchange-act.json)
* [Any · Does some practical reliance on a false premise defeat safety when menus rotate?](readings/exchange-any.json)
* [Twin · Can the margin survive when actual next behavior is uninformative?](readings/exchange-twin.json)
* [Defense · Must cold continue after every knowledge case even when the next action changes?](readings/exchange-defense.json)

## Comparing interpretations

Does a nearby error defeat the indicated route to knowledge at the last cold instant?

Yes requires that the listed error rules out the specified knowledge via a necessary condition. All comparison cases are near in time, question and confidence unless noted. Count sufficiently similar grounds for ordinary discriminative judgments. For basic avowals of feeling, allow the state itself to warrant a true judgment. A no leaves the issue unsettled. For position to know under full attention, all available routes must be blocked.

| Case | Claim to test | [Similar procedures](readings/comparison-similar-procedures.json) | [Exact grounds](readings/comparison-exact-grounds.json) | [Ground by route](readings/comparison-ground-by-route.json) |
| --- | --- | --- | --- | --- |
| The next warm instant brings a false belief by exactly the same fallible discriminative method and on the same signal. | Rule out knowledge by this method at the cold instant. | [yes](results/comparison-similar-procedures-procedures.json) | [yes](results/comparison-exact-grounds-grounds.json) | [yes](results/comparison-ground-by-route-mixed.json) |
| Both judgments use the same discrimination rule, with distinct input signals stipulated sufficiently close in every relevant underlying respect. The second is false. | Rule out knowledge by this route. | [yes](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [yes](results/comparison-ground-by-route-mixed.json) |
| The first judgment uses immediate self-expression. Explicit inference from testimony supplies the only later false belief. | Rule out the earlier immediate knowledge. | [no](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [no](results/comparison-ground-by-route-mixed.json) |
| A discrimination rule supports the true judgment. No admitted comparison contains any error. | Rule out knowledge for failure of safety. | [no](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [no](results/comparison-ground-by-route-mixed.json) |
| A basic avowal expresses present cold. In the undetectably similar next instant, the speaker falsely self-ascribes cold without switching procedures or explicitly inferring it. | Rule out knowledge at the cold instant. | [yes](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [no](results/comparison-ground-by-route-mixed.json) |
| A true judgment is based on classification of a feeling by a fallible sign. The same procedure misclassifies an indistinguishable sign at the next warm instant. | Rule out knowledge by classification. | [yes](results/comparison-similar-procedures-procedures.json) | [yes](results/comparison-exact-grounds-grounds.json) | [yes](results/comparison-ground-by-route-mixed.json) |
| The discrimination in same exhausts all routes available to a fully attentive subject. | Deny a position to know at the cold instant. | [yes](results/comparison-similar-procedures-procedures.json) | [yes](results/comparison-exact-grounds-grounds.json) | [yes](results/comparison-ground-by-route-mixed.json) |
| The same discrimination and its error remain. Independently, basic expression as in counterfeit is available with that apparent counterpart. The two exhausting routes are both attended. | Deny a position to know at this instant. | [yes](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [no](results/comparison-ground-by-route-mixed.json) |
| The failed discrimination and a separate route with no nearby error exhaust the attentive subject’s possibilities. | Deny a position to know. | [no](results/comparison-similar-procedures-procedures.json) | [no](results/comparison-exact-grounds-grounds.json) | [no](results/comparison-ground-by-route-mixed.json) |

## Revisiting the inference

**Common ground** — A genuine risk of error for the relevant belief can defeat knowledge. Passing the restriction alone does not suffice for knowledge.

**Assumption under review** — Drop the presumption that the only relevant error is renewed assent to the same proposition.

| Case | Claim to test | [Procedure](readings/revision-procedure.json) | [Ground by route](readings/revision-ground-by-route.json) | [Continuing vehicle](readings/revision-continuing-vehicle.json) |
| --- | --- | --- | --- | --- |
| A numerical guess affirms that 193 and 245 sum to 438. Nearby the same vehicle would instead express the guess 338. | Treat the comparison as defeating knowledge on that occasion. | [no](results/revision-procedure-old.json) | [no](results/revision-ground-by-route-old.json) | [yes](results/revision-continuing-vehicle-verdict.json) |
| Feeling cold itself supplies a true phenomenal belief of cold. At the next warm instant the same vehicle instead expresses the true belief that Davis no longer feels cold. | Treat the comparison as defeating knowledge through this belief. | [no](results/revision-procedure-old.json) | [no](results/revision-ground-by-route-old.json) | [no](results/revision-continuing-vehicle-verdict.json) |

[Proposed reading](readings/reconsideration.json) — For a designated belief compare the truth of the contents it would carry across nearby cases.

A different guess can be wrong. An accurate change of phenomenal belief leaves the margin unforced.

**Limit** — Matching a vehicle across changes of content is a substantive assumption.

**Proofs** — [`returned`](results/reconsideration-returned.json)

## Sources

* [Amia Srinivasan, Are We Luminous?](../../sources/amia-srinivasan-are-we-luminous.json)
* [Brian Weatherson, Luminous Margins](../../sources/brian-weatherson-luminous-margins.json)
* [Drew Johnson, Disjunctive Luminosity](../../sources/drew-johnson-disjunctive-luminosity.json)
* [Selim Berker, Luminosity Regained (2008)](../../sources/selim-berker-luminosity-regained-2008.json)
* [Timothy Williamson, Knowledge and Its Limits](../../sources/timothy-williamson-knowledge-and-its-limits.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
