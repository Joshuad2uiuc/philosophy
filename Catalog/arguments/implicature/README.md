# Grice · Conversational implicature

When an editor says she read some reports, what entitles a listener to infer that she left one unread?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Implicature/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Implicature/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Implicature/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Implicature.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Limits on what the speaker can say](readings/original.json) | Hearing p rules out r if and only if every world w where both p and r hold passes this test. Some available alternative strictly stronger than p must hold in every world where p holds and the designated questions have the same answers as at w. | [`exclusion`](results/original-exclusion.json) |
| [Which stronger answers count](readings/contrast.json) | If the editor need not know whether she read both, the weak statement is compatible with her having read both. If she must know whether she read both, the weak statement is never licensed. | [`Reports.symmetry`](results/contrast-reports-symmetry.json) |

## Alternative assumptions

* [Can question-based relevance alone distinguish the two symmetric competitors?](readings/alternatives.json)
* [When can a hearer discard an alternative that would answer the question, even if the speaker knows no single stronger detail?](readings/boundary.json)

## Related arguments

Does placing a friend somewhere in southern France reveal that the speaker cannot name the town?

* [Literal · When can a speaker who must give a maximally informative supported answer give the region?](readings/exchange-literal.json)
* [Code · Can a truthful companion make the chosen distinction recoverable?](readings/exchange-code.json)
* [Action · Can a knowledgeable speaker use a broad reply?](readings/exchange-action.json)
* [Heard · When does the detour remain unresolved?](readings/exchange-heard.json)

## Comparing interpretations

When does a truthful regional reply establish that the speaker cannot warrant greater precision, and when might it reveal reluctance?

Conditional entailment given a nonempty set of explanations of the truthful answer. Normally the speaker is willing to help, knows the needs, can state a town or a road corridor when known, and can describe the detour directly without naming a location. Only individual town and corridor descriptions are literal refinements of the region on the menu. The direct visit advice can also apply out of region. Each of two southern corridors has both a near town and a far town. The regional reply normally leaves the detour and corridor unresolved. A town determines both. Accept partial knowledge including two towns on one road or two towns equally far away. Reluctance and ability denote separate conditions.

| Case | Claim to test | [Relevant refinements](readings/comparison-relevant-refinements.json) | [Decision alone](readings/comparison-decision-alone.json) | [Decision and useful clue](readings/comparison-decision-and-useful-clue.json) | [Preserve the primary answer](readings/comparison-preserve-the-primary-answer.json) |
| --- | --- | --- | --- | --- | --- |
| The ordinary itinerary. Both parties seek a manageable detour. The speaker gives the region. | The speaker cannot warrant any single town. | [yes](results/comparison-relevant-refinements-town.json) | [yes](results/comparison-decision-alone-town.json) | [yes](results/comparison-decision-and-useful-clue-town.json) | [yes](results/comparison-preserve-the-primary-answer-recheck.json) |
| Same exchange. A direct near or far answer would suffice. A town name might be unwarranted even when direct advice can be given. | The speaker cannot settle whether to visit. | [no](results/comparison-relevant-refinements-choices.json) | [yes](results/comparison-decision-alone-choices.json) | [yes](results/comparison-decision-and-useful-clue-choices.json) | [yes](results/comparison-preserve-the-primary-answer-recheck.json) |
| They need only the region. The same words settle the issue. Precise names remain available. | The speaker cannot warrant a town name. | [no](results/comparison-relevant-refinements-exceptions.json) | [no](results/comparison-decision-alone-exceptions.json) | [no](results/comparison-decision-and-useful-clue-exceptions.json) | [no](results/comparison-preserve-the-primary-answer-recheck.json) |
| The visit remains the final decision. Both understand that the traveler could use the corridor to choose a local directory to check next. No separate request for this clue is made. | The speaker cannot settle which corridor. | [yes](results/comparison-relevant-refinements-choices.json) | [no](results/comparison-decision-alone-choices.json) | [yes](results/comparison-decision-and-useful-clue-choices.json) | [yes](results/comparison-preserve-the-primary-answer-recheck.json) |
| Only the yes or no detour matters. Neither party can use corridor information for anything else, and either corridor leaves both answers possible. | The speaker cannot settle which corridor. | [no](results/comparison-relevant-refinements-choices.json) | [no](results/comparison-decision-alone-choices.json) | [no](results/comparison-decision-and-useful-clue-choices.json) | [no](results/comparison-preserve-the-primary-answer-recheck.json) |
| The only goal is a detour decision. A shared use of these regional words successfully communicates that the detour is short. | The speaker cannot warrant a town name. | [no](results/comparison-relevant-refinements-exceptions.json) | [no](results/comparison-decision-alone-exceptions.json) | [no](results/comparison-decision-and-useful-clue-exceptions.json) | [no](results/comparison-preserve-the-primary-answer-recheck.json) |
| An equipment limit allows only sending a region. Both know this. There is no signal beyond these words. | The speaker cannot warrant a town name. | [no](results/comparison-relevant-refinements-exceptions.json) | [no](results/comparison-decision-alone-exceptions.json) | [no](results/comparison-decision-and-useful-clue-exceptions.json) | [no](results/comparison-preserve-the-primary-answer-recheck.json) |
| The original need is unmet. The speaker is known to know the town, and can freely provide it. Willingness is now open. The parties recognize that learning whether the speaker is reluctant would matter. | The speaker is unwilling to supply the needed detail. | [yes](results/comparison-relevant-refinements-motive.json) | [yes](results/comparison-decision-alone-motive.json) | [yes](results/comparison-decision-and-useful-clue-motive.json) | [yes](results/comparison-preserve-the-primary-answer-recheck.json) |
| Retain the known town and open willingness. The equipment limit permits only the region. | The speaker is unwilling to supply the detail. | [no](results/comparison-relevant-refinements-motive.json) | [no](results/comparison-decision-alone-motive.json) | [no](results/comparison-decision-and-useful-clue-motive.json) | [no](results/comparison-preserve-the-primary-answer-recheck.json) |

## Revisiting the inference

**Common ground** — Keep the purpose public, the speaker helpful and the literal information warranted. Test each conclusion against every evidential state compatible with the reply.

**Assumption under review** — Drop the requirement that help settle a final answer. An intermediate lead can matter while success remains uncertain.

| Case | Claim to test | [Literal detail](readings/revision-literal-detail.json) | [Final answer](readings/revision-final-answer.json) | [Helpful clue](readings/revision-helpful-clue.json) | [Possible errand](readings/revision-possible-errand.json) |
| --- | --- | --- | --- | --- | --- |
| The traveler needs petrol now. The speaker points out a known nearby garage as the sole lead. The only relevant use is getting petrol from it now. No further knowledge of its hours or stock is granted. | The speaker allows a single possibility in which the garage is both open and stocked. | [no](results/revision-literal-detail-divided.json) | [yes](results/revision-final-answer-uncertain.json) | [no](results/revision-helpful-clue-lead-alone.json) | [yes](results/revision-possible-errand-leads.json) |
| The same purpose and answer. Allow uncertainty about whether fuel remains even if the garage is open. | The speaker has evidence that guarantees the garage is open and stocked. | [no](results/revision-literal-detail-divided.json) | [no](results/revision-final-answer-open-case.json) | [no](results/revision-helpful-clue-lead-alone.json) | [no](results/revision-possible-errand-leads.json) |

[Proposed reading](readings/reconsideration.json) — A suggestion relevant only as a source of petrol requires a live joint possibility. Evidence from omission depends separately on what detail was requested.

The garage can be relevant without certainty. A mere ignorance rule can instead disallow certainty, or permit a lead known to be useless.

**Limit** — The sole purpose and known location are stipulated. Availability, access and other practical obstacles are outside the two features.

**Proofs** — [`return_case`](results/reconsideration-return-case.json)

## Sources

* [Danny Fox and Roni Katzir, On the Characterization of Alternatives (2010 manuscript)](../../sources/danny-fox-and-roni-katzir-on-the-characterization-of-alternatives-2010-manuscript.json)
* [H. P. Grice, Logic and Conversation (1975)](../../sources/h-p-grice-logic-and-conversation-1975.json)
* [Jon Scott Stevens, Anton Benz, Sebastian Reuße and Ralf Klabunde, Pragmatic Question Answering, A Game-Theoretic Approach (2016)](../../sources/jon-scott-stevens-anton-benz-sebastian-reusse-and-ralf-klabunde-pragmatic-question.json)
* [Robert van Rooy, Conversational Implicatures and Communication Theory](../../sources/robert-van-rooy-conversational-implicatures-and-communication-theory.json)
* [Robyn Carston, Informativeness, Relevance and Scalar Implicature](../../sources/robyn-carston-informativeness-relevance-and-scalar-implicature.json)
* [Tue Trinh and Andreas Haida, Some Constraints on the Derivation of Alternatives](../../sources/tue-trinh-and-andreas-haida-some-constraints-on-the-derivation-of-alternatives.json)
* [Yo Matsumoto, The Conversational Condition on Horn Scales (1995)](../../sources/yo-matsumoto-the-conversational-condition-on-horn-scales-1995.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
