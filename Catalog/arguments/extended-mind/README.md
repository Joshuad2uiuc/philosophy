# Clark and Chalmers · The extended mind

Does Otto already believe the museum is on 53rd Street if his notebook guides him like Inga’s memory but responds differently to correction?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ExtendedMind/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ExtendedMind/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ExtendedMind/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ExtendedMind.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [How the address guides action](readings/original.json) | Otto believes the address is 53 with entry 53, but with entry 51 he believes it is 51 and lacks the belief that it is 53. His internal state is identical in both cases, so internal state alone does not determine belief. Entry 53 guides him to 53, and without the notebook he has no guiding answer. | [`twins`](results/original-twins.json) |
| [How earlier learning interferes](readings/contrast.json) | For any recorded street number, two such rules disagree about whether Otto believes that number is the address. | [`rival_verdicts`](results/contrast-rival-verdicts.json) |

## Alternative assumptions

* [Does comparing Otto with two internal memories change the interference objection?](readings/alternatives.json)
* [Does updating more successfully than an internal memory suffice for the Twin Otto argument?](readings/boundary.json)

## Related arguments

Does an external record preserve Otto’s belief when the same street could have been supplied by a different writer?

* [Guidance · When does current guidance force attribution of the initial n?](readings/exchange-guidance.json)
* [Withdraw · Does removing endorsement detect every case in which the entered record survives?](readings/exchange-withdraw.json)
* [Trace · Which histories transfer the prior attribution of n under the stricter fourth feature?](readings/exchange-trace.json)
* [Disable · Does dependence under some permitted intervention identify the actual source?](readings/exchange-disable.json)
* [Retained · Does the origin at the consulted device agree with preservation of every possible input there?](readings/exchange-retained.json)
* [Restored · Is the original belief compelled after recovery, or if only a remote backup survives?](readings/exchange-restored.json)
* [Conditional · Can a comparison of 53 with 54 reveal actual source when the source may depend on the number?](readings/exchange-conditional.json)

## Comparing interpretations

Does the notebook comparison warrant attributing a specific belief before retrieval, including when its user delegated updates?

Yes means the attribution follows on every assignment satisfying the proposed parity rule and Inga anchors. No withholds it. Unless specified each record is outside, habitually used, readily accessible and automatically accepted when consulted. Transparent means access feels direct. Assume no competing entry. A standing instruction can commit the agent to treating an update on an identified question as settled before checking it. Choosing to look up an answer when needed is weaker.

| Case | Claim to test | [Prior acceptance](readings/comparison-prior-acceptance.json) | [Transparent consultation](readings/comparison-transparent-consultation.json) | [Authorized settlement](readings/comparison-authorized-settlement.json) |
| --- | --- | --- | --- | --- |
| Otto recorded 53 because he accepted it. Use is transparent. | He already believes 53. | [yes](results/comparison-prior-acceptance-self-case.json) | [yes](results/comparison-transparent-consultation-self-case.json) | [yes](results/comparison-authorized-settlement-self-case.json) |
| Same inside as Otto. The mistaken endorsed record is 51 and access is transparent. | He already believes 51. | [yes](results/comparison-prior-acceptance-self-case.json) | [yes](results/comparison-transparent-consultation-self-case.json) | [yes](results/comparison-authorized-settlement-self-case.json) |
| Otto entered 53 because he believed it. He notices reading the page despite routine ease. | He already believes 53. | [yes](results/comparison-prior-acceptance-self-case.json) | [no](results/comparison-transparent-consultation-self-case.json) | [yes](results/comparison-authorized-settlement-self-case.json) |
| A standing instruction makes the assistant's latest update on this museum binding on entry. The assistant supplies 53, never considered individually. Use is transparent. | Otto already believes 53. | [no](results/comparison-prior-acceptance-delegation.json) | [yes](results/comparison-transparent-consultation-delegation.json) | [yes](results/comparison-authorized-settlement-delegation.json) |
| Same authorized update, but using the notebook feels like consulting a separate source. | Otto already believes 53. | [no](results/comparison-prior-acceptance-delegation.json) | [no](results/comparison-transparent-consultation-delegation.json) | [yes](results/comparison-authorized-settlement-delegation.json) |
| Updates were authorized only for restaurant locations. The assistant also enters the unconsidered museum address 53. Use is transparent. | Otto already believes 53. | [no](results/comparison-prior-acceptance-delegation.json) | [yes](results/comparison-transparent-consultation-delegation.json) | [no](results/comparison-authorized-settlement-delegation.json) |
| An unconsidered, unassigned entry 53 in Olivia's efficient directory. Use is transparent but she decided only to consult it when needed. | She already believes 53, supplying a prior belief for a preservation account. | [no](results/comparison-prior-acceptance-network.json) | [yes](results/comparison-transparent-consultation-network.json) | [no](results/comparison-authorized-settlement-network.json) |
| As in delegated but the only copy is permanently unavailable. | Otto already believes 53 by this comparison. | [no](results/comparison-prior-acceptance-unavailable.json) | [no](results/comparison-transparent-consultation-unavailable.json) | [no](results/comparison-authorized-settlement-unavailable.json) |

## Revisiting the inference

**Common ground** — Use parity with ordinary memory for a settled standing guide to action.

**Assumption under review** — The stored answer is the only candidate record on the topic.

| Case | Claim to test | [Past acceptance](readings/revision-past-acceptance.json) | [Delegation](readings/revision-delegation.json) | [Resolved guidance](readings/revision-resolved-guidance.json) |
| --- | --- | --- | --- | --- |
| Otto endorsed 53. His appointed assistant adds a binding correction to 51 on this topic. Both pages remain readable and are individually eligible. An existing rule consults both and follows the correction whenever he plans a visit. | Before consultation parity warrants a settled standing answer of 51. | [no](results/revision-past-acceptance-separate.json) | [yes](results/revision-delegation-separate.json) | [yes](results/revision-resolved-guidance-probes.json) |
| The same two available records are individually eligible. There is no precedence rule. Either record can be consulted alone and automatically guide the visit. | Before consultation parity warrants a settled standing answer of 51. | [no](results/revision-past-acceptance-separate.json) | [yes](results/revision-delegation-separate.json) | [no](results/revision-resolved-guidance-probes.json) |

[Proposed reading](readings/reconsideration.json) — A unique answer must be credited on each route that can govern a visit. At least one route must be present.

A rule giving the correction priority suffices even with the obsolete page intact. Either page controlling the visit can defeat a forced answer.

**Limit** — Possible controllers are inputs. Coordination may settle a practical answer without settling every attribution of belief.

**Proofs** — [`separate`](results/reconsideration-separate.json) · [`single_page`](results/reconsideration-single-page.json)

## Sources

* [Andy Clark and David J. Chalmers, The Extended Mind (1998)](../../sources/andy-clark-and-david-j-chalmers-the-extended-mind-1998.json)
* [Daniel Weiskopf, Patrolling the Mind’s Boundaries (2008)](../../sources/daniel-weiskopf-patrolling-the-minds-boundaries-2008.json)
* [Giulia Piredda and Michele Di Francesco, Overcoming the Past-endorsement Criterion (2020)](../../sources/giulia-piredda-and-michele-di-francesco-overcoming-the-past-endorsement-criterion.json)
* [Jesper Kallestrup, Digitally Extended Knowledge](../../sources/jesper-kallestrup-digitally-extended-knowledge.json)
* [Joseph Y. Halpern, A Modification of the Halpern–Pearl Definition of Causality (2015)](../../sources/joseph-y-halpern-a-modification-of-the-halpernpearl-definition-of-causality-2015.json)
* [Miriam Kyselo and Sven Walter, The Extended Mind Thesis and the Causal Role of Beliefs, A Response to Weiskopf](../../sources/miriam-kyselo-and-sven-walter-the-extended-mind-thesis-and-the-causal-role-of.json)
* [Nikolaj Pedersen and Jens Christian Bjerring, Extended Knowledge Overextended?](../../sources/nikolaj-pedersen-and-jens-christian-bjerring-extended-knowledge-overextended.json)
* [Robert D. Rupert, Challenges to the Hypothesis of Extended Cognition (2004)](../../sources/robert-d-rupert-challenges-to-the-hypothesis-of-extended-cognition-2004.json)
* [Sven Walter, Cognitive Extension](../../sources/sven-walter-cognitive-extension.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
