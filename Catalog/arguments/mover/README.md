# Nāgārjuna · The mover moves

If we count two acts of going, do we have to count two walkers?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Mover/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Mover/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Mover/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Mover.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [From two goings to two goers](readings/original.json) | Each actor takes part in at most one episode if and only if the following holds for every route. If the route has at least two episodes and each has an actor, it contains two distinct episodes with different actors. | [`counting_exact`](results/original-counting-exact.json) |
| [One person in several roles](readings/contrast.json) | Every episode on the route has an agent. The route and the walker can each lose a recorded episode and still have one left. No two episodes on that route involve distinct walkers. | [`double_without_two`](results/contrast-double-without-two.json) |

## Alternative assumptions

* [Do distinct goings require distinct people when a person can exercise several powers?](readings/alternatives.json)
* [Could a person be there before walking without already being a mover?](readings/boundary.json)

## Related arguments

Does the doubling of going apply to sight when sight is a means used by a seer?

* [Motion count · No agent has residual active standing, although each designated mover allows ordinary predication.](readings/exchange-motion-count.json)
* [Presented · No active sight can retain a presented object after withdrawal of the predicated act.](readings/exchange-presented.json)
* [Objects · Two objects seen by one subject imply two acts by that subject.](readings/exchange-objects.json)
* [Means · (∀ a, ¬apart R a active) ↔ Common R uses](readings/exchange-means.json)
* [Past · With a unique available episode for the actor, residual standing depends on prior qualification.](readings/exchange-past.json)

## Comparing interpretations

Do the stated activities require two agents?

Count agents as powers exercised on particular occasions following Bhattacharya’s reading. Distinguish the person bearing the powers. Two readings of a single exercise do not generate two powers. A positive verdict on the pair of simultaneous like motions is a conditional count in the reductio, with no presumption that one person actually has both.

| Case | Claim to test | [Enduring people](readings/comparison-enduring-people.json) | [Exercised powers](readings/comparison-exercised-powers.json) | [Bearers under a local restriction](readings/comparison-bearers-under-a-local-restriction.json) |
| --- | --- | --- | --- | --- |
| Two descriptions refer to the very same step. | Two agents are required. | [no](results/comparison-enduring-people-basic.json) | [no](results/comparison-exercised-powers-basic.json) | [no](results/comparison-bearers-under-a-local-restriction-basic.json) |
| Two distinct simultaneous traversals in the same place and respect are posited. | Two agents are required. | [no](results/comparison-enduring-people-basic.json) | [yes](results/comparison-exercised-powers-basic.json) | [yes](results/comparison-bearers-under-a-local-restriction-basic.json) |
| Standing Devadatta simultaneously speaks and looks. | Speaking and looking require two agents. | [no](results/comparison-enduring-people-basic.json) | [yes](results/comparison-exercised-powers-basic.json) | [no](results/comparison-bearers-under-a-local-restriction-basic.json) |
| Devadatta traverses one path on two separate occasions. | The traversals require two agents. | [no](results/comparison-enduring-people-basic.json) | [yes](results/comparison-exercised-powers-basic.json) | [no](results/comparison-bearers-under-a-local-restriction-basic.json) |
| The role of mover is grounded in this motion, also named by the predicate. | The grounding and predication require two agents. | [no](results/comparison-enduring-people-receiver.json) | [no](results/comparison-exercised-powers-receiver.json) | [no](results/comparison-bearers-under-a-local-restriction-receiver.json) |
| An already grounded mover is assigned a numerically different simultaneous going in the very same respect and place. | The posited pair requires two agents. | [no](results/comparison-enduring-people-receiver.json) | [yes](results/comparison-exercised-powers-receiver.json) | [yes](results/comparison-bearers-under-a-local-restriction-receiver.json) |

## Revisiting the inference

**Common ground** — Two genuinely distinct simultaneous exercises in one frame require two roles. A bearer count needs an additional local restriction.

**Assumption under review** — The two terms of the argument already identify distinct exercises.

| Case | Claim to test | [Powers](readings/revision-powers.json) | [Restricted bearers](readings/revision-restricted-bearers.json) | [Parcel indexing](readings/revision-parcel-indexing.json) |
| --- | --- | --- | --- | --- |
| Two portions are burning in one location, time and respect. Each is served by some exercise. No exercise serves both. | Require two exercising roles. | [yes](results/revision-powers-separate.json) | [yes](results/revision-restricted-bearers-separate.json) | [yes](results/revision-parcel-indexing-overshoot.json) |
| Two distinct portions are burning in that same frame. Each has some exercise. Joint coverage has not been excluded. | Require two exercising roles. | [no](results/revision-powers-together.json) | [no](results/revision-restricted-bearers-together.json) | [yes](results/revision-parcel-indexing-overshoot.json) |

[Proposed reading](readings/reconsideration.json) — Count a second role only when each admissible pair of witnesses is distinct.

Disjoint coverage forces two roles. Two fuel labels alone cannot supply that premise.

**Limit** — This assumes two occupied portions at a common site. The designation of a present exercise remains a separate issue.

**Proofs** — [`people_iff`](results/reconsideration-people-iff.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Candrakīrti, Prasannapadā, in Lucid Exposition of the Middle Way, trans. Mervyn Sprung with T. R. V. Murti and U. S. Vyas (1979)](../../sources/candrakirti-prasannapada-in-lucid-exposition-of-the-middle-way-trans-mervyn-sprung.json)
* [Claus Oetke, The Significance of Behaviour-Related Criteria for Textual Exegesis—and Their Neglect in Indian Studies (2013)](../../sources/claus-oetke-the-significance-of-behaviour-related-criteria-for-textual-exegesisand.json)
* [Kamaleswar Bhattacharya, Nāgārjuna’s Arguments Against Motion, Journal of the International Association of Buddhist Studies 8.1](../../sources/kamaleswar-bhattacharya-nagarjunas-arguments-against-motion-journal-of-the.json)
* [Nāgārjuna, Mūlamadhyamakakārikā, Sanskrit, GRETIL](../../sources/nagarjuna-mulamadhyamakakarika-sanskrit-gretil.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
