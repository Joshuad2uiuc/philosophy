# Can all the perfections belong to one being?

[Compare Gaunilo, Kant and Hume on each proof](Comparisons.md#ontological-arguments).

[Lean proof](../Philosophy/Critiques/Ontological/LeibnizBridge.lean) · [Tests](../Tests/LeibnizBridge.lean) · [Reading](../Catalog/critiques/bridge/readings/joint-instance.json) · [Earlier arguments](DivineExistence.md)

Imagine that each quality on a list belongs to someone. What tells us that **one individual could have them all**? Leibniz thought Descartes owed his readers an answer. In this reconstruction his answer supplies a premise of the Cartesian proof. Its force depends on how we recognize an impossible combination.

## What Leibniz grants

In [Meditation V, AT VII 65–68](https://www.earlymoderntexts.com/assets/pdfs/descartes1641.pdf#page=25), Descartes considers an objection. Two features might be inseparable in thought even when nothing has them. He replies that the nature of the supremely perfect being itself requires existence.

In the [1676 scholium, §§12–13](https://monadica.org/t/2184-de-summa-rerum-piece-25-quod-ens), Leibniz grants the inference **if the concept is possible**. How could someone else verify that it contains no contradiction? The accompanying proof in §§6–8 and the [related draft, §§13–17 and 22–25](https://monadica.org/t/2183-de-summa-rerum-piece-24-ens-perfectissimum) offer an argument from the simplicity and positivity of perfections.

## How one proof supplies a premise of the other

1. [Leibniz.joint_possibility](../Catalog/arguments/divine-existence/results/leibniz-joint-possibility.json) starts with a test for conflict. Every impossible collection must contain either two opposing features or a feature that can be broken down. Perfections are simple, positive and unlimited. Assume no two positive features oppose each other. The proof concludes that some individual in some possible situation has every perfection.
2. The two readings must agree about who exists in each situation and which qualities those individuals have. Suppose **every feature the Cartesian idea requires is a Leibnizian perfection**. Then [the very same individual](../Catalog/critiques/bridge/results/possible-instance.json) satisfies the whole idea in that situation.
3. The original Cartesian premise, `Fifth.realization`, says that **if the idea is clear, it has a possible instance**. [realization_of_analysis](../Catalog/critiques/bridge/results/realization-of-analysis.json) proves this conditional by supplying the instance independently of clarity. The [combined proof](../Catalog/critiques/bridge/results/common-bearer.json) passes it directly to [Fifth.common_bearer](../Catalog/arguments/divine-existence/results/fifth-common-bearer.json).

The Cartesian theorem still takes clarity as a premise. It also assumes that the idea includes every Cartesian perfection, that necessary existence is one of them and means existence in every world, and that an individual retains the nature wherever it exists. These yield **one individual with the nature in every world**, including the actual world.

## How much does the conflict test assume?

For the list of all perfections, [the test is equivalent to joint compatibility](../Catalog/critiques/bridge/results/full-list-iff.json). The two proposed signs of conflict are already excluded. Saying that a conflict would have to exhibit one of them therefore rules out any conflict. Conversely, a possible bearer rules out incompatibility, so the conditional test holds. That bearer also works for [every subcollection](../Catalog/critiques/bridge/results/perfection-families-iff.json).

The original analysis premise ranges over arbitrary collections, including those containing other qualities. The equivalence concerns collections of perfections. A separate defense of the test is still needed. [Checking each pair](../Catalog/arguments/divine-existence/results/leibniz-pairwise-without-joint-possibility.json) leaves room for three qualities that each exclude a different one of three candidates.

## Change one thing at a time

Start with two worlds and two individuals. One is wise and the other ignorant. In this example the existence feature records presence in the world being evaluated.

| Test | What changes | What follows |
| --- | --- | --- |
| [Original list](../Catalog/critiques/bridge/results/success.json) | Both individuals exist everywhere. The list requires wisdom and existence. | The wise individual qualifies everywhere. Here ordinary presence coincides with necessary existence. |
| [Add ignorance](../Catalog/critiques/bridge/results/extra-feature.json) | Keep both individuals and add one requirement. | The list still includes every perfection. Each feature has an instance, yet nobody has them together. |
| [Change who exists here](../Catalog/critiques/bridge/results/ordinary-presence.json) | Restore the original list. The wise individual exists only in the alternative world. | The possible instance survives. Ordinary presence now fails the Cartesian meaning of necessary existence. Nobody here qualifies. |

The added ignorance is our test of the direction of inclusion. We stipulate clarity in both list examples. The comparison leaves open whether anyone could clearly grasp the enlarged idea.

## Formal precedents and scope

[Barry Loewer, pp. 106–109, formulas (1), (2) and (5)](https://www.philosophy.rutgers.edu/images/documents/publications/Leibniz_and_the_Ontological_Argument.pdf#page=2) distinguishes finding a model in which a claim holds from finding a possible world in the model at hand. This proof requires the latter. [Bentert, Benzmüller, Streit and Woltzenlogel Paleo, PDF pp. 9 and 13–14](https://christoph-benzmueller.de/papers/B16.pdf#page=9) use Isabelle/HOL to examine a different argument in Leibniz’s 1678 letter to Huthmann. They test the role of possibility in an algebra of concepts.

The Lean comparison reuses this library’s [Cartesian](../Philosophy/Arguments/DivineExistence/Fifth.lean) and [Leibnizian](../Philosophy/Arguments/DivineExistence/Leibniz.lean) readings. Its possible worlds, feature lists and tests are modern interpretive choices. The primary texts were consulted in Jonathan Bennett’s version and Monadica’s Latin transcription and English translation. OpenAI Codex assisted with research, reconstruction, writing and tests. Independent historical review remains open.
