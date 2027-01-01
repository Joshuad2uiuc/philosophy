# Kant · Existence and the ontological proof

Can necessary existence distinguish two individuals in the same world, and how does that bear on Scott’s fifth axiom?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Existence/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Existence/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Existence/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Existence.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Every property counts toward essence](readings/original.json) | Consider the test that at every world each positive property either holds of some individuals and fails of others or holds of everyone there. This test holds if and only if necessary existence is positive at every world (A5). | [`bridge_iff_a5`](results/original-bridge-iff-a5.json) |
| [Hold the description fixed](readings/contrast.json) | At the first world, necessary existence distinguishes the individuals if essence uses only tests of their profiles. With all properties allowed, necessary existence cannot distinguish them there. | [`restricted_contrast`](results/contrast-restricted-contrast.json) |

## Alternative assumptions

* [When does a recurring profile have an actual bearer here?](readings/alternatives.json)
* [Does actual existence enter through the definition of necessary existence or through entailment?](readings/boundary.json)

## Related arguments

If every required essence has an actual instance, is the instance of the very description with which the proof began?

* [Sender · G is an essence of each G bearer.](readings/exchange-sender.json)
* [Full · An actual G bearer at every world.](readings/exchange-full.json)
* [Match · Does profile recurrence still secure an actual G bearer?](readings/exchange-match.json)
* [Restate · An actual individual satisfying every positive profile test at each world.](readings/exchange-restate.json)
* [Repair · Recover the actual unrestricted G bearer.](readings/exchange-repair.json)
* [Guard · An actual G bearer somewhere accessible.](readings/exchange-guard.json)

## Comparing interpretations

A model fitting the description with a witness does not establish actual existence absent a bridge to possibility in this model.

An inference holds if all models satisfying the stated facts contain the asserted witness. Worlds in a given model are mutually accessible. A divine description here requires each present bearer to be divine and present in all worlds of that model. Consistency means an instance somewhere in the comparison class.

| Case | Claim to test | [Consistency grants possibility](readings/comparison-consistency-grants-possibility.json) | [Retained marks](readings/comparison-retained-marks.json) | [Necessity within a model](readings/comparison-necessity-within-a-model.json) |
| --- | --- | --- | --- | --- |
| Wherever a triangle exists it has three angles. | There must be a triangle here. | [no](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [no](results/comparison-necessity-within-a-model-third.json) |
| A triangle exists here. Wherever there is a triangle it has three angles. | A triangle here has three angles. | [yes](results/comparison-consistency-grants-possibility-first.json) | [yes](results/comparison-retained-marks-second.json) | [yes](results/comparison-necessity-within-a-model-third.json) |
| The concept of the sum is internally complete. In one world of this model the hundred thalers are among my assets. | I have that sum here. | [no](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [no](results/comparison-necessity-within-a-model-third.json) |
| The divine conditional holds throughout this model. | There is a divine being here. | [no](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [no](results/comparison-necessity-within-a-model-third.json) |
| The divine conditional holds throughout this model. A divine example is consistent with such a conditional. | The present model has a world containing a divine being. | [yes](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [no](results/comparison-necessity-within-a-model-third.json) |
| The divine conditional holds. Some admissible model has a divine example. | A divine being exists here. | [yes](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [no](results/comparison-necessity-within-a-model-third.json) |
| The divine conditional holds. Some world of the current model has a divine example. | A divine being exists here. | [yes](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [yes](results/comparison-necessity-within-a-model-third.json) |
| As in local. | One and the same divine bearer occurs in all worlds of this model. | [yes](results/comparison-consistency-grants-possibility-first.json) | [no](results/comparison-retained-marks-second.json) | [yes](results/comparison-necessity-within-a-model-third.json) |

## Revisiting the inference

**Common ground** — An instance must satisfy the concept and belong to the inventory of the world. A bearer retains the marks wherever present.

**Assumption under review** — Every most real being is necessarily present. This is now the claim to justify.

| Case | Claim to test | [Necessity within a model](readings/revision-necessity-within-a-model.json) | [Retained marks](readings/revision-retained-marks.json) | [Agreement test](readings/revision-agreement-test.json) |
| --- | --- | --- | --- | --- |
| There is a permanent individual. Every permanent individual qualifies as most real throughout. In each world at most one individual present qualifies as most real. | Each most real bearer in any world is present and most real throughout this model. | [yes](results/revision-necessity-within-a-model-inherited.json) | [yes](results/revision-retained-marks-inherited.json) | [yes](results/revision-agreement-test-license.json) |
| Keep the permanent individual and the same forward rule. Only here is there evidence of at most one most real bearer. Other worlds are unrestricted on this point. | Each most real bearer in any world is present and most real throughout this model. | [yes](results/revision-necessity-within-a-model-inherited.json) | [no](results/revision-retained-marks-inherited.json) | [no](results/revision-agreement-test-license.json) |

[Proposed reading](readings/reconsideration.json) — Retain qualitative marks and require separate grounds to convert the conditional.

An existing permanent bearer licenses a particular conversion. A universal converse needs agreement about permanence wherever bearers meet.

**Limit** — A model with two worlds and two individuals distinguishes numerical identity from agreement. The first stage remains unproved.

**Proofs** — [`rotates`](results/reconsideration-rotates.json) · [`return_panel`](results/reconsideration-return-panel.json)

## Sources

* [Alastair Cameron Quin, Kant’s Criticism of the Cosmological Argument](../../sources/alastair-cameron-quin-kants-criticism-of-the-cosmological-argument.json)
* [Barry Loewer, Leibniz and the Ontological Argument](../../sources/barry-loewer-leibniz-and-the-ontological-argument.json)
* [Christoph Benzmüller and Bruno Woltzenlogel Paleo, Automating Gödel’s Ontological Proof of God’s Existence with Higher-order Automated Theorem Provers, 2014](../../sources/christoph-benzmuller-and-bruno-woltzenlogel-paleo-automating-godels-ontological.json)
* [Daniel Kirchner, Christoph Benzmüller and Edward N. Zalta, Computer Science and Metaphysics: A Cross-Fertilization, 2019](../../sources/daniel-kirchner-christoph-benzmuller-and-edward-n-zalta-computer-science-and.json)
* [G. W. Leibniz, Discourse on Metaphysics, adapted by Jonathan Bennett](../../sources/g-w-leibniz-discourse-on-metaphysics-adapted-by-jonathan-bennett.json)
* [Immanuel Kant, Critique of Pure Reason, 1781/1787, trans. J. M. D. Meiklejohn](../../sources/immanuel-kant-critique-of-pure-reason-1781-1787-trans-j-m-d-meiklejohn.json)
* [Michelle Grier, Kant’s Critique of Metaphysics, Stanford Encyclopedia of Philosophy](../../sources/michelle-grier-kants-critique-of-metaphysics-stanford-encyclopedia-of-philosophy.json)
* [Ohad Nachtomy, Leibniz and Kant on Possibility and Existence, 2012](../../sources/ohad-nachtomy-leibniz-and-kant-on-possibility-and-existence-2012.json)
* [René Descartes, Meditations on First Philosophy, adapted by Jonathan Bennett](../../sources/rene-descartes-meditations-on-first-philosophy-adapted-by-jonathan-bennett.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
