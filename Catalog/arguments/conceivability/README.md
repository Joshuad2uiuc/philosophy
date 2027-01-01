# Anselm and Gaunilo · The greatest conceivable being

Does describing something greater than every actual rival give us a candidate no conceivable rival can surpass?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Conceivability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Conceivability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Conceivability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Conceivability.lean)

[Further reconstructions of divine existence](../../../Docs/DivineExistence.md)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Unsurpassable in thought](readings/original.json) | Some maximal eligible candidate is actual. | [`proslogion`](results/original-proslogion.json) |
| [Surpassing actual rivals](readings/contrast.json) | Level 1 is merely conceived yet surpasses every actual island. There is an actual island. Every nonactual candidate can be imagined as real, keeping its kind and gaining wealth. No conceivable island is unsurpassable. | [`lost_island`](results/contrast-lost-island.json) |

## Alternative assumptions

* [Does an unsurpassable candidate have to be the only one?](readings/alternatives.json)
* [Does answering every finite comparison supply one unsurpassable candidate?](readings/boundary.json)

## Related arguments

Does gain from a real object justify ranking a conception of it as real above the original conception?

* [Sum · No new determination under exact specification, despite a possible gain to the holder.](readings/exchange-sum.json)
* [Intrinsic · Some maximal candidate is actual.](readings/exchange-intrinsic.json)
* [Relative · Some maximal candidate is actual.](readings/exchange-relative.json)
* [Localized · The chosen maximal candidate x is actual.](readings/exchange-localized.json)
* [Iterate · Every eligible candidate is actual.](readings/exchange-iterate.json)

## Comparing interpretations

Do the possibility of existence and the principle that existence is impossible or necessary imply existence at the designated situation x?

Read the two claims as a priori throughout each displayed model, extending the scope suggested by Biłat §3 to test what remains if T is removed. A yes requires consistent premises and a valid inference for all assignments of the existence claim. All displayed frames are serial. Each listed set of arrows is exhaustive.

| Case | Claim to test | [Local modal premises](readings/comparison-local-modal-premises.json) | [General noncontingency](readings/comparison-general-noncontingency.json) | [Both premises global](readings/comparison-both-premises-global.json) | [Generated domain](readings/comparison-generated-domain.json) |
| --- | --- | --- | --- | --- | --- |
| Two situations x and y. From x both are accessible. From y only y is. | Existence follows at x. | [yes](results/comparison-local-modal-premises-reflexive.json) | [yes](results/comparison-general-noncontingency-reflexive.json) | [yes](results/comparison-both-premises-global-reflexive.json) | [yes](results/comparison-generated-domain-restricted.json) |
| The only arrows are x to y and y to y. | Existence follows at x. | [no](results/comparison-local-modal-premises-missed.json) | [no](results/comparison-general-noncontingency-missed.json) | [no](results/comparison-both-premises-global-missed.json) | [no](results/comparison-generated-domain-restricted.json) |
| Only x to y and y to x. | Existence follows at x. | [no](results/comparison-local-modal-premises-cycle.json) | [no](results/comparison-general-noncontingency-cycle.json) | [yes](results/comparison-both-premises-global-cycle.json) | [yes](results/comparison-generated-domain-restricted.json) |
| Only x to y, y to x and y to y. | Existence follows at x. | [no](results/comparison-local-modal-premises-shared-result.json) | [yes](results/comparison-general-noncontingency-shared-result.json) | [yes](results/comparison-both-premises-global-shared-result.json) | [yes](results/comparison-generated-domain-restricted.json) |
| Only x to y, y to y and z to x. | Existence follows at x. | [no](results/comparison-local-modal-premises-remote.json) | [no](results/comparison-general-noncontingency-remote.json) | [yes](results/comparison-both-premises-global-remote.json) | [no](results/comparison-generated-domain-restricted.json) |
| Only x to y, x to z, y to z and z to y. | Existence follows at x. | [no](results/comparison-local-modal-premises-without.json) | [no](results/comparison-general-noncontingency-without.json) | [no](results/comparison-both-premises-global-without.json) | [no](results/comparison-generated-domain-restricted.json) |
| Give every situation a loop, with any additional arrows. | Derive existence at x in Biłat’s T background. | [yes](results/comparison-local-modal-premises-transfer.json) | [yes](results/comparison-general-noncontingency-transfer.json) | [yes](results/comparison-both-premises-global-transfer.json) | [yes](results/comparison-generated-domain-restricted.json) |
| Use only x to y and y to y without T. | Derive existence at x even without requiring T. | [no](results/comparison-local-modal-premises-missed.json) | [no](results/comparison-general-noncontingency-missed.json) | [no](results/comparison-both-premises-global-missed.json) | [no](results/comparison-generated-domain-restricted.json) |

## Revisiting the inference

**Common ground** — Under reflexivity a genuinely possible noncontingent proposition holds.

**Assumption under review** — Possibility in words and possibility in the understanding automatically have the same witnesses.

| Case | Claim to test | [Local](readings/revision-local.json) | [Global](readings/revision-global.json) | [Separate local access](readings/revision-separate-local-access.json) | [Separate global access](readings/revision-separate-global-access.json) |
| --- | --- | --- | --- | --- | --- |
| At two situations genuine access is by self-loops only. Each can entertain an affirmative form of words. Every such possibility carries its content into genuine access. The proposition is genuinely noncontingent at both. | Infer actuality at the first situation. | [yes](results/revision-local-inherited.json) | [yes](results/revision-global-inherited.json) | [yes](results/revision-separate-local-access-copied.json) | [yes](results/revision-separate-global-access-copied.json) |
| The genuine loops and noncontingency remain. Both situations can still entertain the words. The first also has verbal access to the second without corresponding genuine access. | Infer actuality at the first situation. | [yes](results/revision-local-inherited.json) | [yes](results/revision-global-inherited.json) | [no](results/revision-separate-local-access-widened.json) | [no](results/revision-separate-global-access-widened.json) |

[Proposed reading](readings/reconsideration.json) — Keep genuine noncontingency. Test a separate verbal possibility against genuine access before using the modal inference.

Matching loops recover actuality. One extra verbal edge admits a false conclusion even with both premises imposed everywhere in their respective senses.

**Limit** — The comparison extends chapter IV to affirmative possibility. No translation of its words into a genuine modal witness is established.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`restore`](results/reconsideration-restore.json)

## Sources

* [Andrzej Biłat, The Correctness and Relevance of the Modal Ontological Argument](../../sources/andrzej-biat-the-correctness-and-relevance-of-the-modal-ontological-argument.json)
* [Anselm of Canterbury, Monologion](../../sources/anselm-of-canterbury-monologion.json)
* [Anselm of Canterbury, Proslogion](../../sources/anselm-of-canterbury-proslogion.json)
* [Chris Heathwood, Kant and Anselm’s Ontological Argument](../../sources/chris-heathwood-kant-and-anselms-ontological-argument.json)
* [Gaunilo, In Behalf of the Fool, with Anselm’s Reply](../../sources/gaunilo-in-behalf-of-the-fool-with-anselms-reply.json)
* [Immanuel Kant, Critique of Pure Reason](../../sources/immanuel-kant-critique-of-pure-reason.json)
* [John Rushby, Mechanized Analysis of Anselm’s Modal Ontological Argument](../../sources/john-rushby-mechanized-analysis-of-anselms-modal-ontological-argument.json)
* [Norman Malcolm, Anselm’s Ontological Arguments](../../sources/norman-malcolm-anselms-ontological-arguments.json)
* [Robert Merrihew Adams, The Logical Structure of Anselm’s Arguments (1971)](../../sources/robert-merrihew-adams-the-logical-structure-of-anselms-arguments-1971.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
