# Plutarch and Hobbes · The Ship of Theseus

If the ship rebuilt from the old planks is the original, how many repairs can the working ship survive?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ShipOfTheseus/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ShipOfTheseus/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ShipOfTheseus/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ShipOfTheseus.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Restoring the original](readings/original.json) | At least one plank replacement changes the identity assigned to the ship afloat. | [`hobbes`](results/original-hobbes.json) |
| [How far continuity can go](readings/contrast.json) | A rule using two available identity labels can separate distinct simultaneous ships, give identical layouts the same identity and preserve identity at all required steps if and only if at least one replacement is exempt. | [`feasible_iff`](results/contrast-feasible-iff.json) |

## Alternative assumptions

* [Can treating the planks impartially select when the original ship disappears?](readings/alternatives.json)
* [Does reassembling the old planks in a different order still force a break in the working ship’s identity?](readings/boundary.json)

## Related arguments

Can the reason for identifying a city across generations also identify a repaired ship?

* [Mandate · Every allowed Boolean label agrees at both ends iff every transition carries authority.](readings/exchange-mandate.json)
* [Translate · The rebuilt original cannot be restored under the imported rule.](readings/exchange-translate.json)
* [Fleet · Common authority can coexist with separate hull labels only if sponsorship does not generally force hull equality.](readings/exchange-fleet.json)
* [Isolated · A Boolean label respecting separation and bySource exists iff the rebuilt ship shares no sponsor with any operating stage.](readings/exchange-isolated.json)
* [Align · Joint assignments respecting the city rule, separation and restoration exist iff a transition of authority can break.](readings/exchange-align.json)

## Comparing interpretations

Which claim to strict ship identity survives when a repair may interrupt the capacity to sail?

For the later Hobbes count an endpoint as the original ship only with the original matter in ship figure. Grant exact arrangement in every restoration. Partial sameness does not license strict identity. A yes warrants identity with the original at the named endpoint, subject to separation of coexisting ships. All stipulated endpoints are seaworthy.

| Case | Claim to test | [Sailing capacity](readings/comparison-sailing-capacity.json) | [Exact restoration](readings/comparison-exact-restoration.json) | [Hybrid D](readings/comparison-hybrid-d.json) | [Priority](readings/comparison-priority.json) |
| --- | --- | --- | --- | --- | --- |
| The original remains moored in working condition with no changes. | The moored ship is the original. | [yes](results/comparison-sailing-capacity-local-tests.json) | [yes](results/comparison-exact-restoration-local-tests.json) | [yes](results/comparison-hybrid-d-local-tests.json) | [yes](results/comparison-priority-revised.json) |
| One nonessential plank is replaced. The ship could sail throughout. | The result is the original. | [yes](results/comparison-sailing-capacity-local-tests.json) | [no](results/comparison-exact-restoration-local-tests.json) | [yes](results/comparison-hybrid-d-local-tests.json) | [yes](results/comparison-priority-revised.json) |
| An essential rudder is removed all at once. Before fitting a new rudder the vessel cannot sail. | The result is the original. | [no](results/comparison-sailing-capacity-local-tests.json) | [no](results/comparison-exact-restoration-local-tests.json) | [no](results/comparison-hybrid-d-local-tests.json) | [no](results/comparison-priority-revised.json) |
| The same replacement occurs in stages with continuous capacity to sail. | The result is the original. | [yes](results/comparison-sailing-capacity-local-tests.json) | [no](results/comparison-exact-restoration-local-tests.json) | [yes](results/comparison-hybrid-d-local-tests.json) | [yes](results/comparison-priority-revised.json) |
| The essential rudder is removed, preventing sailing, then that very rudder is restored exactly. | The result is the original. | [no](results/comparison-sailing-capacity-local-tests.json) | [yes](results/comparison-exact-restoration-local-tests.json) | [yes](results/comparison-hybrid-d-local-tests.json) | [yes](results/comparison-priority-revised.json) |
| The ship is dismantled entirely. The very same planks and nails return in order. | The reassembled vessel is the original. | [no](results/comparison-sailing-capacity-local-tests.json) | [yes](results/comparison-exact-restoration-local-tests.json) | [yes](results/comparison-hybrid-d-local-tests.json) | [yes](results/comparison-priority-revised.json) |
| Every part is replaced with uninterrupted capacity to sail. All originals are then reassembled into a distinct vessel alongside. | The maintained ship is the original. | [yes](results/comparison-sailing-capacity-two.json) | [no](results/comparison-exact-restoration-two.json) | [invalid](results/comparison-hybrid-d-two.json) | [no](results/comparison-priority-revised.json) |
| Same two vessels as in continuous. | The ship made of the original materials is the original. | [no](results/comparison-sailing-capacity-two.json) | [yes](results/comparison-exact-restoration-two.json) | [invalid](results/comparison-hybrid-d-two.json) | [yes](results/comparison-priority-revised.json) |

## Revisiting the inference

**Common ground** — Keep one history and strict identity within the specified kind of thing.

**Assumption under review** — The question is always about a ship with its matter in its particular figure.

| Case | Claim to test | [Live](readings/revision-live.json) | [Restored](readings/revision-restored.json) | [Specified kind](readings/revision-specified-kind.json) |
| --- | --- | --- | --- | --- |
| An oak grows and is pruned. Some material has changed. One organized life continues throughout. | It is the same living oak. | [yes](results/revision-live-old.json) | [no](results/revision-restored-old.json) | [yes](results/revision-specified-kind-probe.json) |
| Exactly the same history. Compare the whole mass of matter constituting the tree at each endpoint. | The initial and final masses are identical. | [yes](results/revision-live-old.json) | [no](results/revision-restored-old.json) | [no](results/revision-specified-kind-probe.json) |

[Proposed reading](readings/reconsideration.json) — State what kind of thing persists and check that its criterion can separate contemporaneous rivals.

The growing and pruned oak persists through a change of matter. Reordering can preserve a united mass even when it destroys the original figure.

**Limit** — The continuing life is supplied on one path. Multiple live paths require further evidence about which is the same life.

**Proofs** — [`collision`](results/reconsideration-collision.json) · [`return_ship`](results/reconsideration-return-ship.json)

## Sources

* [Daniel Z. Korman and Jonathan Barker, Ordinary Objects, Stanford Encyclopedia of Philosophy](../../sources/daniel-z-korman-and-jonathan-barker-ordinary-objects-stanford-encyclopedia-of.json)
* [David Hume, A Treatise of Human Nature](../../sources/david-hume-a-treatise-of-human-nature-2.json)
* [Han Thomas Adriaenssen and Sam Alma, Thomas Hobbes and Thomas White on Identity and Discontinuous Existence](../../sources/han-thomas-adriaenssen-and-sam-alma-thomas-hobbes-and-thomas-white-on-identity-and.json)
* [John Locke, An Essay Concerning Human Understanding](../../sources/john-locke-an-essay-concerning-human-understanding.json)
* [Plutarch, Life of Theseus, trans. Bernadotte Perrin](../../sources/plutarch-life-of-theseus-trans-bernadotte-perrin.json)
* [Stefano Di Bella, The Science of the Individual (2005)](../../sources/stefano-di-bella-the-science-of-the-individual-2005.json)
* [Thomas Hobbes, De Corpore, English Works I](../../sources/thomas-hobbes-de-corpore-english-works-i.json)
* [Thomas Hobbes, De Mundo Examined](../../sources/thomas-hobbes-de-mundo-examined.json)
* [Thomas Hobbes, Leviathan (1651)](../../sources/thomas-hobbes-leviathan-1651-2.json)
* [Yves Charles Zarka, First Philosophy and the Foundations of Knowledge, The Cambridge Companion to Hobbes (1996)](../../sources/yves-charles-zarka-first-philosophy-and-the-foundations-of-knowledge-the-cambridge.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
