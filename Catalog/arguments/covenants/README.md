# Hobbes · Covenants and the sword

Must the person who delivers first be safe against every rational reply, or can sufficiently favorable odds justify delivery?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Covenants/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Covenants/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Covenants/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Covenants.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Security against breach](readings/original.json) | Delivery is at least as good as withholding against every highest-scoring reply in every scenario under consideration if and only if every sequentially rational pair in every such scenario consists of delivery and honor. | [`assurance_in_play`](results/original-assurance-in-play.json) |
| [Cooperation at favorable odds](readings/contrast.json) | Keeping the promise is rational at the lower temptation and breaking it is rational at the higher one. Weighting those replies three to one favors delivery. Delivery still fails the test of doing at least as well as withholding against every credible rational reply. | [`risk_rival`](results/contrast-risk-rival.json) |

## Alternative assumptions

* [Does an uncertain deterrent give the same security when the promisor learns before replying whether it will apply?](readings/alternatives.json)
* [Does anticipated exclusion after breach suffice to make performance prudent?](readings/boundary.json)

## Related arguments

When would a warning prompt allies to exclude a covenant breaker, and would that make first delivery secure?

* [Ally · When is admitting on silence and excluding on warning the unique rational policy?](readings/exchange-ally.json)
* [Screening · When does delivery succeed in every sequentially rational pair across all rational ally policies?](readings/exchange-screening.json)
* [Future · Does a report with the same accuracy about past conduct still induce screening?](readings/exchange-future.json)
* [Feedback · Do the ally and both recipient types uniquely support safe delivery to the low type?](readings/exchange-feedback.json)
* [Public · What happens if the supplier and ally both know the recipient's type?](readings/exchange-public.json)
* [Absent · Does removing false alarms restore security under universal performance?](readings/exchange-absent.json)
* [Audit · Can a nonnegative exclusion term reproduce payoffs under every policy?](readings/exchange-audit.json)

## Comparing interpretations

When do the stated grounds defeat or preserve a demand to keep this exchange?

Assess whether this exchange binds, limiting excuses to the stipulated problem of trust. An unperformed mutual promise starts binding only with reasonable expectations. Actual performance changes who still owes a return. Assess a later sign against effective protection. A claim of later invalidation requires a prior bond. All other conditions are satisfied.

| Case | Claim to test | [Initial words](readings/comparison-initial-words.json) | [Initial trust](readings/comparison-initial-trust.json) | [Accepted exchange](readings/comparison-accepted-exchange.json) |
| --- | --- | --- | --- | --- |
| Both promised future deliveries despite mutually known sufficient grounds for expecting default. Nothing changed. No protection. | The first party is bound to deliver. | [yes](results/comparison-initial-words-known.json) | [no](results/comparison-initial-trust-known.json) | [no](results/comparison-accepted-exchange-known.json) |
| As in old. The original warning is merely read again. | Rereading has invalidated what was previously binding. | [no](results/comparison-initial-words-repeated.json) | [no](results/comparison-initial-trust-repeated.json) | [no](results/comparison-accepted-exchange-repeated.json) |
| At agreement an effective authority protected both. Before performance its power collapses. A newly credible threat of breach now justifies fear. | The later grounds invalidate the agreement. | [yes](results/comparison-initial-words-loss.json) | [yes](results/comparison-initial-trust-loss.json) | [yes](results/comparison-accepted-exchange-loss.json) |
| As in loss, but the authority retains the force and right to secure performance despite a new threat to default. | The threat voids the agreement. | [no](results/comparison-initial-words-strong.json) | [no](results/comparison-initial-trust-strong.json) | [no](results/comparison-accepted-exchange-strong.json) |
| As in old, except the first party has now delivered and the second still owes the promised return in exchange if bound. | The second party must now perform. | [yes](results/comparison-initial-words-return-debt.json) | [no](results/comparison-initial-trust-return-debt.json) | [yes](results/comparison-accepted-exchange-return-debt.json) |
| As in loss. A successor has been authorized by signed agreements, but lacks enough obedience to compel performance. Default is still reasonably feared. | The new authorization protects this exchange from invalidation. | [no](results/comparison-initial-words-paper.json) | [no](results/comparison-initial-trust-paper.json) | [no](results/comparison-accepted-exchange-paper.json) |
| As in paper, but at the first sign of possible default the successor already has sufficient effective support to compel performance. There was no interval of justified fear. | The first party remains bound. | [yes](results/comparison-initial-words-strong.json) | [yes](results/comparison-initial-trust-strong.json) | [yes](results/comparison-accepted-exchange-strong.json) |

## Revisiting the inference

**Common ground** — Separate the danger of performing first from a debt arising after accepted performance.

**Assumption under review** — The right implicated in the promised return is always transferable.

| Case | Claim to test | [Initial trust](readings/revision-initial-trust.json) | [Accepted benefit](readings/revision-accepted-benefit.json) | [Transferable return](readings/revision-transferable-return.json) |
| --- | --- | --- | --- | --- |
| No common power. Despite reasonable fear of default the captor gives the promised release for an affordable ransom. The captive accepts on those terms under fear for his life. | The captive is bound to pay. | [no](results/revision-initial-trust-inherited.json) | [yes](results/revision-accepted-benefit-inherited.json) | [yes](results/revision-transferable-return-test.json) |
| Same unprotected release and acceptance. Instead the captive promises that if attacked with lethal force later, he will offer no resistance. | The captive is bound to refrain from defending himself. | [no](results/revision-initial-trust-inherited.json) | [yes](results/revision-accepted-benefit-inherited.json) | [no](results/revision-transferable-return-test.json) |

[Proposed reading](readings/reconsideration.json) — Distinguish exposure to default, receipt of the promised benefit and the right to transfer the particular thing promised.

Release supports a debt for an affordable ransom. The same performance cannot secure a waiver of lethal self-defense.

**Limit** — The test considers one promised disposition at a time. It supplies no rule of compensation or severability for defective bargains.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`free_asset`](results/reconsideration-free-asset.json)

## Sources

* [Kinch Hoekstra, Hobbes and the Foole (1997)](../../sources/kinch-hoekstra-hobbes-and-the-foole-1997.json)
* [Michael LeBuffe, Hobbes’s Reply to the Fool (2007)](../../sources/michael-lebuffe-hobbess-reply-to-the-fool-2007.json)
* [Michael Moehler, Why Hobbes’ State of Nature Is Best Modeled by an Assurance Game (2009)](../../sources/michael-moehler-why-hobbes-state-of-nature-is-best-modeled-by-an-assurance-game-2009.json)
* [Michael Oakeshott, Hobbes on Civil Association, Liberty Fund edition](../../sources/michael-oakeshott-hobbes-on-civil-association-liberty-fund-edition.json)
* [Peter Vanderschraaf, Covenants and Reputations](../../sources/peter-vanderschraaf-covenants-and-reputations.json)
* [Susanne Sreedhar, Hobbes on Resistance](../../sources/susanne-sreedhar-hobbes-on-resistance.json)
* [Thomas Hobbes, De Cive](../../sources/thomas-hobbes-de-cive.json)
* [Thomas Hobbes, Leviathan (1651)](../../sources/thomas-hobbes-leviathan-1651.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
