# Kyburg · The lottery paradox

If I accept a loss for each ticket separately, must I accept that all tickets will lose?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Lottery/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Lottery/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Lottery/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Lottery.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Limit conjunction](readings/original.json) | There are two claims the policy accepts separately whose conjunction it does not accept. | [`kyburg`](results/original-kyburg.json) |
| [Keep conjunction within a context](readings/contrast.json) | The accepted claims are exactly those true of every listed winner in H. | [`stable_repair`](results/contrast-stable-repair.json) |

## Alternative assumptions

* [Can every ticket’s loss be accepted somewhere without breaking conjunction within any one context?](readings/alternatives.json)
* [Can I keep the prediction that A loses when the other possible winners are distinguished?](readings/boundary.json)

## Related arguments

When more winners are distinguished, can a lost prediction return without new evidence?

* [Coarsen · When can a support be retained unchanged?](readings/exchange-coarsen.json)
* [Project · Can every visible claim accepted on some finer support also be accepted on a coarse one?](readings/exchange-project.json)
* [Least · Can a previously rejected visible claim return on further splitting with the smallest support?](readings/exchange-least.json)
* [One · Can a policy join any two predictions licensed under a common question?](readings/exchange-one.json)
* [Pool · If every individually available prediction can be used, does Kyburg's conflict return?](readings/exchange-pool.json)
* [Discretion · Can voluntary restraint, changed vocabulary or a new distribution explain apparent recovery?](readings/exchange-discretion.json)
* [Cautious · Does a high confidence floor let us combine permissions freely?](readings/exchange-cautious.json)

## Comparing interpretations

Is the indicated claim warranted after considering conflicting reasons?

Treat the available support for individual conclusions as equally strong. Accept the specified background independently. Follow Pollock by withholding the members of minimal conflicts after excluding a method undermined by a rival explanation. A surviving set can be joined in the simplified examples. The tests grant any stated undermining connection.

| Case | Claim to test | [Separate support](readings/comparison-separate-support.json) | [Collective defeat first](readings/comparison-collective-defeat-first.json) | [Undercutting first](readings/comparison-undercutting-first.json) |
| --- | --- | --- | --- | --- |
| Equal initial reasons for every ticket’s loss. Exactly one must win. | Accept that ticket 7 loses. | [yes](results/comparison-separate-support-lot.json) | [no](results/comparison-collective-defeat-first-lot.json) | [no](results/comparison-undercutting-first-lot.json) |
| Same evidence and guaranteed draw. | Accept the conjunction of every forecast. | [no](results/comparison-separate-support-lot.json) | [no](results/comparison-collective-defeat-first-lot.json) | [no](results/comparison-undercutting-first-lot.json) |
| Alongside the same lottery forecasts, an independent report is supported and compatible with every possible winner. | Accept the independent report. | [yes](results/comparison-separate-support-extra.json) | [yes](results/comparison-collective-defeat-first-extra.json) | [yes](results/comparison-undercutting-first-extra.json) |
| An apparent green through the window conflicts with white on TV. Equally credible initial methods. The white report explains why the window is unreliable. | Accept that the light is green. | [yes](results/comparison-separate-support-channel.json) | [no](results/comparison-collective-defeat-first-channel.json) | [no](results/comparison-undercutting-first-channel.json) |
| Same evidence as window. | Accept that the light is white. | [yes](results/comparison-separate-support-channel.json) | [no](results/comparison-collective-defeat-first-channel.json) | [yes](results/comparison-undercutting-first-channel.json) |
| Two equal color reports conflict with no information undermining either method. | Accept white. | [yes](results/comparison-separate-support-color-tie.json) | [no](results/comparison-collective-defeat-first-color-tie.json) | [no](results/comparison-undercutting-first-color-tie.json) |
| The author has separate reasons for each claim. A statistical argument points to some error. Grant Pollock’s further evidence undermining that statistical argument upon acceptance of the claims. | Accept all the claims jointly. | [yes](results/comparison-separate-support-preface.json) | [no](results/comparison-collective-defeat-first-preface.json) | [yes](results/comparison-undercutting-first-preface.json) |
| An authoritative independent erratum guarantees that at least one of the otherwise equally supported page claims is false. No page is singled out. Every proper subset is still possible. | Accept that the first page claim is true. | [yes](results/comparison-separate-support-erratum.json) | [no](results/comparison-collective-defeat-first-erratum.json) | [no](results/comparison-undercutting-first-erratum.json) |

## Revisiting the inference

**Common ground** — Retain initially supported claims unless a genuine conflict defeats them.

**Assumption under review** — The lottery description cannot itself be challenged.

| Case | Claim to test | [Separate support](readings/revision-separate-support.json) | [Undercutting first](readings/revision-undercutting-first.json) | [Independent challenges](readings/revision-independent-challenges.json) |
| --- | --- | --- | --- | --- |
| The newspaper supports a fair draw with one winner. The only route to no winner joins every loss forecast derived from that same report. The background allows cancellation. | Retain the reported draw. | [yes](results/revision-separate-support-flat.json) | [no](results/revision-undercutting-first-flat.json) | [yes](results/revision-independent-challenges-tested.json) |
| The newspaper and dependent forecasts remain. An independent equally credible bulletin reports cancellation and no draw. Neither source has a priority. | Retain the reported draw. | [yes](results/revision-separate-support-flat.json) | [no](results/revision-undercutting-first-flat.json) | [no](results/revision-independent-challenges-tested.json) |

[Proposed reading](readings/reconsideration.json) — Test minimal conflicts against a claim using only opponents with a route independent of that claim.

The draw survives rebuttal by its own forecasts. A separate cancellation bulletin defeats it. No individual forecast survives.

**Limit** — Ancestry and equal initial support are inputs. This is a local answer to figure 8, leaving general networks of defeat open.

**Proofs** — [`lottery`](results/reconsideration-lottery.json) · [`earlier`](results/reconsideration-earlier.json)

## Sources

* [D. C. Makinson, The Paradox of the Preface (1965)](../../sources/d-c-makinson-the-paradox-of-the-preface-1965.json)
* [Hannes Leitgeb, The Stability Theory of Belief (2014)](../../sources/hannes-leitgeb-the-stability-theory-of-belief-2014.json)
* [Henry E. Kyburg Jr., Conjunctivitis, in Induction, Acceptance and Rational Belief (1970)](../../sources/henry-e-kyburg-jr-conjunctivitis-in-induction-acceptance-and-rational-belief-1970.json)
* [John L. Pollock, Justification and Defeat (1994)](../../sources/john-l-pollock-justification-and-defeat-1994.json)
* [John L. Pollock, The Paradox of the Preface (1986)](../../sources/john-l-pollock-the-paradox-of-the-preface-1986.json)
* [Minkyung Wang, Aggregating Credences into a Belief (2022)](../../sources/minkyung-wang-aggregating-credences-into-a-belief-2022.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
