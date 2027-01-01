# Rawls · Maximin in the original position

When choosing institutions without knowing your place, should you protect the worst position or give each person’s position an equal chance?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Maximin/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Maximin/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Maximin/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Maximin.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A satisfactory guarantee](readings/original.json) | The robust and maximin rankings agree on every pair of bounded plans if and only if, for each position and each positive integer k, some permitted lottery assigns all other positions combined a probability below 1/k. | [`exact_beliefs`](results/original-exact-beliefs.json) |
| [An equal chance of each life](readings/contrast.json) | Allowing every rational mixture with a positive chance of each position strictly favors (6, 6). Allowing only equal chances strictly favors (1, 15). | [`two_institutions`](results/contrast-two-institutions.json) |

## Alternative assumptions

* [Does making gains beyond a guarantee less valuable reconcile equal expected utility with maximin?](readings/alternatives.json)
* [When does ruling out inadequate guarantees select exactly the maximin options?](readings/boundary.json)

## Related arguments

Does giving each life an equal chance mean weighting each social position equally?

* [Labels · Does equal weight on two labels represent equal chances for their occupants?](readings/exchange-labels.json)
* [Members · Which weights on roles reproduce a draw over people?](readings/exchange-members.json)
* [Weighted · When does comparison across ticket draws give exactly maximin on bounded role plans?](readings/exchange-weighted.json)
* [Pool · Does comparison using role means preserve the individual minimum?](readings/exchange-pool.json)
* [Movement · Does one fixed draw over roles still represent the personal draw across assignments?](readings/exchange-movement.json)

## Comparing interpretations

Does the first institution improve strictly on the second under the specified protection of the least advantaged?

Each pair gives scores for two fixed positions. When two results are listed for a policy a fair public coin selects between them. Identity has no assigned probability. Protect the poorer of the two life prospects before the public draw, with each prospect measured by expected score under that draw. Only strict improvement licenses the comparison.

| Case | Claim to test | [Worst realization](readings/comparison-worst-realization.json) | [Worst prospect](readings/comparison-worst-prospect.json) | [Average realized minimum](readings/comparison-average-realized-minimum.json) |
| --- | --- | --- | --- | --- |
| Certain (6,6) against certain (1,15). | Prefer (6,6). | [yes](results/comparison-worst-realization-stable.json) | [yes](results/comparison-worst-prospect-stable.json) | [yes](results/comparison-average-realized-minimum-stable.json) |
| Certain (1,15) against certain (6,6). | Prefer (1,15). | [no](results/comparison-worst-realization-stable.json) | [no](results/comparison-worst-prospect-stable.json) | [no](results/comparison-average-realized-minimum-stable.json) |
| Coin between (1,15) and (15,1) against certain (6,6). | Prefer the coin. | [no](results/comparison-worst-realization-reversal.json) | [yes](results/comparison-worst-prospect-reversal.json) | [no](results/comparison-average-realized-minimum-reversal.json) |
| Certain (6,6) against the same coin between (1,15) and (15,1). | Prefer certainty. | [yes](results/comparison-worst-realization-reversal.json) | [no](results/comparison-worst-prospect-reversal.json) | [yes](results/comparison-average-realized-minimum-reversal.json) |
| Coin between (1,1) and (15,15) against certain (6,6). | Prefer the coin. | [no](results/comparison-worst-realization-public-risk.json) | [yes](results/comparison-worst-prospect-public-risk.json) | [yes](results/comparison-average-realized-minimum-public-risk.json) |
| Coin between (1,15) and (15,1) against fixed (1,15) already determined by an earlier fair draw. Compare from now. | The new draw is strictly better. | [no](results/comparison-worst-realization-new-draw.json) | [yes](results/comparison-worst-prospect-new-draw.json) | [no](results/comparison-average-realized-minimum-new-draw.json) |
| Coin between (1,1) and (15,15) against coin between (1,15) and (15,1). | Strictly prefer the common fate. | [no](results/comparison-worst-realization-correlation.json) | [no](results/comparison-worst-prospect-correlation.json) | [yes](results/comparison-average-realized-minimum-correlation.json) |

## Revisiting the inference

**Common ground** — Compare the prospects guaranteed to each position under a known public draw.

**Assumption under review** — The distribution of material gains exhausts every difference of concern.

| Case | Claim to test | [Material floor](readings/revision-material-floor.json) | [Prospects](readings/revision-prospects.json) | [Prior liberty](readings/revision-prior-liberty.json) |
| --- | --- | --- | --- | --- |
| Both schemes assign equal turns in debate. The alternative assigns 1 and 15 by a fair draw instead of a fixed 6 each, all above a sufficient base. | Prefer the alternative on the comparison of protected prospects. | [no](results/revision-material-floor-inherited.json) | [yes](results/revision-prospects-inherited.json) | [yes](results/revision-prior-liberty-random-probes.json) |
| Keep the draw and baseline. The alternative also bars everyone from defending a peaceful faith solely to increase output. | Prefer the alternative on the comparison of protected prospects. | [no](results/revision-material-floor-inherited.json) | [yes](results/revision-prospects-inherited.json) | [no](results/revision-prior-liberty-random-probes.json) |

[Proposed reading](readings/reconsideration.json) — Hold basic liberties secure before trading material advantages across possible outcomes.

A known draw improves both personal prospects. The same gain leaves a ban on peaceful advocacy unjustified.

**Limit** — The comparison assumes favorable conditions and no competing liberty. It leaves the appropriate treatment of material risk under the veil open.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`ordinary`](results/reconsideration-ordinary.json)

## Sources

* [Greg Bognar, The Maximin Principle and Climate Change Policy](../../sources/greg-bognar-the-maximin-principle-and-climate-change-policy.json)
* [John C. Harsanyi, Can the Maximin Principle Serve as a Basis for Morality? A Critique of John Rawls’s Theory (1975)](../../sources/john-c-harsanyi-can-the-maximin-principle-serve-as-a-basis-for-morality-a-critique.json)
* [John C. Harsanyi, Cardinal Welfare, Individualistic Ethics, and Interpersonal Comparisons of Utility (1955)](../../sources/john-c-harsanyi-cardinal-welfare-individualistic-ethics-and-interpersonal.json)
* [John Rawls, A Theory of Justice (1971)](../../sources/john-rawls-a-theory-of-justice-1971.json)
* [John Rawls, A Theory of Justice, revised edition (1999)](../../sources/john-rawls-a-theory-of-justice-revised-edition-1999.json)
* [John Rawls, Justice as Fairness: A Restatement (2001)](../../sources/john-rawls-justice-as-fairness-a-restatement-2001.json)
* [Marc Fleurbaey, Assessing Risky Social Decisions, manuscript](../../sources/marc-fleurbaey-assessing-risky-social-decisions-manuscript.json)
* [Peter Diamond, Cardinal Welfare, Individualistic Ethics, and Interpersonal Comparison of Utility, Comment (1967)](../../sources/peter-diamond-cardinal-welfare-individualistic-ethics-and-interpersonal-comparison.json)
* [Samuel Freeman, The Argument for the Difference Principle, Stanford Encyclopedia of Philosophy](../../sources/samuel-freeman-the-argument-for-the-difference-principle-stanford-encyclopedia-of.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
