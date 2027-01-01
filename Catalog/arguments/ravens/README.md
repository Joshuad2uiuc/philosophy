# Hempel · The ravens paradox

Does a green leaf confirm that every raven is black even if seeing it lowers the probability of that claim?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Ravens/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Ravens/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Ravens/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Ravens.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A confirming instance](readings/original.json) | The three requirements are to accept every object with both properties, reject every P that lacks Q and give the same verdict on each object for equivalent formulations. They hold together if and only if, for every P and Q, the test accepts exactly the objects that lack P or have Q. | [`unique_local_test`](results/original-unique-local-test.json) |
| [A change in probability](readings/contrast.json) | Out of 8 units of weight, 4 satisfy “All ravens are black”, 4 show a green leaf first and only 1 does both. Observing that leaf lowers the probability of the generalization. | [`green_leaf_lowers`](results/contrast-green-leaf-lowers.json) |

## Alternative assumptions

* [Can one fixed population make a green nonraven confirm H jointly but disconfirm H when its color alone is learned?](readings/alternatives.json)
* [Can seeing only blackness support the claim that everything is black while undermining the claim that every raven is black?](readings/boundary.json)

## Related arguments

If a black raven supports the law more than a green nonraven does, must both observations support it at all?

* [Local · Which of the four complete descriptions count as confirming instances?](readings/exchange-local.json)
* [Table · Does local confirmation ensure a probability gain given symmetric positions?](readings/exchange-table.json)
* [Compare · Can a black raven outrank a leaf while the leaf lowers the probability of the law?](readings/exchange-compare.json)
* [Flip · Would symmetry under reversing either predicate and equifrequent types suffice for a positive leaf?](readings/exchange-flip.json)
* [Relabel · Does treating all four complete descriptions interchangeably force every conformer to raise the law?](readings/exchange-relabel.json)

## Comparing interpretations

Does the report positively confirm that all ravens in the sampled population are black?

Before sampling choose one of two populations with equal probability. Counts in order black raven, pale raven, nonblack nonraven, black nonraven are T = (2,0,1,3) and F = (1,1,3,1) unless stated otherwise. A leaf denotes the complete third category. Draw uniformly within the eligible class of the chosen population unless hand-picked. The report gives no identity. Require a strict rise in probability from the prior at the start of this experiment. All unfiltered random samples are designed for Hempel’s third formulation.

| Case | Claim to test | [Conformity](readings/comparison-conformity.json) | [Designed test](readings/comparison-designed-test.json) | [Probability increase](readings/comparison-probability-increase.json) |
| --- | --- | --- | --- | --- |
| Sample among ravens. Observe a black raven. | There is positive support. | [yes](results/comparison-conformity-basic.json) | [yes](results/comparison-designed-test-basic.json) | [yes](results/comparison-probability-increase-basic.json) |
| Sample among nonblack things. Observe a leaf. | There is positive support. | [yes](results/comparison-conformity-basic.json) | [yes](results/comparison-designed-test-basic.json) | [yes](results/comparison-probability-increase-basic.json) |
| Sample among all six. Observe a leaf. | There is positive support. | [yes](results/comparison-conformity-shift.json) | [yes](results/comparison-designed-test-shift.json) | [no](results/comparison-probability-increase-shift.json) |
| Sample among all six. The observer reports only that this object is not a counterexample. | There is positive support. | [yes](results/comparison-conformity-basic.json) | [yes](results/comparison-designed-test-basic.json) | [yes](results/comparison-probability-increase-basic.json) |
| A collector deliberately fetches a leaf, always available in both populations. Only that outcome is reported. | There is positive support. | [yes](results/comparison-conformity-shift.json) | [no](results/comparison-designed-test-shift.json) | [no](results/comparison-probability-increase-shift.json) |
| Sample among all six. Find a black nonraven. | There is positive support. | [yes](results/comparison-conformity-basic.json) | [yes](results/comparison-designed-test-basic.json) | [yes](results/comparison-probability-increase-basic.json) |
| As in Freedman’s first example, sample any object, with T=(2,0,0,4) and F=(1,1,3,1). The third category is red herrings. Find one. | There is positive support. | [yes](results/comparison-conformity-decisive.json) | [yes](results/comparison-designed-test-decisive.json) | [no](results/comparison-probability-increase-decisive.json) |
| As in Freedman’s second example, sample any object, with T=(2,0,1,3) and F=(1,1,0,4). The third category is red herrings. Find one. | There is positive support. | [yes](results/comparison-conformity-decisive.json) | [yes](results/comparison-designed-test-decisive.json) | [yes](results/comparison-probability-increase-decisive.json) |

## Revisiting the inference

**Common ground** — Confront equivalent hypotheses with the very same background and observation.

**Assumption under review** — Each hypothesis can be represented by selecting one of its possible populations.

| Case | Claim to test | [Conformity](readings/revision-conformity.json) | [One population per side](readings/revision-one-population-per-side.json) | [Mixture](readings/revision-mixture.json) |
| --- | --- | --- | --- | --- |
| The law has prior probability one half. If true, T with two black ravens and V with no ravens have odds 3 to 1. If false, F has one black and one pale raven. Draw uniformly from all six objects. | Finding a black raven strictly raises the probability of the law. | [yes](results/revision-conformity-old.json) | [yes](results/revision-one-population-per-side-old.json) | [yes](results/revision-mixture-test.json) |
| Reverse the odds of T and V to 1 to 3. Keep the same prior for the law and the same F, sample design and report. | Finding a black raven strictly raises the probability of the law. | [yes](results/revision-conformity-old.json) | [yes](results/revision-one-population-per-side-old.json) | [no](results/revision-mixture-test.json) |

[Proposed reading](readings/reconsideration.json) — Apply the likelihood test after conditioning on the background distribution over populations.

Changing the relative weight of the population without ravens can reverse the support supplied by a black raven.

**Limit** — The law is vacuously true in the population without ravens. The population weights are stipulated.

**Proofs** — [`transfer`](results/reconsideration-transfer.json) · [`old_scope`](results/reconsideration-old-scope.json)

## Sources

* [Branden Fitelson and James Hawthorne, How Bayesian Confirmation Theory Handles the Paradox of the Ravens (2010)](../../sources/branden-fitelson-and-james-hawthorne-how-bayesian-confirmation-theory-handles-the.json)
* [Carl G. Hempel, Studies in the Logic of Confirmation (I) (1945)](../../sources/carl-g-hempel-studies-in-the-logic-of-confirmation-i-1945.json)
* [David A. Freedman, Black Ravens, White Shoes, and Case Selection](../../sources/david-a-freedman-black-ravens-white-shoes-and-case-selection.json)
* [Erik Weber, Mathieu Beirlaen and Inge De Bal, Black Ravens, White Shoes and Scientific Evidence](../../sources/erik-weber-mathieu-beirlaen-and-inge-de-bal-black-ravens-white-shoes-and-scientific.json)
* [Patrick Maher, Confirmation Theory](../../sources/patrick-maher-confirmation-theory.json)
* [Peter Godfrey-Smith, Theory and Reality](../../sources/peter-godfrey-smith-theory-and-reality.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
