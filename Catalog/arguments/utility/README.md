# Mill · The proof of utility

If every person’s happiness counts, must one unit of happiness have the same social value whoever receives it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Utility/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Utility/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Utility/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Utility.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Equal weight for equal quantities](readings/original.json) | The social score ranks all populations of equal size exactly as total happiness does, including ties, if and only if transferring one unit of happiness between any two adjacent people in a list always leaves the score unchanged. | [`utility_bridge`](results/original-utility-bridge.json) |
| [More weight for gains at low levels](readings/contrast.json) | Every individual gain raises the score. One unit each for three people beats four units for one and zero for two, despite the smaller total. Transfers between neighbors can change the score, and the ranking can differ from the ranking by totals even at a fixed population size. | [`rival`](results/contrast-rival.json) |

## Alternative assumptions

* [Does equal value for a unit given to any recipient require constant numerical gains across populations?](readings/alternatives.json)
* [Can a fair lottery distinguish priority for the worse off from equal counting on a different happiness scale?](readings/boundary.json)

## Related arguments

How much of the claim that every person desires something good must survive for total happiness to govern social comparisons?

* [Complete · Social ordering by totals is equivalent to transfer neutrality.](readings/exchange-complete.json)
* [One · When do counting and neutrality force T(n) for every such score?](readings/exchange-one.json)
* [Report · A higher hit count entails a positive case even when some desires fail.](readings/exchange-report.json)
* [Survey · Does favorable evidence secure T(n)?](readings/exchange-survey.json)
* [Target · Test T(n) for a distinct target population.](readings/exchange-target.json)
* [Money · When can happiness remain the sole end?](readings/exchange-money.json)

## Comparing interpretations

For Mill, does the same gain have the same value with a different recipient?

License means entailed for all admissible social assessments and measurements. Two recipients A and B, all other effects fixed. Scores are initially in common happiness units. Where kinds differ use only the stated evidence about their comparable value. A no withholds the inference.

| Case | Claim to test | [Equal standing](readings/comparison-equal-standing.json) | [Neutral transfers](readings/comparison-neutral-transfers.json) | [Lexical quality](readings/comparison-lexical-quality.json) |
| --- | --- | --- | --- | --- |
| Initial (0,3). Give B one more same-kind happiness unit or give nothing. | Giving it is strictly better. | [yes](results/comparison-equal-standing-anonymous.json) | [yes](results/comparison-neutral-transfers-arithmetic.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |
| Initial (2,2). Either receives one equal same-kind unit. | The options tie. | [yes](results/comparison-equal-standing-anonymous.json) | [yes](results/comparison-neutral-transfers-arithmetic.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |
| Initial (0,3). Either receives one equal same-kind happiness unit. | The options tie. | [no](results/comparison-equal-standing-anonymous.json) | [yes](results/comparison-neutral-transfers-arithmetic.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |
| As in transfer, A worse off in the relevant whole-life comparison. | Giving to A is strictly better. | [no](results/comparison-equal-standing-anonymous.json) | [no](results/comparison-neutral-transfers-arithmetic.json) | [no](results/comparison-lexical-quality-lexical-checks.json) |
| Initial (0,3). Give A one or B two same-kind comparable happiness units. | Giving B two is strictly better. | [no](results/comparison-equal-standing-anonymous.json) | [yes](results/comparison-neutral-transfers-arithmetic.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |
| Initial (0,0). One episode H for A versus one episode L for B. Equal reported quantity, quality and comparable benefit unsettled. | The options tie. | [no](results/comparison-equal-standing-finite-results.json) | [no](results/comparison-neutral-transfers-finite-results.json) | [no](results/comparison-lexical-quality-lexical-checks.json) |
| Initial (0,0). Competent judgment establishes H as higher quality and one H for A strictly preferable in experienced benefit to two L for B. | One H is socially preferable to two L. | [yes](results/comparison-equal-standing-finite-results.json) | [yes](results/comparison-neutral-transfers-finite-results.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |
| As in judges. Four L are feasible. There is no separate comparison with four. | One H for A is socially preferable to four L for B. | [no](results/comparison-equal-standing-finite-results.json) | [no](results/comparison-neutral-transfers-finite-results.json) | [yes](results/comparison-lexical-quality-lexical-checks.json) |

## Revisiting the inference

**Common ground** — A comparable unit of experienced welfare has the same social weight for either person.

**Assumption under review** — Amounts of the resource are already comparable welfare units.

| Case | Claim to test | [Standing](readings/revision-standing.json) | [Equal units](readings/revision-equal-units.json) | [Marginal sacrifices](readings/revision-marginal-sacrifices.json) |
| --- | --- | --- | --- | --- |
| Each starts at fifteen. A paying two currency units and B one costs each six in welfare. All three paid by A cost A thirteen in total, with the last unit costing seven. | The equal-sacrifice option has higher aggregate welfare than concentrating the charge on A. | [no](results/revision-standing-standing-rows.json) | [yes](results/revision-equal-units-units.json) | [yes](results/revision-marginal-sacrifices-return-score.json) |
| Same start and equal-sacrifice option. All three paid by A now cost A eleven in total. A's successive costs are one, five and five. | The equal-sacrifice option has higher aggregate welfare than concentrating the charge on A. | [no](results/revision-standing-standing-rows.json) | [no](results/revision-equal-units-units.json) | [no](results/revision-marginal-sacrifices-return-score.json) |

[Proposed reading](readings/reconsideration.json) — Use equal welfare units after calculating losses. Test the marginal changes in sacrifice separately from equality at the proposed split.

Equal sacrifice can lose to concentrating the same charge. Nondecreasing marginal burdens justify checking both adjacent reallocations for global cost minimization.

**Limit** — The comparison assumes cardinal welfare losses and two contributors. The global result minimizes losses. It need not rank options exhausting a person’s welfare by clipped residual welfare.

**Proofs** — [`marginal`](results/reconsideration-marginal.json) · [`return_score`](results/reconsideration-return-score.json)

## Sources

* [Christoph Schmidt-Petri, On an Interpretation of Mill’s Qualitative Utilitarianism (2006)](../../sources/christoph-schmidt-petri-on-an-interpretation-of-mills-qualitative-utilitarianism.json)
* [David Brink, Mill’s Moral and Political Philosophy, Stanford Encyclopedia of Philosophy](../../sources/david-brink-mills-moral-and-political-philosophy-stanford-encyclopedia-of-philosophy.json)
* [Derek Parfit, Equality or Priority?](../../sources/derek-parfit-equality-or-priority.json)
* [G. E. Moore, Principia Ethica (1903)](../../sources/g-e-moore-principia-ethica-1903.json)
* [John Stuart Mill, Principles of Political Economy (1871), vol. 2](../../sources/john-stuart-mill-principles-of-political-economy-1871-vol-2.json)
* [John Stuart Mill, Utilitarianism (1863)](../../sources/john-stuart-mill-utilitarianism-1863.json)
* [Jonathan Riley, What Are Millian Qualitative Superiorities? (2008)](../../sources/jonathan-riley-what-are-millian-qualitative-superiorities-2008.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
