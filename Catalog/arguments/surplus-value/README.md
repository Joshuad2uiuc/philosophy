# Marx · Surplus value

Does a profitable sale of yarn show that the spinner worked longer than the time needed to reproduce the value of a day’s labour-power?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SurplusValue/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SurplusValue/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SurplusValue/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SurplusValue.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Exchanging at value](readings/original.json) | Net cash is positive if and only if hours worked exceed necessary hours. If net cash is positive, the accounts cannot simultaneously show inputs bought at value, wages equal to all value added, and receipts equal to the value of the portion sold. | [`completed_circuit`](results/original-completed-circuit.json) |
| [What prices leave open](readings/contrast.json) | The alternative account remains feasible and gives the same output value with only necessary hours worked. The wage still covers exactly those hours and receipts equal the value of the sold output. The input payment falls below the revised input value, so exchange at value fails. The other parties’ combined gain equals the negative of the owner’s net gain. | [`same_book`](results/contrast-same-book.json) |

## Alternative assumptions

* [Do complete books for both supplier and spinner locate the source of a three-shilling gain?](readings/alternatives.json)
* [Can identical clock time and output tell us how much labour counts toward surplus?](readings/boundary.json)

## Related arguments

If the final hour’s sales equal the entire profit, what is lost by shortening the working day?

* [Day · Does the portion priced at the surplus take as long to produce as the surplus itself?](readings/exchange-day.json)
* [End · When does removing the last hour eliminate profit?](readings/exchange-end.json)
* [Factory · Which shortened day and rate reproduce the figures in the reply?](readings/exchange-factory.json)
* [Charge · Can the same terms of exchange hold under alternative savings?](readings/exchange-charge.json)
* [Stock · How does holding paid but unused inputs change the conclusion?](readings/exchange-stock.json)

## Comparing interpretations

Which inferences from profit to local surplus labour survive equalization of the rate of profit?

Use the stated equivalence or redistribution assumptions. Hold money inputs and the half-shilling per normal hour fixed. Wages replace labour-power at value. In paired books all capital is used up, each advances 27, each receives 30, and combined profit equals total surplus. The spinner spends 24 on means and 3 on wages. Excess hours are beyond the six needed for this wage. Require the inference in every account with these data.

| Case | Claim to test | [Local realization](readings/comparison-local-realization.json) | [Conserved total](readings/comparison-conserved-total.json) | [Uniform surplus rate](readings/comparison-uniform-surplus-rate.json) |
| --- | --- | --- | --- | --- |
| Spinner alone. Means 24, wages 3, sale 30. All exchanges at value. | Exactly six extra hours were worked. | [yes](results/comparison-local-realization-yarn.json) | [yes](results/comparison-conserved-total-yarn.json) | [yes](results/comparison-uniform-surplus-rate-yarn.json) |
| Two domestic sectors as specified. The second pays wages of 6. Only the two books and total conservation are reported. | There must be some surplus labour in spinning. | [yes](results/comparison-local-realization-first.json) | [no](results/comparison-conserved-total-first.json) | [yes](results/comparison-uniform-surplus-rate-first.json) |
| Same paired books as pooled. | The two sectors together generated six shillings of surplus. | [yes](results/comparison-local-realization-transfer.json) | [yes](results/comparison-conserved-total-transfer.json) | [yes](results/comparison-uniform-surplus-rate-transfer.json) |
| As in pooled, adding equal rates of surplus value per unit of wages. | Some surplus labour occurred in spinning. | [invalid](results/comparison-local-realization-common.json) | [yes](results/comparison-conserved-total-common.json) | [yes](results/comparison-uniform-surplus-rate-common.json) |
| Same case as common. | Spinning accounted for exactly six surplus hours. | [invalid](results/comparison-local-realization-common.json) | [no](results/comparison-conserved-total-common.json) | [no](results/comparison-uniform-surplus-rate-common.json) |
| Same common rate, now with the second wage bill 3 rather than 6. | Exactly six surplus hours occurred in spinning. | [yes](results/comparison-local-realization-matched.json) | [yes](results/comparison-conserved-total-matched.json) | [yes](results/comparison-uniform-surplus-rate-matched.json) |
| Capital III ch. 9, five equal advances of 100. Total surplus 110, first cost 70 including wage 20, all five surplus rates 100 percent. Profits proportional to advances. | The first capital’s profit equals its own surplus. | [invalid](results/comparison-local-realization-table.json) | [no](results/comparison-conserved-total-realization.json) | [no](results/comparison-uniform-surplus-rate-realization.json) |
| Same five-capital example. | The first selling price is 92. | [invalid](results/comparison-local-realization-table.json) | [yes](results/comparison-conserved-total-table.json) | [yes](results/comparison-uniform-surplus-rate-table.json) |

## Revisiting the inference

**Common ground** — Distinguish a commercial gain from time worked beyond the cost of normal reproduction.

**Assumption under review** — The wage always equals the value of labour-power.

| Case | Claim to test | [Local equivalence](readings/revision-local-equivalence.json) | [Equal rates](readings/revision-equal-rates.json) | [Cash shortcut](readings/revision-cash-shortcut.json) | [Normal reproduction](readings/revision-normal-reproduction.json) |
| --- | --- | --- | --- | --- | --- |
| A twelve-hour day adds six shillings. The wage is four and a half. Improved production makes the same daily basket available for that amount. The product sells at value. | Three hours remain beyond reproducing the full basket. | [yes](results/revision-local-equivalence-probes.json) | [yes](results/revision-equal-rates-inherited.json) | [yes](results/revision-cash-shortcut-inherited.json) | [yes](results/revision-normal-reproduction-probes.json) |
| Keep the day, sale, new value and wage fixed. The basket still costs five shillings and the worker goes short. | Three hours remain beyond reproducing the full basket. | [invalid](results/revision-local-equivalence-probes.json) | [yes](results/revision-equal-rates-inherited.json) | [yes](results/revision-cash-shortcut-inherited.json) | [no](results/revision-normal-reproduction-probes.json) |

[Proposed reading](readings/reconsideration.json) — Distinguish the hours above the wage from hours beyond reproducing the normal basket. Identify them only under an appropriate wage premise.

Both books yield three hours above pay. A cheaper basket leaves three hours beyond reproduction. A wage cut alone leaves two.

**Limit** — The arithmetic assumes constant value added per hour, inputs consumed at cost and a sale at value. The reproduction standard requires independent evidence.

**Proofs** — [`scaled`](results/reconsideration-scaled.json) · [`return_case`](results/reconsideration-return-case.json)

## Sources

* [Fred Moseley, The Macro-Monetary Interpretation of Marx’s Transformation Problem](../../sources/fred-moseley-the-macro-monetary-interpretation-of-marxs-transformation-problem.json)
* [Gilbert L. Skillman, The Role of Production Relations in Marx’s Theory of Capitalist Exploitation (1996 conference paper)](../../sources/gilbert-l-skillman-the-role-of-production-relations-in-marxs-theory-of-capitalist.json)
* [Karl Marx, Capital, vol. I, trans. Samuel Moore and Edward Aveling (1887)](../../sources/karl-marx-capital-vol-i-trans-samuel-moore-and-edward-aveling-1887.json)
* [Karl Marx, Capital, vol. III](../../sources/karl-marx-capital-vol-iii.json)
* [Karl Marx, Das Kapital, Band I, Marx-Engels-Werke 23](../../sources/karl-marx-das-kapital-band-i-marx-engels-werke-23.json)
* [Leonard Horner, letter to Senior in Letters on the Factory Act (1837)](../../sources/leonard-horner-letter-to-senior-in-letters-on-the-factory-act-1837.json)
* [Nassau W. Senior, Letters on the Factory Act (1837)](../../sources/nassau-w-senior-letters-on-the-factory-act-1837.json)
* [S. Toms and A. Shepherd, Accounting and Social Conflict: Profit and Regulated Working Time in the British Industrial Revolution (2017)](../../sources/s-toms-and-a-shepherd-accounting-and-social-conflict-profit-and-regulated-working.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
