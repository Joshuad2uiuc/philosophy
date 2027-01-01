# Parfit · Mere addition and the repugnant conclusion

If each population change avoids making things worse, can two changes together leave a worse population?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/MereAddition/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/MereAddition/Readings.lean) · [Comparison](../../../Philosophy/Arguments/MereAddition/Comparison.lean) · [Revision](../../../Philosophy/Arguments/MereAddition.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [One step by strict transitivity](readings/original.json) | Population B is not worse than population A. | [`local_paradox`](results/original-local-paradox.json) |
| [Rough comparisons over two steps](readings/contrast.json) | Neither doubling by itself makes the outcome worse, yet the final outcome is worse than the initial one. | [`two_step_reversal`](results/contrast-two-step-reversal.json) |

## Alternative assumptions

* [Can a single scale with tolerance explain the two-step reversal?](readings/alternatives.json)
* [Can one large addition block Parfit’s two-step reversal without chaining nonworsening?](readings/boundary.json)

## Related arguments

Does a critical level save Parfit’s claim that adding worthwhile lives need not make things worse?

* [Fixed · Which levels preserve all premises needed for the local no-loss inference?](readings/exchange-fixed.json)
* [Objection · Can a sharp level avoid both the suffering comparison and an overwhelming number of low lives?](readings/exchange-objection.json)
* [Partial · When does A+ rank strictly below A in the incomplete relation?](readings/exchange-partial.json)
* [Every · When is it certain that A+ is worse, and when may one assert no loss?](readings/exchange-every.json)
* [Avoid · Does a range that blocks the two strict objections meet the weak non-sadism condition?](readings/exchange-avoid.json)
* [Qualify · What if a good life must exceed h?](readings/exchange-qualify.json)
* [Alter · Can one place the extra lives above h and retain strict equalization?](readings/exchange-alter.json)
* [Fine · When is a repaired addition compatible with strict improvement on this finer scale?](readings/exchange-fine.json)

## Comparing interpretations

When are we entitled to the strict improvement of Divided B over A+ that the last inference requires?

Compare the same people in groups of equal size under certainty. Each move compares a listed welfare distribution to a second one. Judge overall strict improvement on grounds of beneficence with strictly greater marginal concern at lower absolute levels and no trade rate fixed in advance. Reasons may survive separation or reunion. Withhold if that case needs a further judgment of degree. Assume welfare is measured on a common scale and neutral welfare is zero.

| Case | Claim to test | [Aggregate](readings/comparison-aggregate.json) | [Minimum bonus](readings/comparison-minimum-bonus.json) | [Log priority](readings/comparison-log-priority.json) | [All schedules](readings/comparison-all-schedules.json) |
| --- | --- | --- | --- | --- | --- |
| Isolated groups at 1 and 4 become two groups at 3. | The change is strictly better. | [yes](results/comparison-aggregate-total-answers.json) | [yes](results/comparison-minimum-bonus-poorest.json) | [yes](results/comparison-log-priority-product-answers.json) | [yes](results/comparison-all-schedules-every.json) |
| Isolated groups at 2 and 4 become two groups at 3. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [yes](results/comparison-minimum-bonus-poorest.json) | [yes](results/comparison-log-priority-product-answers.json) | [yes](results/comparison-all-schedules-every.json) |
| Two groups at 3 become groups at 2 and 4. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [no](results/comparison-minimum-bonus-poorest.json) | [no](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| Two isolated groups at 3 become one community with both groups still at 3. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [no](results/comparison-minimum-bonus-poorest.json) | [no](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| Isolated groups at 100 and 200 both end up at 100. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [no](results/comparison-minimum-bonus-poorest.json) | [no](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| Isolated groups at 100 and 200 become equal at 145. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [yes](results/comparison-minimum-bonus-poorest.json) | [yes](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| The move from 100 and 200 to 145 and 145 with a third group fixed at 1. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [no](results/comparison-minimum-bonus-poorest.json) | [yes](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| Groups at 300 and 400 become equal at 345. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [yes](results/comparison-minimum-bonus-poorest.json) | [no](results/comparison-log-priority-product-answers.json) | [no](results/comparison-all-schedules-every.json) |
| The move from 2 and 4 to 3 and 3 with a third group fixed at 1. | The change is strictly better. | [no](results/comparison-aggregate-total-answers.json) | [no](results/comparison-minimum-bonus-poorest.json) | [yes](results/comparison-log-priority-product-answers.json) | [yes](results/comparison-all-schedules-every.json) |

## Revisiting the inference

**Common ground** — Give greater marginal concern to a lower individual level. Ask for strict improvement without selecting an exact rate of trade.

**Assumption under review** — The identities of the lower and higher recipients and their welfare were certain. Now the assignment can depend on a fair coin.

| Case | Claim to test | [Every diminishing schedule by outcome](readings/revision-every-diminishing-schedule-by-outcome.json) | [Shifted product by outcome](readings/revision-shifted-product-by-outcome.json) | [Individual prospects](readings/revision-individual-prospects.json) |
| --- | --- | --- | --- | --- |
| Each of two equally likely histories starts with A at 2 and B at 4. In the proposed policy each person gets 3 for certain. | Assess the change as a strict improvement in the distribution of individual prospects. | [yes](results/revision-every-diminishing-schedule-by-outcome-branches.json) | [yes](results/revision-shifted-product-by-outcome-branches.json) | [yes](results/revision-individual-prospects-test.json) |
| One history starts with A at 2 and B at 4, the other with A at 4 and B at 2. The proposed policy again gives each 3 for certain. | Assess the change as a strict improvement in the distribution of individual prospects. | [yes](results/revision-every-diminishing-schedule-by-outcome-branches.json) | [yes](results/revision-shifted-product-by-outcome-branches.json) | [no](results/revision-individual-prospects-test.json) |

[Proposed reading](readings/reconsideration.json) — Preserve the fixed-number diminishing-marginal argument at certainty. When the question concerns personal prospects, compare the mean for each identified individual before applying priority.

The strict improvement survives a fixed assignment and disappears when the coin only exchanges positions with the same individual means. Outcomes can all recommend a policy whose prospects compare worse.

**Limit** — Even odds, risk-neutral personal assessments, means exactly representable in the chosen welfare units and a finite range of scores. These restrictions leave the moral choice between evaluating prospects and outcomes open.

**Proofs** — [`whole_family`](results/reconsideration-whole-family.json) · [`returns`](results/reconsideration-returns.json)

## Sources

* [Alex Voorhoeve and Marc Fleurbaey, Priority or Equality for Possible People? (2016)](../../sources/alex-voorhoeve-and-marc-fleurbaey-priority-or-equality-for-possible-people-2016.json)
* [David McCarthy, Utilitarianism and Prioritarianism I (2006)](../../sources/david-mccarthy-utilitarianism-and-prioritarianism-i-2006.json)
* [Derek Parfit, Equality or Priority?](../../sources/derek-parfit-equality-or-priority.json)
* [Derek Parfit, Reasons and Persons (1984)](../../sources/derek-parfit-reasons-and-persons-1984.json)
* [Gustaf Arrhenius, An Impossibility Theorem in Population Axiology with Weak Ordering Assumptions](../../sources/gustaf-arrhenius-an-impossibility-theorem-in-population-axiology-with-weak-ordering.json)
* [Hilary Greaves, Antiprioritarianism](../../sources/hilary-greaves-antiprioritarianism.json)
* [Johan E. Gustafsson, The Disjunctive Repugnant Conclusion](../../sources/johan-e-gustafsson-the-disjunctive-repugnant-conclusion.json)
* [Tomi Francis, Repugnance without Mere Addition](../../sources/tomi-francis-repugnance-without-mere-addition.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
