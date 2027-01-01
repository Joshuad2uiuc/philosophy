# Singer · The shallow pond

If £5 from everyone would suffice, must I give a sixth pound when others fall short?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ShallowPond/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ShallowPond/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ShallowPond/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ShallowPond.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [What another pound prevents](readings/original.json) | Every such rule requires a contribution of at least t units if and only if t is at most the smallest of the donor’s capacity, the cutoff and the need left after prior payments (zero if fully funded). | [`fund_threshold`](results/original-fund-threshold.json) |
| [A limit set by full cooperation](readings/contrast.json) | When gifts through £10 count as light, no admissible gift is at most £5. When the cutoff for light sacrifice falls to £5, giving £5 is admissible. | [`compliance_conflict`](results/contrast-compliance-conflict.json) |

## Alternative assumptions

* [Can dividing one appeal into instalments increase the obligatory gift?](readings/alternatives.json)
* [When should I commit a sixth pound before knowing whether another donor will pay?](readings/boundary.json)

## Related arguments

If other people’s contributions still leave a shortfall, must I give a sixth pound to an indivisible project?

* [Linear · Determine whether the sixth pound is required.](readings/exchange-linear.json)
* [Project · When does the indivisible benefit require six?](readings/exchange-project.json)
* [Help · Must H yield P?](readings/exchange-help.json)
* [Participate · When does the strengthened policy demand six?](readings/exchange-participate.json)

## Comparing interpretations

Does the agent have to forgo the personal advantage to prevent this loss to others?

Treat each as a choice between two acts. Use a common upper multiplier of 3 on personal sacrifices as a proposed boundary of comparable importance. Permit retaining the benefit at weighted equality. In testing Kagan’s objection retain a prohibition on intentionally killing another for personal gain. Values are invented welfare units.

| Case | Claim to test | [Strict permission](readings/comparison-strict-permission.json) | [Permission at equality](readings/comparison-permission-at-equality.json) | [Restricted permission](readings/comparison-restricted-permission.json) |
| --- | --- | --- | --- | --- |
| Save a nearby child at cost 1 with benefit 10. The rescuer alone must meet this cost even under full compliance. | Require the rescue. | [yes](results/comparison-strict-permission-strict-rule.json) | [yes](results/comparison-permission-at-equality-even-rule.json) | [yes](results/comparison-restricted-permission-limit-rule.json) |
| Idle bystanders leave the same rescue available. Its cost exceeds the agent’s share under full cooperation. | Require the rescue. | [yes](results/comparison-strict-permission-strict-rule.json) | [yes](results/comparison-permission-at-equality-even-rule.json) | [yes](results/comparison-restricted-permission-limit-rule.json) |
| The assigned £5 has been given. A sixth pound has the same cost 1 and benefit 10 in present circumstances. | Require the extra payment. | [yes](results/comparison-strict-permission-strict-rule.json) | [yes](results/comparison-permission-at-equality-even-rule.json) | [yes](results/comparison-restricted-permission-limit-rule.json) |
| After £5 the need is met. The extra pound costs 1 and has benefit zero. | Require the extra payment. | [no](results/comparison-strict-permission-strict-rule.json) | [no](results/comparison-permission-at-equality-even-rule.json) | [no](results/comparison-restricted-permission-limit-rule.json) |
| An additional payment beyond the assigned share would cost 3 and bring benefit 4. | Require the payment. | [no](results/comparison-strict-permission-strict-rule.json) | [no](results/comparison-permission-at-equality-even-rule.json) | [no](results/comparison-restricted-permission-limit-rule.json) |
| Giving beyond the share costs 2 and brings benefit 6. | Require the payment. | [yes](results/comparison-strict-permission-strict-rule.json) | [no](results/comparison-permission-at-equality-even-rule.json) | [no](results/comparison-restricted-permission-limit-rule.json) |
| Arneson’s remaining rescue after ten lives are saved. With sacrifice 1090 cents secure 990 further lives, scored here at 10 units each. | Require the extra rescue. | [yes](results/comparison-strict-permission-strict-rule.json) | [yes](results/comparison-permission-at-equality-even-rule.json) | [yes](results/comparison-restricted-permission-limit-rule.json) |
| A stranger’s rescue would cost 4 and confer benefit 10. The agent may alternatively retain these resources for personal projects. | Require the rescue. | [no](results/comparison-strict-permission-strict-rule.json) | [no](results/comparison-permission-at-equality-even-rule.json) | [no](results/comparison-restricted-permission-limit-rule.json) |
| Killing an uncle for an inheritance would confer 4 on the agent and impose a loss of 10 on the uncle. | Require the agent to forgo this gain and refrain from killing. | [no](results/comparison-strict-permission-strict-rule.json) | [no](results/comparison-permission-at-equality-even-rule.json) | [yes](results/comparison-restricted-permission-limit-rule.json) |

## Revisiting the inference

**Common ground** — Compare the extra relief from this opportunity to the personal sacrifice.

**Assumption under review** — Other relief is unaffected by whether I give.

| Case | Claim to test | [Permission at equality](readings/revision-permission-at-equality.json) | [Restricted permission](readings/revision-restricted-permission.json) | [Net relief](readings/revision-net-relief.json) |
| --- | --- | --- | --- | --- |
| After the initial £5, a further pound costs 1 and privately delivers relief worth 10. Government relief is guaranteed to be the same either way. Ample need remains. | Require the extra pound under the inherited comparison. | [yes](results/revision-permission-at-equality-original.json) | [yes](results/revision-restricted-permission-original.json) | [yes](results/revision-net-relief-response.json) |
| Same cost, delivery and need. Credible evidence now guarantees 10 additional units of public relief on refusal alone. All else is equal. | Require the extra pound under the same comparison. | [yes](results/revision-permission-at-equality-original.json) | [yes](results/revision-restricted-permission-original.json) | [no](results/revision-net-relief-response.json) |

[Proposed reading](readings/reconsideration.json) — Compare the private gain plus the change in public relief from giving with the weighted burden.

Ten units from the gift require action if forgone public relief is below seven. A full replacement defeats this ground.

**Limit** — The example assumes additive benefits, ample unmet need and credible effects. The weight and expected benefit rule each need a separate defense.

**Proofs** — [`returning`](results/reconsideration-returning.json)

## Sources

* [Julia Nefsky and Sergio Tenenbaum, Rescuing Ourselves from the Pond Analogy, Working Paper 2024:7](../../sources/julia-nefsky-and-sergio-tenenbaum-rescuing-ourselves-from-the-pond-analogy-working.json)
* [Julia Nefsky, The Morality of Collective Harm](../../sources/julia-nefsky-the-morality-of-collective-harm.json)
* [Liam B. Murphy, The Demands of Beneficence (1993)](../../sources/liam-b-murphy-the-demands-of-beneficence-1993.json)
* [Peter Singer, Famine, Affluence, and Morality (1972)](../../sources/peter-singer-famine-affluence-and-morality-1972-2.json)
* [Richard J. Arneson, Moral Limits on the Demands of Beneficence?](../../sources/richard-j-arneson-moral-limits-on-the-demands-of-beneficence.json)
* [Samuel Scheffler, Prerogatives without Restrictions (1992)](../../sources/samuel-scheffler-prerogatives-without-restrictions-1992.json)
* [Shelly Kagan, Does Consequentialism Demand Too Much?](../../sources/shelly-kagan-does-consequentialism-demand-too-much.json)
* [Tim Mulgan, Understanding Utilitarianism](../../sources/tim-mulgan-understanding-utilitarianism.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
