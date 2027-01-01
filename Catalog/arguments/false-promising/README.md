# Kant · False promising

If everyone in need promises repayment insincerely, must every lender realize what the borrower is doing?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/FalsePromising/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/FalsePromising/Readings.lean) · [Comparison](../../../Philosophy/Arguments/FalsePromising/Comparison.lean) · [Revision](../../../Philosophy/Arguments/FalsePromising.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A promise defeats its purpose](readings/original.json) | The designated borrower makes an insincere promise, and no prudent policy lets anyone else lend to that borrower on the strength of the promise. | [`Market.public_failure`](results/original-market-public-failure.json) |
| [A rule can escape notice](readings/contrast.json) | Everyone in need actually promises insincerely. Both people recognize the borrower’s need, yet universal deception in need is not public knowledge. The lending policy is prudent and the borrower gets a loan. | [`Bank.secrecy`](results/contrast-bank-secrecy.json) |

## Alternative assumptions

* [Can prudent credit fail without knowledge of the maxim or the applicant’s need?](readings/alternatives.json)
* [Can a perfect record of defaults establish that everyone in need promises insincerely?](readings/boundary.json)

## Related arguments

Can a disbelieved promise still do the work the borrower needs?

* [Trust · No qualifying policy induces a loan.](readings/exchange-trust.json)
* [Secure · A secured loan occurs exactly with signed uptake and R.](readings/exchange-secure.json)
* [Eligibility · Is L impossible under every eligible policy?](readings/exchange-eligibility.json)
* [Benefit · Identify when L occurs without personal outlay.](readings/exchange-benefit.json)
* [Experiment · L is possible without sincerity or security.](readings/exchange-experiment.json)

## Comparing interpretations

Which facts establish a conflict in jointly willing this plan for oneself and as a universal law?

The plan is to obtain money through reliance on an insincere assurance. For a conflict diagnosed specifically by universalization, compare a possible private success with impossibility of success by these means under the tested law. Asking what the agent actually wills is separate. A collateral-only payment is outside this plan.

| Case | Claim to test | [Loss of means](readings/comparison-loss-of-means.json) | [Incompatible commitments](readings/comparison-incompatible-commitments.json) | [Independent feasibility](readings/comparison-independent-feasibility.json) |
| --- | --- | --- | --- | --- |
| The private deception can work. Under universal adoption every lender recognizes this need and the rule, and lends on this assurance only if sincerity remains possible. | Universalization defeats the plan. | [yes](results/comparison-loss-of-means-public-result.json) | [yes](results/comparison-incompatible-commitments-public-result.json) | [yes](results/comparison-independent-feasibility-public-result.json) |
| Private success is possible. All needy borrowers adopt the maxim. Lenders may remain ignorant of this fact. | Universalization alone excludes every trust-based loan. | [no](results/comparison-loss-of-means-dissenter.json) | [no](results/comparison-incompatible-commitments-dissenter.json) | [no](results/comparison-independent-feasibility-dissenter.json) |
| Private success is possible. Under universal adoption one creditor remains credulous and lends on the false assurance. The others refuse. | A simultaneous-willing conflict is established by impossibility of success. | [no](results/comparison-loss-of-means-dissenter.json) | [no](results/comparison-incompatible-commitments-dissenter.json) | [no](results/comparison-independent-feasibility-dissenter.json) |
| As in public, except one creditor lends against collateral alone independently of trust. | The original plan still fails. | [yes](results/comparison-loss-of-means-security.json) | [yes](results/comparison-incompatible-commitments-security.json) | [yes](results/comparison-independent-feasibility-security.json) |
| A ban already rules out all such private loans. Under the universal rule no such loan is possible either. | The comparison establishes a conflict specifically due to universalizing the means. | [no](results/comparison-loss-of-means-ban.json) | [yes](results/comparison-incompatible-commitments-ban.json) | [no](results/comparison-independent-feasibility-ban.json) |
| Take the private opportunity and universal impossibility in public. Test simultaneously willing to succeed by this plan and willing the law that excludes it for everyone including oneself. | The commitments under test conflict. | [yes](results/comparison-loss-of-means-intention.json) | [yes](results/comparison-incompatible-commitments-intention.json) | [yes](results/comparison-independent-feasibility-intention.json) |
| The public case holds. The transgressor seeks a private exception and wants trustworthy conduct by others. | The transgressor actually wills the pair of conflicting commitments in joint. | [no](results/comparison-loss-of-means-exception-agent.json) | [no](results/comparison-incompatible-commitments-exception-agent.json) | [no](results/comparison-independent-feasibility-exception-agent.json) |

## Revisiting the inference

**Common ground** — Success must respect the means and the end specified in the borrower’s plan.

**Assumption under review** — The lender can always prevent a transfer by withholding consent.

| Case | Claim to test | [Loss of means](readings/revision-loss-of-means.json) | [Separate feasibility](readings/revision-separate-feasibility.json) | [Consent in principle](readings/revision-consent-in-principle.json) |
| --- | --- | --- | --- | --- |
| A lender genuinely consents to an honest loan and grants access. The borrower can draw even if consent is withdrawn. The borrower draws and would also do so after refusal. Such a draw remains possible under public adoption of this policy. | The borrower uses the lender merely as a means. | [no](results/revision-loss-of-means-inherited.json) | [no](results/revision-separate-feasibility-inherited.json) | [yes](results/revision-consent-in-principle-revised.json) |
| Same honest terms, access and genuine consent. The borrower draws but treats refusal as a moral bar to drawing. A draw by consent remains possible under universal adoption. | The borrower uses the lender merely as a means. | [no](results/revision-loss-of-means-inherited.json) | [no](results/revision-separate-feasibility-inherited.json) | [no](results/revision-consent-in-principle-revised.json) |

[Proposed reading](readings/reconsideration.json) — Retain the old feasibility tests for universalization. For the humanity question, assess the agent’s ground for proceeding separately.

Identical draws can conceal different reasons for respecting a refusal. The humanity question can remain live even where the universalized means survive.

**Limit** — The model supplies the agent’s principle separately from prudence. It evaluates actual draws and leaves the judgment of attempts open.

**Proofs** — [`surviving`](results/reconsideration-surviving.json) · [`original`](results/reconsideration-original.json)

## Sources

* [Christine Korsgaard, Kant’s Formula of Universal Law, 1985](../../sources/christine-korsgaard-kants-formula-of-universal-law-1985.json)
* [David Hume, A Treatise of Human Nature](../../sources/david-hume-a-treatise-of-human-nature.json)
* [Immanuel Kant, Groundlaying toward the Metaphysics of Morals, 2nd ed., 1786, trans. Orr](../../sources/immanuel-kant-groundlaying-toward-the-metaphysics-of-morals-2nd-ed-1786-trans-orr.json)
* [John Rawls, Lectures on the History of Moral Philosophy](../../sources/john-rawls-lectures-on-the-history-of-moral-philosophy.json)
* [Mark Timmons, Making Sense of Kant’s Formula of Universal Law](../../sources/mark-timmons-making-sense-of-kants-formula-of-universal-law.json)
* [Neven Sesardić, Kant Can’t Get No . . . Contradiction, 2020](../../sources/neven-sesardic-kant-cant-get-no-contradiction-2020.json)
* [Pauline Kleingeld, A Defense and Development of the Volitional Self-Contradiction Interpretation](../../sources/pauline-kleingeld-a-defense-and-development-of-the-volitional-self-contradiction.json)
* [Pauline Kleingeld, Contradiction and Kant’s Formula of Universal Law](../../sources/pauline-kleingeld-contradiction-and-kants-formula-of-universal-law.json)
* [Pauline Kleingeld, How to Use Someone ‘Merely as a Means’](../../sources/pauline-kleingeld-how-to-use-someone-merely-as-a-means.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
