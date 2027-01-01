# Hegel · Lordship and bondage

Does the lord need approval from someone he accepts as an independent judge, or can obedience serve his purpose?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Recognition/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Recognition/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Recognition/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Recognition.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Recognition from an independent judge](readings/original.json) | Some admissible verdict accepts the actual answers but rejects the answers left after the group withdraws assent if and only if the group contains an unforced person with mutual standing. This means the person and claimant are distinct, alive and acknowledge each other’s standing, and the person is free to withhold compliance with the claimant. | [`possible_confirmation`](results/original-possible-confirmation.json) |
| [Recognition through submission](readings/contrast.json) | The lord gets a positive verdict and loses it if the worker withdraws assent. The two lack mutual standing. The verdict can change even when all the answers from judges the lord recognizes stay fixed. | [`one_sided`](results/contrast-one-sided.json) |

## Alternative assumptions

* [Does obedience under every withdrawal reveal how the worker would respond without force?](readings/alternatives.json)
* [Can the lord depend on a worker’s service while being indifferent to the worker’s approval?](readings/boundary.json)

## Related arguments

Can the lord acknowledge the worker by letting the worker decide what to make?

* [Benefit · What does preferring command to working alone or equal supply identify?](readings/exchange-benefit.json)
* [Gift · Does sacrificing enjoyment for a task establish positive care for the worker's project?](readings/exchange-gift.json)
* [Obedience · When can the lord still get work after assent is withdrawn?](readings/exchange-obedience.json)
* [Control · Does honoring either nominated task at a cost ensure confirmation?](readings/exchange-control.json)
* [Consent · Does honoring refusal as well as the task suffice for confirmation?](readings/exchange-consent.json)
* [Authority · What must service add to acknowledgment for confirmation to be possible?](readings/exchange-authority.json)
* [Lasting · Can reliable work supply fresh pleasures without a lasting source of satisfaction?](readings/exchange-lasting.json)

## Comparing interpretations

Does this relation establish independent standing for the director in the given undertaking?

Yes requires unforced acknowledgment from a partner the director recognizes and accepts as able to hold the director to that undertaking. The director must undertake it and the worker must actually attribute it. No withholds that basis for standing. Unless varied, both regard each other as independent practical agents, assent is given, voluntary withdrawal would defeat the service, the director commits to payment, and the worker holds the director to that commitment with recognized authority. For the separate question about securing submission use effective compliance alone.

| Case | Claim to test | [Effective command](readings/comparison-effective-command.json) | [Free mutual service](readings/comparison-free-mutual-service.json) | [Authority over the undertaking](readings/comparison-authority-over-the-undertaking.json) | [Demand an answer](readings/comparison-demand-an-answer.json) |
| --- | --- | --- | --- | --- | --- |
| The default arrangement. Payment alone is at issue. | Establish standing. | [yes](results/comparison-effective-command-success.json) | [yes](results/comparison-free-mutual-service-success.json) | [yes](results/comparison-authority-over-the-undertaking-success.json) | [yes](results/comparison-demand-an-answer-demand.json) |
| The command is enforced even on withdrawal. The lord recognizes no independent authority of the worker and undertakes no obligation to pay. The worker submits. | Establish standing. | [yes](results/comparison-effective-command-obedience.json) | [no](results/comparison-free-mutual-service-standing.json) | [no](results/comparison-authority-over-the-undertaking-terms.json) | [no](results/comparison-demand-an-answer-demand.json) |
| As in lord. The lord's only immediate aim is submission. | Secure that immediate aim. | [yes](results/comparison-effective-command-success.json) | [yes](results/comparison-free-mutual-service-success.json) | [yes](results/comparison-authority-over-the-undertaking-success.json) | [yes](results/comparison-demand-an-answer-demand.json) |
| The worker voluntarily honors the request. The director regards the worker solely as an implement, lacking independent authority. | Establish standing. | [yes](results/comparison-effective-command-obedience.json) | [no](results/comparison-free-mutual-service-standing.json) | [no](results/comparison-authority-over-the-undertaking-terms.json) | [no](results/comparison-demand-an-answer-demand.json) |
| The director undertakes both payment and materials. The worker attributes both. The director accepts the worker's authority to hold the director to provision of materials alone. | Establish standing with respect to payment. | [yes](results/comparison-effective-command-obedience.json) | [yes](results/comparison-free-mutual-service-standing.json) | [no](results/comparison-authority-over-the-undertaking-terms.json) | [no](results/comparison-demand-an-answer-demand.json) |
| Same arrangement as split. | Establish standing with respect to providing materials. | [yes](results/comparison-effective-command-success.json) | [yes](results/comparison-free-mutual-service-success.json) | [yes](results/comparison-authority-over-the-undertaking-success.json) | [yes](results/comparison-demand-an-answer-demand.json) |
| The director accepts the worker's authority over payment, but the worker treats the director’s undertaking to pay as a mere expression of hope and attributes no such commitment. | Establish standing with respect to payment. | [yes](results/comparison-effective-command-obedience.json) | [yes](results/comparison-free-mutual-service-standing.json) | [no](results/comparison-authority-over-the-undertaking-terms.json) | [no](results/comparison-demand-an-answer-demand.json) |
| Payment is mutually acknowledged and both credit each other with authority, but coercion would secure the work even on withdrawal of assent. | Establish standing through this service. | [yes](results/comparison-effective-command-obedience.json) | [no](results/comparison-free-mutual-service-standing.json) | [no](results/comparison-authority-over-the-undertaking-terms.json) | [no](results/comparison-demand-an-answer-demand.json) |
| The worker does refuse and no work is performed. The director aims only at submission. | Secure that immediate aim. | [no](results/comparison-effective-command-success.json) | [no](results/comparison-free-mutual-service-success.json) | [no](results/comparison-authority-over-the-undertaking-success.json) | [no](results/comparison-demand-an-answer-demand.json) |

## Revisiting the inference

**Common ground** — Keep voluntary acknowledgment by a respected partner and the partner's standing to hold one to the particular undertaking.

**Assumption under review** — Withdraw the local coincidence of acknowledgment with performance. Separate the practical authority to demand reasons from contractual rights.

| Case | Claim to test | [Free partnership](readings/revision-free-partnership.json) | [Answerability](readings/revision-answerability.json) | [Common stipulation](readings/revision-common-stipulation.json) | [Start of performance](readings/revision-start-of-performance.json) |
| --- | --- | --- | --- | --- | --- |
| Free peers. The buyer undertakes payment. The seller acknowledges this and can call for reasons. Both outwardly stipulate the sale of the specified goods at that price. Neither has performed. | The buyer is already bound by the contract. | [yes](results/revision-free-partnership-inherited.json) | [yes](results/revision-answerability-inherited.json) | [yes](results/revision-common-stipulation-distinction.json) | [no](results/revision-start-of-performance-distinction.json) |
| Same free peers, payment promise, acknowledgment, authority to demand an account and absence of performance. The seller acknowledges the personal promise but leaves the sale open. There is no joint stipulation. | The buyer is already bound by the contract. | [yes](results/revision-free-partnership-inherited.json) | [yes](results/revision-answerability-inherited.json) | [no](results/revision-common-stipulation-distinction.json) | [no](results/revision-start-of-performance-distinction.json) |

[Proposed reading](readings/reconsideration.json) — Authority to ask for an account can support contractual standing only with a common outward stipulation in the cases tested.

This blocks the move from a witnessed promise to a binding sale before any delivery. The agreed case still binds after a private change of mind.

**Limit** — Agreement is represented by matching public acts in one negotiation. The model leaves other sources of obligation open.

**Proofs** — [`shared`](results/reconsideration-shared.json) · [`return_case`](results/reconsideration-return-case.json)

## Sources

* [G. W. F. Hegel, Phenomenology of Spirit (1807)](../../sources/g-w-f-hegel-phenomenology-of-spirit-1807.json)
* [G. W. F. Hegel, Philosophy of Right](../../sources/g-w-f-hegel-philosophy-of-right.json)
* [Geoffrey Holsclaw, Transcending Subjects](../../sources/geoffrey-holsclaw-transcending-subjects.json)
* [Robert Brandom, Heroism and Magnanimity, Aquinas Lecture (2019)](../../sources/robert-brandom-heroism-and-magnanimity-aquinas-lecture-2019.json)
* [Stephen Cunniff, The Master’s Problem, Revisiting Hegel’s Critique of Social Domination, author manuscript](../../sources/stephen-cunniff-the-masters-problem-revisiting-hegels-critique-of-social-domination.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
