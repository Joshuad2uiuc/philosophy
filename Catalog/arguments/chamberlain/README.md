# Nozick · Wilt Chamberlain

Does a fan’s right to spend a quarter imply a right to give away the last quarter in the account?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Chamberlain/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Chamberlain/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Chamberlain/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Chamberlain.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Disposing of a just share](readings/original.json) | Every one-unit transfer preserves the criterion if and only if the criterion gives the same verdict on any two ledgers with the same number of people and the same total holdings. | [`invariant_iff`](results/original-invariant-iff.json) |
| [Gifts within limits](readings/contrast.json) | Starting both accounts one above the reserve permits the transfer. If the first starts one above and the second exactly at the reserve, both meet the initial floor and the transfer is possible, but it is unlicensed. | [`limited_liberty`](results/contrast-limited-liberty.json) |

## Alternative assumptions

* [Can a recipient ceiling preserve a nonconstant distributional rule?](readings/alternatives.json)
* [If a spectator keeps every quarter, can ticket payments still cost that spectator an opportunity?](readings/boundary.json)

## Related arguments

What does each fan authorize by putting a quarter into Wilt Chamberlain’s box?

* [Cash · Do purchases that each exceed their marginal cost upset the initial pattern?](readings/exchange-cash.json)
* [Incentive · Can fans prefer collective abstention although buying is best for each?](readings/exchange-incentive.json)
* [Priority · Can social priority for individual purchases coexist with strict unanimity and choice?](readings/exchange-priority.json)
* [Exercise · Can each fan decide and still dislike the combined result?](readings/exchange-exercise.json)
* [Pact · Will the fans adhere to a convention to abstain?](readings/exchange-pact.json)
* [Title · Does the same balance sheet authorize the same payout to the team?](readings/exchange-title.json)

## Comparing interpretations

When does securing the chosen pattern require at least one involuntary restriction or redistribution?

In each finite scenario both accounts begin at 3 quarters. A ticket moves one from fan to player, a return gift moves one back. Each letter is a separate voluntary transfer. The unencumbered payment terms and rights to the quarters are granted. A guarantee covers all stated histories at the dates specified. A need for intervention means that preserving the pattern at those dates is incompatible with allowing every stated transfer to stand on every such history. A yes licenses the particular inference asked, not moral condemnation.

| Case | Claim to test | [Standing constraint](readings/comparison-standing-constraint.json) | [Closing review](readings/comparison-closing-review.json) | [Specified dates](readings/comparison-specified-dates.json) |
| --- | --- | --- | --- | --- |
| One ticket, exact equality required at close. | At least one intervention is required. | [yes](results/comparison-standing-constraint-sale.json) | [yes](results/comparison-closing-review-sale.json) | [yes](results/comparison-specified-dates-sale.json) |
| One ticket and a subsequent return gift are both carried out. Equality is assessed at closing. | At least one intervention is required. | [yes](results/comparison-standing-constraint-immediate.json) | [no](results/comparison-closing-review-closing.json) | [no](results/comparison-specified-dates-distinction.json) |
| The same ticket and gift. Exact equality is required after each transfer. | At least one intervention is required. | [yes](results/comparison-standing-constraint-immediate.json) | [no](results/comparison-closing-review-closing.json) | [yes](results/comparison-specified-dates-distinction.json) |
| Either the ticket alone or the ticket followed by the gift may occur. Equality is required at close. | A guarantee across choices requires intervention on some path. | [yes](results/comparison-standing-constraint-guaranteed.json) | [yes](results/comparison-closing-review-guaranteed.json) | [yes](results/comparison-specified-dates-guaranteed.json) |
| Same alternatives and closing requirement as possible. | Both paths require an intervention. | [yes](results/comparison-standing-constraint-immediate.json) | [no](results/comparison-closing-review-closing.json) | [no](results/comparison-specified-dates-distinction.json) |
| One ticket. The pattern allows either holding to exceed the other by up to two quarters at any time. | At least one intervention is required. | [no](results/comparison-standing-constraint-room.json) | [no](results/comparison-closing-review-room.json) | [no](results/comparison-specified-dates-room.json) |
| Two successive tickets and the same two-quarter tolerance. | At least one intervention is required. | [yes](results/comparison-standing-constraint-over.json) | [yes](results/comparison-closing-review-over.json) | [yes](results/comparison-specified-dates-over.json) |
| Same two tickets and tolerance as over. | Every payment must be restricted or reversed to maintain the tolerance. | [no](results/comparison-standing-constraint-enough.json) | [no](results/comparison-closing-review-enough.json) | [no](results/comparison-specified-dates-enough.json) |

## Revisiting the inference

**Common ground** — A permitted departure at a due date defeats a guarantee that leaves all entitled dispositions intact.

**Assumption under review** — Every recorded receipt confers full title to retain the sum through settlement.

| Case | Claim to test | [Standing](readings/revision-standing.json) | [Closing schedule](readings/revision-closing-schedule.json) | [Assigned settlement](readings/revision-assigned-settlement.json) |
| --- | --- | --- | --- | --- |
| Two independent communities each have 3. One pays the other 1 outright. A protective agency demands equality at close. Neither community agreed to pool and no gift back is made. | Equality at close requires overriding a disposition the parties were entitled to make. | [yes](results/revision-standing-inherited.json) | [yes](results/revision-closing-schedule-inherited.json) | [yes](results/revision-assigned-settlement-rights.json) |
| Same gross transfer between two founders who joined a voluntary equal-sharing association. Its agreed settlement pools the receipt at close. The recipient wants an exemption while staying. | Equality at close requires overriding a disposition the parties were entitled to make. | [yes](results/revision-standing-inherited.json) | [yes](results/revision-closing-schedule-inherited.json) | [no](results/revision-assigned-settlement-rights.json) |

[Proposed reading](readings/reconsideration.json) — Ask whether closing equality requires departing from the settlement the parties had authorized.

Compulsory pooling across independent parties overrides the disposition. The same settlement within the stipulated association can carry out an earlier assignment.

**Limit** — This comparison assumes a voluntary, explicit assignment. Exit costs, children, contested membership and implied authority remain open.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`outright`](results/reconsideration-outright.json)

## Sources

* [Amartya Sen, The Impossibility of a Paretian Liberal (1970)](../../sources/amartya-sen-the-impossibility-of-a-paretian-liberal-1970.json)
* [G. A. Cohen, Robert Nozick and Wilt Chamberlain: How Patterns Preserve Liberty, Erkenntnis 11 (1977)](../../sources/g-a-cohen-robert-nozick-and-wilt-chamberlain-how-patterns-preserve-liberty.json)
* [Peter Vallentyne, Taxation, Redistribution and Property Rights, The Routledge Companion to Philosophy of Law](../../sources/peter-vallentyne-taxation-redistribution-and-property-rights-the-routledge-companion.json)
* [Robert Nozick, Anarchy, State, and Utopia (1974)](../../sources/robert-nozick-anarchy-state-and-utopia-1974.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
