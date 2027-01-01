# Pascal · The wager

Does an infinite reward give me a reason to commit outright instead of letting a coin decide?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Wager/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Wager/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Wager/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Wager.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [An unavoidable wager](readings/original.json) | A strategy maximizes expected utility if and only if it is on the menu and assigns a strictly positive probability to accepting the wager. | [`maximizing_iff`](results/original-maximizing-iff.json) |
| [Choosing by lot](readings/contrast.json) | The strategy with chance q ties outright commitment and maximizes expected utility. Maximization does not require commitment with probability one. | [`mixed_objection`](results/contrast-mixed-objection.json) |

## Alternative assumptions

* [When does a positive chance of accepting the wager suffice if the draw also gives the agent information?](readings/alternatives.json)
* [Can the stories of former doubters establish that practice is the only rational choice?](readings/boundary.json)

## Related arguments

Does a threshold comparison restore Pascal’s demand for full commitment without abandoning the finite wager that motivates it?

* [Value · Does maximizing expectation require the pure wager?](readings/exchange-value.json)
* [Random · Can mixed commitment achieve the same score as certainty?](readings/exchange-random.json)
* [Distribution · When does a higher chance of the infinite prize settle every comparison?](readings/exchange-distribution.json)
* [Upper · When can the alternative rule require commitment?](readings/exchange-upper.json)
* [Earth · Does a benefit in this life support the requirement and the motivating example?](readings/exchange-earth.json)

## Comparing interpretations

May the player follow the specified plan all the way through?

Say yes if the plan maximizes expected utility at entry and at every decision reached with positive probability while following it. A loss with no remaining decision does not disqualify the plan. Assume finite possibilities, positive probability of God independent of the draws and survival prospects, one infinite prize, finite other payoffs, and the option of committing at every live decision.

| Case | Claim to test | [Entry only](readings/comparison-entry-only.json) | [Every live choice](readings/comparison-every-live-choice.json) | [Final informed opportunity](readings/comparison-final-informed-opportunity.json) |
| --- | --- | --- | --- | --- |
| Commit now with certainty. | The plan is permitted. | [yes](results/comparison-entry-only-adopted.json) | [yes](results/comparison-every-live-choice-live.json) | [yes](results/comparison-final-informed-opportunity-no-risk.json) |
| Refuse outright with no remaining chance of the prize. | The plan is permitted. | [no](results/comparison-entry-only-adopted.json) | [no](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| Decide by a fair coin. Heads means commitment and tails final refusal. The player learns the result while still able to choose either way. | The entire plan can be followed as prescribed. | [yes](results/comparison-entry-only-adopted.json) | [no](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| The same fair lottery resolves the wager automatically and irrevocably. No decision after the outcome is possible. | The entire plan is permitted. | [yes](results/comparison-entry-only-adopted.json) | [yes](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| Wait to commit until a later date if still alive. There is a positive chance of surviving, no intervening signal and no further decision for those who die. | The entire plan is permitted. | [yes](results/comparison-entry-only-adopted.json) | [yes](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| As in delay, but before the final date a possible warning reveals that waiting will certainly lose the prize. Immediate commitment is still possible. Unwarned success still has positive probability. | The entire waiting plan is permitted. | [yes](results/comparison-entry-only-adopted.json) | [no](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| As in coin, but even following the instruction not to commit on tails leaves a positive chance of eventual belief sufficient for the prize. There is no further decision. | The entire plan is permitted. | [yes](results/comparison-entry-only-adopted.json) | [yes](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |
| Tails has already been learned. A new plan now begins with final refusal, no further chance of belief and commitment still available. | This new plan is permitted. | [no](results/comparison-entry-only-adopted.json) | [no](results/comparison-every-live-choice-live.json) | [no](results/comparison-final-informed-opportunity-no-risk.json) |

## Revisiting the inference

**Common ground** — At a decision, compare the remaining courses actually available using their conditional expected utilities.

**Assumption under review** — At every occasion where some choice remains, an effective bid for the infinite prize is feasible.

| Case | Claim to test | [Entry only](readings/revision-entry-only.json) | [Positive prospect at every live choice](readings/revision-positive-prospect-at-every-live-choice.json) | [Available remedies](readings/revision-available-remedies.json) | [Available actions on known information](readings/revision-available-actions-on-known-information.json) |
| --- | --- | --- | --- | --- | --- |
| In a fair two-path plan one branch secures the qualifying conviction and the other reveals that it will lapse. On the latter the instruction is to stop studying. Starting a costly routine remains possible, but there is too little time for it to work. No other route remains. Stopping yields one finite unit and starting yields zero there. God has a positive chance independent of the draw. | The entire plan can be followed as prescribed. | [yes](results/revision-entry-only-old-answers.json) | [no](results/revision-positive-prospect-at-every-live-choice-old-answers.json) | [yes](results/revision-available-remedies-cases-of-time.json) | [yes](results/revision-available-actions-on-known-information-remedies.json) |
| The identical plan prescribes stopping at the adverse decision, with the same finite advantage if neither action succeeds. Time now suffices for the costly routine to have a positive chance of sustaining qualifying conviction. God’s independent chance remains positive. | The entire plan can be followed as prescribed. | [yes](results/revision-entry-only-old-answers.json) | [no](results/revision-positive-prospect-at-every-live-choice-old-answers.json) | [no](results/revision-available-remedies-cases-of-time.json) | [no](results/revision-available-actions-on-known-information-remedies.json) |

[Proposed reading](readings/reconsideration.json) — At a live choice, rule out a continuation with no chance of the prize only when an available alternative has positive support or a better finite return. Compare options executable on the evidence.

The player may stop after a deadline despite the chance to study. Even a small remaining possibility of timely success can instead favor studying uniformly without knowing which lifetime will occur.

**Limit** — The analysis assumes one positive infinite reward, an independent positive chance of God and a specified relation between available time and conviction. It leaves Pascal’s psychological and theological premises open.

**Proofs** — [`returns`](results/reconsideration-returns.json)

## Sources

* [Alan Hájek, Waging War on Pascal’s Wager, The Philosophical Review 112, 2003](../../sources/alan-hajek-waging-war-on-pascals-wager-the-philosophical-review-112-2003.json)
* [Blaise Pascal, Pensées, trans. W. F. Trotter, Dutton edition, 1958](../../sources/blaise-pascal-pensees-trans-w-f-trotter-dutton-edition-1958.json)
* [Bradley Monton, Mixed Strategies Can’t Evade Pascal’s Wager](../../sources/bradley-monton-mixed-strategies-cant-evade-pascals-wager.json)
* [Christian Tarsney, Exceeding Expectations, 2020 working paper](../../sources/christian-tarsney-exceeding-expectations-2020-working-paper.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
