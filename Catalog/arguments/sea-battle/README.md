# Aristotle · Tomorrow’s sea battle

If yesterday’s prediction is true, was the outcome already inevitable yesterday?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/SeaBattle/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/SeaBattle/Readings.lean) · [Comparison](../../../Philosophy/Arguments/SeaBattle/Comparison.lean) · [Revision](../../../Philosophy/Arguments/SeaBattle.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A prediction whose truth is fixed](readings/original.json) | The event occurs in all the alternatives or in none of them if and only if some accurate rule endorses an outcome in the chosen history and retains that endorsement in every alternative. | [`fatalist`](results/original-fatalist.json) |
| [Necessity of the alternatives taken together](readings/contrast.json) | At time 1 every live history gives either battle or no battle, and both outcomes remain possible. Each history gives a definite verdict that varies with the sailing order. Requiring agreement leaves both verdicts unsupported throughout the live histories. The forecast is settled, its correctness is open and by time 3 the battle is settled. | [`Fleet.sea_battle`](results/contrast-fleet-sea-battle.json) |

## Alternative assumptions

* [When can selected futures test all predictions in a dated vocabulary?](readings/alternatives.json)
* [Does a choice that will settle tomorrow’s outcome make it inevitable before deliberation?](readings/boundary.json)

## Related arguments

Does always having been right about tomorrow make tomorrow inevitable, even when a forecast is publicly on record?

* [Same · Derive agreement on p in L from a correct prediction along h.](readings/exchange-same.json)
* [Hard · All histories in L agree on p.](readings/exchange-hard.json)
* [Certain · Show why certainty can coexist with alternatives and what it costs.](readings/exchange-certain.json)
* [Public · Infer a settled event from a settled revelation.](readings/exchange-public.json)
* [Jonah · Derive the prediction under a settled trigger and test what survives when it is open.](readings/exchange-jonah.json)
* [Guard · Does a reliable conditional forecast force the announced battle?](readings/exchange-guard.json)
* [Joint · Characterize when every compliant p has a specified value b throughout L.](readings/exchange-joint.json)

## Comparing interpretations

Does an opposed pair have a true member at this assessment, and can its truth establish antecedent necessity?

For an open event use assessment at the stated date on all continuations still live through that point. Yes licenses the exact inference. No withholds it. Necessity at utterance always concerns its original continuations.

| Case | Claim to test | [Original alternatives](readings/comparison-original-alternatives.json) | [Selected history](readings/comparison-selected-history.json) | [Time of assessment](readings/comparison-time-of-assessment.json) |
| --- | --- | --- | --- | --- |
| At utterance both outcomes are possible. | Necessarily there will be battle or no battle. | [yes](results/comparison-original-alternatives-alternatives.json) | [yes](results/comparison-selected-history-alternatives.json) | [yes](results/comparison-time-of-assessment-alternatives.json) |
| Same case. | One specified outcome is already necessary. | [no](results/comparison-original-alternatives-alternatives.json) | [no](results/comparison-selected-history-alternatives.json) | [no](results/comparison-time-of-assessment-alternatives.json) |
| Both outcomes possible. Assess at the utterance date. | One of the opposed individual assertions has a positive true verdict. | [no](results/comparison-original-alternatives-early.json) | [yes](results/comparison-selected-history-early.json) | [no](results/comparison-time-of-assessment-early.json) |
| All live continuations give battle at utterance. | The positive assertion is then true. | [yes](results/comparison-original-alternatives-agreed.json) | [yes](results/comparison-selected-history-agreed.json) | [yes](results/comparison-time-of-assessment-agreed.json) |
| Open at utterance, battle has now occurred. | The original assertion of battle is true assessed now. | [no](results/comparison-original-alternatives-later-battle.json) | [yes](results/comparison-selected-history-later-battle.json) | [yes](results/comparison-time-of-assessment-later-battle.json) |
| Open at utterance, the day has now passed without battle. | The original assertion of battle is true assessed now. | [no](results/comparison-original-alternatives-later-calm.json) | [no](results/comparison-selected-history-later-calm.json) | [no](results/comparison-time-of-assessment-later-calm.json) |
| Open at utterance. Later both event outcomes remain live despite new information. | One of the opposed predictions already has a true verdict at this later point. | [no](results/comparison-original-alternatives-partial-report.json) | [yes](results/comparison-selected-history-partial-report.json) | [no](results/comparison-time-of-assessment-partial-report.json) |
| Open at utterance, battle has now occurred. | The battle prediction was true as assessed at utterance. | [no](results/comparison-original-alternatives-later-battle.json) | [yes](results/comparison-selected-history-later-battle.json) | [no](results/comparison-time-of-assessment-later-battle.json) |
| Open at utterance, battle has now occurred. | The battle was necessary at utterance. | [no](results/comparison-original-alternatives-later-battle.json) | [no](results/comparison-selected-history-later-battle.json) | [no](results/comparison-time-of-assessment-later-battle.json) |

## Revisiting the inference

**Common ground** — Keep the same claim through assessment, judging necessity by the histories then live. Test what absence of a positive truth verdict licenses in a challenge.

**Assumption under review** — Drop the inference from a missing positive truth verdict directly to an obligation to withdraw a challenged prediction.

| Case | Claim to test | [Truth at assessment](readings/revision-truth-at-assessment.json) | [Truth on the course](readings/revision-truth-on-the-course.json) | [Defense on challenge](readings/revision-defense-on-challenge.json) |
| --- | --- | --- | --- | --- |
| At utterance the battle is open and will in fact take place. A proper challenger conclusively demonstrates the present openness of the event. | Require Jake to withdraw the positive prediction under the proposed norm of assertion. | [yes](results/revision-truth-at-assessment-both.json) | [no](results/revision-truth-on-the-course-neither.json) | [yes](results/revision-defense-on-challenge-retest.json) |
| The same future and the same open moment. A reasonable challenger doubts that the fleet has even sailed. Jake produces the accepted sailing log, meeting this lesser challenge. No proof of openness is offered. | Require Jake to withdraw the prediction under the proposed norm. | [yes](results/revision-truth-at-assessment-both.json) | [no](results/revision-truth-on-the-course-neither.json) | [no](results/revision-defense-on-challenge-retest.json) |

[Proposed reading](readings/reconsideration.json) — Drop the direct inference from lack of a positive truth verdict to a demand for withdrawal.

The same log can answer a lesser challenge while leaving a demonstrated possibility of peace unanswered.

**Limit** — The support rule covers this exchange and assumes acceptance of the sailing log for the lesser worry.

**Proofs** — [`after`](results/reconsideration-after.json)

## Sources

* [Ammonius, On Aristotle On Interpretation 9, trans. David Blank](../../sources/ammonius-on-aristotle-on-interpretation-9-trans-david-blank.json)
* [Aristotle, On Interpretation, Revised Oxford Translation](../../sources/aristotle-on-interpretation-revised-oxford-translation.json)
* [Boethius, On Aristotle On Interpretation 9, trans. Norman Kretzmann](../../sources/boethius-on-aristotle-on-interpretation-9-trans-norman-kretzmann.json)
* [David Hunt and Linda Zagzebski, Foreknowledge and Free Will, Stanford Encyclopedia of Philosophy](../../sources/david-hunt-and-linda-zagzebski-foreknowledge-and-free-will-stanford-encyclopedia-of.json)
* [Gloria Frost and Simo Knuuttila, Medieval Theories of Future Contingents, Stanford Encyclopedia of Philosophy](../../sources/gloria-frost-and-simo-knuuttila-medieval-theories-of-future-contingents-stanford.json)
* [Jamroga, Malvone and Murano, Natural Strategic Ability under Imperfect Information (2019)](../../sources/jamroga-malvone-and-murano-natural-strategic-ability-under-imperfect-information.json)
* [John MacFarlane, Future Contingents and Relative Truth](../../sources/john-macfarlane-future-contingents-and-relative-truth.json)
* [Richard Gaskin, Future Contingency and Classical Indeterminism](../../sources/richard-gaskin-future-contingency-and-classical-indeterminism.json)
* [William of Ockham, Predestination, God’s Foreknowledge, and Future Contingents](../../sources/william-of-ockham-predestination-gods-foreknowledge-and-future-contingents.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
