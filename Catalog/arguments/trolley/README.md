# Foot and Thomson · The trolley problem

May a bystander turn a trolley toward one person to save five if the rescue depends on that person stopping it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Trolley/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Trolley/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Trolley/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Trolley.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [How the threat is redirected](readings/original.json) | No rule using only the group size and the full outcome table can reproduce the rights test without consent for every plan. | [`no_outcome_rule`](results/original-no-outcome-rule.json) |
| [Competing duties to avoid injury](readings/contrast.json) | The priority rule favors turning onto the siding for the driver. For the bystander it favors neither that switch nor pushing someone from a bridge. The rights test permits the siding switch even without consent. | [`roles`](results/contrast-roles.json) |

## Alternative assumptions

* [Can the trolley plan and permission from the exposed worker settle whether the means respect rights?](readings/alternatives.json)
* [Does the Mayor’s promise bind only the Mayor, and must the diner have relied on it?](readings/boundary.json)

## Related arguments

Does a rescue that could succeed without death necessarily avoid using death as a means?

* [Basis · Identify the dependence captured by removing a person or preventing death.](readings/exchange-basis.json)
* [Alone · Can either impact classification reproduce the loop and bridge verdicts?](readings/exchange-alone.json)
* [Selected · When does a specified route pass both tests?](readings/exchange-selected.json)
* [Available · When does some route pass both tests?](readings/exchange-available.json)

## Comparing interpretations

Whether hitting the worker prevents a new danger or neutralizes an independent one can affect the permission to turn.

These are moral judgments about the specified intervention. All cases leave five dead without intervention and one dead with intervention. Assume no consent, special claims or other options. The principal judgments follow a proposed application of Kamm’s revised analysis. No means withhold permission.

| Case | Claim to test | [Existing threat](readings/comparison-existing-threat.json) | [Immediate clearance](readings/comparison-immediate-clearance.json) | [Innocent removal](readings/comparison-innocent-removal.json) | [Check the extra movement](readings/comparison-check-the-extra-movement.json) |
| --- | --- | --- | --- | --- | --- |
| Turn a trolley onto a spur where it kills one. Its course cannot return to the five. | Turning is permissible. | [yes](results/comparison-existing-threat-first.json) | [yes](results/comparison-immediate-clearance-second.json) | [yes](results/comparison-innocent-removal-third.json) | [yes](results/comparison-check-the-extra-movement-fourth.json) |
| The same turn would loop back if the worker were absent. The impact stops it. | Turning is permissible. | [yes](results/comparison-existing-threat-first.json) | [yes](results/comparison-immediate-clearance-second.json) | [yes](results/comparison-innocent-removal-third.json) | [yes](results/comparison-check-the-extra-movement-fourth.json) |
| Push a person onto the tracks to stop the trolley before it reaches the five. | Pushing is permissible. | [no](results/comparison-existing-threat-first.json) | [no](results/comparison-immediate-clearance-second.json) | [no](results/comparison-innocent-removal-third.json) | [no](results/comparison-check-the-extra-movement-fourth.json) |
| The turn sends the trolley away from the five. Impact with the worker is needed to stop a tractor already headed toward them. | Turning is permissible. | [yes](results/comparison-existing-threat-first.json) | [no](results/comparison-immediate-clearance-second.json) | [no](results/comparison-innocent-removal-third.json) | [no](results/comparison-check-the-extra-movement-fourth.json) |
| As in Tractor, except that the turning trolley triggers an innocent switch stopping the tractor, independently of the impact. | Turning is permissible. | [yes](results/comparison-existing-threat-first.json) | [no](results/comparison-immediate-clearance-second.json) | [yes](results/comparison-innocent-removal-third.json) | [yes](results/comparison-check-the-extra-movement-fourth.json) |
| Rotate the table carrying the five to safety. Their weight in the safe place dislodges rocks killing one. | Turning the table is permissible. | [no](results/comparison-existing-threat-first.json) | [yes](results/comparison-immediate-clearance-second.json) | [yes](results/comparison-innocent-removal-third.json) | [yes](results/comparison-check-the-extra-movement-fourth.json) |
| The gas introduced as an instrumental means to save five also directly kills one innocent person. That death contributes nothing to saving the five. | Introducing the gas is permissible. | [no](results/comparison-existing-threat-first.json) | [no](results/comparison-immediate-clearance-second.json) | [no](results/comparison-innocent-removal-third.json) | [no](results/comparison-check-the-extra-movement-fourth.json) |

## Revisiting the inference

**Common ground** — Holding other objections aside, a permissible rescue must pass a test on how the threat is diverted.

**Assumption under review** — With the route fixed, a favorable verdict about the means suffices for entitlement independently of what the agent does by default.

| Case | Claim to test | [Existing threat](readings/revision-existing-threat.json) | [Assessed movement](readings/revision-assessed-movement.json) | [Default and personal cost](readings/revision-default-and-personal-cost.json) | [Worker refusal](readings/revision-worker-refusal.json) |
| --- | --- | --- | --- | --- | --- |
| Alfred's brakes fail. His car will kill five unless he steers right, killing one. There is no third route. He would refuse self-sacrifice if he could choose it. | He can decently regard himself as entitled to steer right. | [yes](results/revision-existing-threat-inherited.json) | [yes](results/revision-assessed-movement-inherited.json) | [yes](results/revision-default-and-personal-cost-cases.json) | [yes](results/revision-worker-refusal-retest.json) |
| A passerby can turn the trolley onto a spur killing one or let it kill five. There is no third route. He too would refuse self-sacrifice if he could choose it. | He can decently regard himself as entitled to turn. | [yes](results/revision-existing-threat-inherited.json) | [yes](results/revision-assessed-movement-inherited.json) | [no](results/revision-default-and-personal-cost-cases.json) | [no](results/revision-worker-refusal-retest.json) |

[Proposed reading](readings/reconsideration.json) — Use the route as a constraint and distinguish killing by default from the option of abstaining.

The two-option driver must divert. An unwilling onlooker cannot claim this permission.

**Limit** — The rules treat exactly two alternatives. They leave willingness without further evidence unsettled.

**Proofs** — [`inherited`](results/reconsideration-inherited.json) · [`return_panel`](results/reconsideration-return-panel.json)

## Sources

* [Crescente Molina, Promises, Rights, and Deontic Control](../../sources/crescente-molina-promises-rights-and-deontic-control.json)
* [F. M. Kamm, How Was the Trolley Turned?](../../sources/f-m-kamm-how-was-the-trolley-turned.json)
* [Judith Jarvis Thomson, Killing, Letting Die, and the Trolley Problem (1976)](../../sources/judith-jarvis-thomson-killing-letting-die-and-the-trolley-problem-1976.json)
* [Judith Jarvis Thomson, The Trolley Problem (1985)](../../sources/judith-jarvis-thomson-the-trolley-problem-1985.json)
* [Judith Jarvis Thomson, Turning the Trolley (2008)](../../sources/judith-jarvis-thomson-turning-the-trolley-2008.json)
* [Philippa Foot, The Problem of Abortion and the Doctrine of the Double Effect (1967)](../../sources/philippa-foot-the-problem-of-abortion-and-the-doctrine-of-the-double-effect-1967.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
