# Lewis · Counterfactual causation and preemption

Why credit Suzy’s throw if Billy’s stone would have broken the bottle anyway?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Preemption/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Preemption/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Preemption/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Preemption.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A chain through the flight](readings/original.json) | A link joins distinct actual events when the second occurs in every lowest-cost history with the first and is absent in every lowest-cost history without it. A finite chain of such links runs from the lead throw to the shattering if and only if the case is early and p exceeds 2. | [`preemption_iff`](results/original-preemption-iff.json) |
| [A difference in timing](readings/contrast.json) | The actual shattering is prompt. Every cheapest history without the lead throw has a shattering that is not prompt. Every cheapest history without the reserve throw has a prompt shattering. | [`timing_contrast`](results/contrast-timing-contrast.json) |

## Alternative assumptions

* [Can changing both stones’ timing distinguish the actual winner from its backup?](readings/alternatives.json)
* [Does holding Billy’s miss fixed identify Suzy as a cause of the break?](readings/boundary.json)

## Related arguments

Does rejecting reverse dependence secure the chain by which the first of two rivals causes a break?

* [Absence · Does denying the objector suffice to restore the chain?](readings/exchange-absence.json)
* [Retain · Does retaining both initiating events ensure the chain?](readings/exchange-retain.json)
* [Weighted · When do both inequalities needed for a chain hold under the proposed priorities?](readings/exchange-weighted.json)
* [Direction · Can the chain return even with cheap later convergence?](readings/exchange-direction.json)
* [Extent · Does avoiding a big violation and then maximizing total exact agreement always favor preserving the past?](readings/exchange-extent.json)

## Comparing interpretations

Does the first event count as an actual cause of this outcome?

Use the stated deterministic comparisons. Hold earlier starts fixed when testing the middle. Credit an actual course of production if withdrawing its origin would lose the outcome with the ordinary competing process kept at its actual value where a serious comparison permits this. Permit direct dependence. Exclude an invented separation of a threat from its only source. Negative answers withhold causal credit in the specified comparison, without denying local dependence.

| Case | Claim to test | [Dependence chains](readings/comparison-dependence-chains.json) | [Represented alternatives](readings/comparison-represented-alternatives.json) | [Supported alternatives](readings/comparison-supported-alternatives.json) |
| --- | --- | --- | --- | --- |
| Both rivals initiate. C blocks the reserve, and produces D. With C retained but D absent the effect is lost. Without C the reserve would succeed. The reserve can independently be kept inactive. | C caused the effect. | [yes](results/comparison-dependence-chains-leader.json) | [yes](results/comparison-represented-alternatives-leader.json) | [yes](results/comparison-supported-alternatives-leader.json) |
| Same circumstances. The reserve’s initiation produces no further event while C acts, and removing it leaves C and D intact. | The reserve’s initiation caused the effect. | [no](results/comparison-dependence-chains-inhibited.json) | [no](results/comparison-represented-alternatives-inhibited.json) | [no](results/comparison-supported-alternatives-inhibited.json) |
| C produces D and only D produces the outcome. No backup exists. | C caused the outcome. | [yes](results/comparison-dependence-chains-direct.json) | [yes](results/comparison-represented-alternatives-direct.json) | [yes](results/comparison-supported-alternatives-direct.json) |
| Two initiated processes. The reserve succeeds if D is missing even when C is present. Only the coarse outcome matters, with no other intermediates or independent hold on the reserve. | The chain through D suffices to establish C caused the outcome. | [no](results/comparison-dependence-chains-late.json) | [no](results/comparison-represented-alternatives-late.json) | [no](results/comparison-supported-alternatives-late.json) |
| Only the fall prompts a timely duck. Without ducking the falling rock kills. Otherwise the hiker survives. No fall means no peril. | The fall caused survival. | [yes](results/comparison-dependence-chains-rock.json) | [no](results/comparison-represented-alternatives-rock.json) | [no](results/comparison-supported-alternatives-rock.json) |
| Same as rock. Mark the rock’s late position a meter away, with no way for the threat to appear there absent the fall. | The fall caused survival. | [yes](results/comparison-dependence-chains-rock.json) | [yes](results/comparison-represented-alternatives-rock.json) | [no](results/comparison-supported-alternatives-rock.json) |
| The fall prompts ducking and triggers a device sending a rock past the hiker too late to react. It may also be triggered separately as a serious comparison. The hiker survives by ducking. | The fall caused survival. | [yes](results/comparison-dependence-chains-rock.json) | [yes](results/comparison-represented-alternatives-rock.json) | [yes](results/comparison-supported-alternatives-rock.json) |

## Revisiting the inference

**Common ground** — A suppressed intermediate event can expose or restore a backup, affecting credit for the initiating event.

**Assumption under review** — The backup’s status is settled independently of the intermediate event.

| Case | Claim to test | [Supported comparisons](readings/revision-supported-comparisons.json) | [Dependence chains](readings/revision-dependence-chains.json) | [Actual-value interventions](readings/revision-actual-value-interventions.json) | [Responding backup](readings/revision-responding-backup.json) |
| --- | --- | --- | --- | --- | --- |
| Both throw accurately. Suzy hits first. Billy hits an intact bottle exactly if he throws and Suzy misses. Either hit suffices. No separate prevention device is supplied. | Suzy’s throw is an individual cause of shattering. | [no](results/revision-supported-comparisons-inherited.json) | [no](results/revision-dependence-chains-inherited.json) | [yes](results/revision-actual-value-interventions-revised.json) | [yes](results/revision-responding-backup-downstream.json) |
| The same two throws and hit equations. Consider removing Billy’s throw and holding other variables only at their actual values. | Billy’s throw is an individual cause of shattering. | [no](results/revision-supported-comparisons-inherited.json) | [no](results/revision-dependence-chains-inherited.json) | [no](results/revision-actual-value-interventions-revised.json) | [no](results/revision-responding-backup-downstream.json) |

[Proposed reading](readings/reconsideration.json) — Admit a separate comparison for a backup hit that responds to interrupting the first hit. This is an additional hypothesis about permitted interventions.

Suppressing the middle while retaining the first throw activates the backup. Holding its hit at zero instead recovers credit for Suzy. The narrower repair keeps the earlier hiker judgments.

**Limit** — The intervention model tests individual causes only. Variable choice and the admissibility of a hold remain open.

**Proofs** — [`original`](results/reconsideration-original.json) · [`preserved`](results/reconsideration-preserved.json)

## Sources

* [Adam Elga, Statistical Mechanics and the Asymmetry of Counterfactual Dependence (2001)](../../sources/adam-elga-statistical-mechanics-and-the-asymmetry-of-counterfactual-dependence-2001.json)
* [Christopher Hitchcock, The Intransitivity of Causation Revealed in Equations and Graphs (2001)](../../sources/christopher-hitchcock-the-intransitivity-of-causation-revealed-in-equations-and.json)
* [David Lewis, Causation (1973)](../../sources/david-lewis-causation-1973.json)
* [David Lewis, Causation as Influence, extended version in Causation and Counterfactuals (2004)](../../sources/david-lewis-causation-as-influence-extended-version-in-causation-and-counterfactuals.json)
* [David Lewis, Counterfactual Dependence and Time’s Arrow (1979)](../../sources/david-lewis-counterfactual-dependence-and-times-arrow-1979.json)
* [Joseph Y. Halpern, A Modification of the Halpern–Pearl Definition of Causality (2015)](../../sources/joseph-y-halpern-a-modification-of-the-halpernpearl-definition-of-causality-2015.json)
* [Joseph Y. Halpern and Judea Pearl, Causes and Explanations, Part I (2005)](../../sources/joseph-y-halpern-and-judea-pearl-causes-and-explanations-part-i-2005.json)
* [Peter Menzies and Helen Beebee, Counterfactual Theories of Causation, Stanford Encyclopedia of Philosophy](../../sources/peter-menzies-and-helen-beebee-counterfactual-theories-of-causation-stanford-2.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
