# Parfit · Personal identity and fission

If either half of a divided brain would preserve what matters in survival, does transplanting both preserve it for both recipients?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Fission/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Fission/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Fission/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Fission.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [What matters can branch](readings/original.json) | The left and right branches both receive concern, and the resulting survival relation cannot be interpreted as personal identity. | [`double_success`](results/original-double-success.json) |
| [Identity remains a further question](readings/contrast.json) | Adding successes preserves the existence of a beneficiary but can displace a particular one. In each case the links are compatible with personal identity. When both succeed, only the first recipient counts. | [`weak_survival`](results/contrast-weak-survival.json) |

## Alternative assumptions

* [Can a comparative score replace arbitrary priority after fission?](readings/alternatives.json)
* [Can adjacent stages settle which persons continue through division and reunion?](readings/boundary.json)

## Related arguments

Does the account of quasi-memory justify counting both recipients of a divided brain?

* [Cause · All quasi-memories can be assigned as own under one identity relation iff their recipients number at most one.](readings/exchange-cause.json)
* [Neutral · Both distinct quasi-rememberers merit concern even though no single identity relation can make both memories their own.](readings/exchange-neutral.json)
* [Contextual · Both can count under contextual qualification when the visit and family ties survive.](readings/exchange-contextual.json)
* [Self · Direct concern for the personally qualified roster admits an identity interpretation.](readings/exchange-self.json)
* [Operation · Each beneficiary persists on enlargement, making double success available given isolated success.](readings/exchange-operation.json)

## Comparing interpretations

Do the later actions retain a direct connection to the predecessor's intention of the kind claimed to branch?

Say yes when the specified actions carry out the particular plan directly through its inheritance. For divergent personal assignments a distinction must be available to the planner beforehand. Count the execution of a plan without requiring identity. Treat distinct new recipients as different people from the planner.

| Case | Claim to test | [Effective influence](readings/comparison-effective-influence.json) | [Acting oneself](readings/comparison-acting-oneself.json) | [Executing an assignable plan](readings/comparison-executing-an-assignable-plan.json) |
| --- | --- | --- | --- | --- |
| One continuing agent plans a Scottish holiday in advance and carries out that very plan at departure. | The holiday action qualifies. | [yes](results/comparison-effective-influence-arranged.json) | [yes](results/comparison-acting-oneself-personal.json) | [yes](results/comparison-executing-an-assignable-plan-inherited.json) |
| The same agent books the holiday but abandons the plan before departure and stays home. | The specified holiday action qualifies. | [no](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [no](results/comparison-executing-an-assignable-plan-inherited.json) |
| Two distinct new recipients inherit one instruction to continue the old career and both directly carry it out. | Both actions qualify. | [yes](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [yes](results/comparison-executing-an-assignable-plan-inherited.json) |
| Two distinct new recipients are identified in advance by handedness. One continues, one changes careers, each directly implementing the corresponding inherited instruction. | Both actions qualify. | [yes](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [yes](results/comparison-executing-an-assignable-plan-inherited.json) |
| The predecessor means to designate one particular recipient to continue and the other to change but has no prior way to distinguish them. Later their actions happen to match that distribution. | Both actions qualify as the execution of those assignments. | [no](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [no](results/comparison-executing-an-assignable-plan-inherited.json) |
| As in diverge, except that the one assigned a new career reconsiders and keeps the old career. | Both actions qualify. | [no](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [no](results/comparison-executing-an-assignable-plan-inherited.json) |
| Separate agents make the intended choices because of incentives arranged for them. Neither inherits the plan. | Both actions qualify. | [yes](results/comparison-effective-influence-arranged.json) | [no](results/comparison-acting-oneself-personal.json) | [no](results/comparison-executing-an-assignable-plan-inherited.json) |
| One continuing agent directly carries out the inherited plan to continue work after the other half of the brain is destroyed. | The action qualifies. | [yes](results/comparison-effective-influence-arranged.json) | [yes](results/comparison-acting-oneself-personal.json) | [yes](results/comparison-executing-an-assignable-plan-inherited.json) |

## Revisiting the inference

**Common ground** — A direct intentional link can be exhibited by executing an assignable plan through inheritance.

**Assumption under review** — The earlier and later endpoints of interest are adjacent participants in one transfer of a plan.

| Case | Claim to test | [Executing the original assignment](readings/revision-executing-the-original-assignment.json) | [Acting oneself](readings/revision-acting-oneself.json) | [Chain of successful plans](readings/revision-chain-of-successful-plans.json) | [Chain of particular executions](readings/revision-chain-of-particular-executions.json) |
| --- | --- | --- | --- | --- | --- |
| A passes a plan to a fused successor B who carries it out and makes a fresh plan inherited and carried out by C after division. C does not directly execute A’s plan. These are the only specified links. | The described intentional links exhibit a chain from A to C. | [no](results/revision-executing-the-original-assignment-endpoints.json) | [no](results/revision-acting-oneself-endpoints.json) | [yes](results/revision-chain-of-successful-plans-first-only.json) | [yes](results/revision-chain-of-particular-executions-retest.json) |
| A and a later independent C each pass compatible plans to one still later fused individual B, who acts on each. The only specified links run from A and C respectively into B. | The described intentional links exhibit a chain from A to C. | [no](results/revision-executing-the-original-assignment-endpoints.json) | [no](results/revision-acting-oneself-endpoints.json) | [no](results/revision-chain-of-successful-plans-first-only.json) | [no](results/revision-chain-of-particular-executions-retest.json) |

[Proposed reading](readings/reconsideration.json) — Use direct execution for one link and a forward chain of individual executions for the continuity at issue. Keep one assignable policy for the relevant siblings.

One intermediary can connect the endpoints by carrying out one plan and setting a new one. Two predecessors can each have such a connection to the same successor without having it to each other.

**Limit** — The histories stipulate direct inheritance. A single chain of executed plans may be too little to count as the full psychological continuity that matters in survival.

**Proofs** — [`local_criterion`](results/reconsideration-local-criterion.json) · [`together`](results/reconsideration-together.json)

## Sources

* [David Lewis, Survival and Identity](../../sources/david-lewis-survival-and-identity.json)
* [Derek Parfit, Personal Identity (1971)](../../sources/derek-parfit-personal-identity-1971.json)
* [Harold W. Noonan, The Possibility of Reincarnation (1990)](../../sources/harold-w-noonan-the-possibility-of-reincarnation-1990.json)
* [Hywel David Lewis, The Elusive Self](../../sources/hywel-david-lewis-the-elusive-self.json)
* [Marya Schechtman, Memory and Identity](../../sources/marya-schechtman-memory-and-identity.json)
* [Richard Swinburne, Response to Essays on Are We Bodies or Souls? (2021)](../../sources/richard-swinburne-response-to-essays-on-are-we-bodies-or-souls-2021.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
