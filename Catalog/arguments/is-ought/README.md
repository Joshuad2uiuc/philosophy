# Hume · The is–ought gap

Can the fact that an agent cannot perform an action settle whether the agent has a duty to perform it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/IsOught/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/IsOught/Readings.lean) · [Comparison](../../../Philosophy/Arguments/IsOught/Comparison.lean) · [Revision](../../../Philosophy/Arguments/IsOught.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [A limited barrier](readings/original.json) | G does not entail C. Some model satisfies the given premises while the proposed conclusion is false. | [`Barrier.limited_general`](results/original-barrier-limited-general.json) |
| [Inability rules out a duty](readings/contrast.json) | The claim that the action is impossible has a model and survives every change of standard. It entails that the action is not obligatory, even though this conclusion can change with the standard in other models. From any model of impossibility, every change still preserves the conclusion. This meets the exception in the barrier argument. | [`DML.mavrodes`](results/contrast-dml-mavrodes.json) |

## Alternative assumptions

* [When an agent cannot do something, which changes in the moral standard preserve the absence of a duty, and which still permit disagreement about prohibition?](readings/alternatives.json)
* [When fortune prevents a benevolent person from helping, does weaker approval make the person less virtuous?](readings/boundary.json)

## Related arguments

If a competent speaker promises to pay, what explains the step from the utterance to what the speaker ought to do?

* [Practice · F gives an undertaking, debt absent release and a demand under E.](readings/exchange-practice.json)
* [Internal · The episode settles payment within this practice.](readings/exchange-internal.json)
* [Choices · The same facts entail O across all S.](readings/exchange-choices.json)
* [Priority · Every ideal choice pays.](readings/exchange-priority.json)
* [Restricted · Every permitted shift from the premises ends in O.](readings/exchange-restricted.json)
* [Reported · Both speakers’ standards require payment.](readings/exchange-reported.json)
* [Adopt · The receiving standard requires payment.](readings/exchange-adopt.json)

## Comparing interpretations

Which judgments about an agent’s duty follow from settled facts and an explicitly indicated standard?

Use open histories at one moment and a nonempty set of ideal histories among them. A personal duty to see to q must apply on every ideal history and concern something the agent can secure by a choice that makes a difference against at least one open history. Distinguish seeing to nonoccurrence from refraining, which is seeing to it that one does not see to q. A negative verdict withholds the stated inference.

| Case | Claim to test | [Ideal occurrence](readings/comparison-ideal-occurrence.json) | [Guaranteed result](readings/comparison-guaranteed-result.json) | [Deliberative agency](readings/comparison-deliberative-agency.json) |
| --- | --- | --- | --- | --- |
| No open history has q. Any nonempty ideal selection is admitted. | The agent has no duty to secure q. | [yes](results/comparison-ideal-occurrence-denial.json) | [yes](results/comparison-guaranteed-result-denial.json) | [yes](results/comparison-deliberative-agency-denial.json) |
| No open history has q. Any nonempty ideal selection is admitted. | The agent has a personal duty to ensure that q does not happen. | [yes](results/comparison-ideal-occurrence-opposite.json) | [yes](results/comparison-guaranteed-result-opposite.json) | [no](results/comparison-deliberative-agency-opposite.json) |
| No open history has q. Any nonempty ideal selection is admitted. | The agent must genuinely refrain from securing q. | [yes](results/comparison-ideal-occurrence-inevitable.json) | [yes](results/comparison-guaranteed-result-inevitable.json) | [no](results/comparison-deliberative-agency-inevitable.json) |
| One choice leaves q or its failure open. The other guarantees failure. Only the successful history is ideal. | There is no personal duty to secure q. | [no](results/comparison-ideal-occurrence-risk.json) | [yes](results/comparison-guaranteed-result-risk.json) | [yes](results/comparison-deliberative-agency-risk.json) |
| Same risky choices and ideal history. | The agent must refrain from securing q. | [no](results/comparison-ideal-occurrence-risk.json) | [yes](results/comparison-guaranteed-result-risk.json) | [no](results/comparison-deliberative-agency-risk.json) |
| Fred and Ginger independently choose whether to arrange the dance. It happens if either arranges. Only Fred arranges on the sole ideal history. | Fred must see to the dance. | [yes](results/comparison-ideal-occurrence-partners.json) | [yes](results/comparison-guaranteed-result-partners.json) | [yes](results/comparison-deliberative-agency-partners.json) |
| Same dance. The event described as Fred dancing with Ginger is identical to Ginger dancing with Fred. | Ginger likewise has the duty to see to it. | [yes](results/comparison-ideal-occurrence-partners.json) | [no](results/comparison-guaranteed-result-partners.json) | [no](results/comparison-deliberative-agency-partners.json) |
| Same dance. Ginger could arrange it herself, but in the ideal history she leaves it to Fred. | Ginger must refrain from seeing to it. | [no](results/comparison-ideal-occurrence-partners.json) | [yes](results/comparison-guaranteed-result-partners.json) | [yes](results/comparison-deliberative-agency-partners.json) |

## Revisiting the inference

**Common ground** — An agent must see to a result if each ideal choice secures it and a failure remains possible.

**Assumption under review** — The agent can distinguish the actual location before acting.

| Case | Claim to test | [Deliberative agency](readings/revision-deliberative-agency.json) | [Guarantee](readings/revision-guarantee.json) | [Expected lives](readings/revision-expected-lives.json) | [Guaranteed lives](readings/revision-guaranteed-lives.json) |
| --- | --- | --- | --- | --- | --- |
| Ten miners are in one of two equally plausible shafts. The rescuers cannot locate them. Blocking the occupied shaft saves ten, blocking the other saves none, leaving both open saves nine. Only lives saved matter. | The rescuers ought now to leave both open. | [no](results/revision-deliberative-agency-inherited.json) | [no](results/revision-guarantee-inherited.json) | [yes](results/revision-expected-lives-revised.json) | [yes](results/revision-guaranteed-lives-worst.json) |
| The very same choice. In fact the miners are in A. Were the choice evaluated on that information alone, blocking A would be best. The rescuers lack that information. | The rescuers ought now to block A. | [yes](results/revision-deliberative-agency-inherited.json) | [yes](results/revision-guarantee-inherited.json) | [no](results/revision-expected-lives-revised.json) | [no](results/revision-guaranteed-lives-worst.json) |

[Proposed reading](readings/reconsideration.json) — Keep the agency requirement. Select the standard using the rescuer’s information, applying the fully informed ranking only once the location is given.

The new probes leave expected lives and guaranteed lives tied as accounts of advice. At odds of ten to one the two rankings favor different actions.

**Limit** — Neither the historical demand for an explanation nor the semantics of the conditionals fixes this particular ranking.

**Proofs** — [`choosing`](results/reconsideration-choosing.json) · [`original`](results/reconsideration-original.json)

## Sources

* [David Hume, A Treatise of Human Nature](../../sources/david-hume-a-treatise-of-human-nature.json)
* [George I. Mavrodes, ‘Is’ and ‘Ought’, 1964](../../sources/george-i-mavrodes-is-and-ought-1964.json)
* [Gillian Russell, How to Prove Hume’s Law, 2022](../../sources/gillian-russell-how-to-prove-humes-law-2022.json)
* [John Horty and Nuel Belnap, The Deliberative Stit, 1995](../../sources/john-horty-and-nuel-belnap-the-deliberative-stit-1995.json)
* [John R. Searle, How to Derive ‘Ought’ from ‘Is’, 1964](../../sources/john-r-searle-how-to-derive-ought-from-is-1964.json)
* [Ka Wing Kwok, Reading Hume’s ‘Of the Standard of Taste’: Taking Hume Seriously, Lingnan University, 2014](../../sources/ka-wing-kwok-reading-humes-of-the-standard-of-taste-taking-hume-seriously-lingnan.json)
* [Niko Kolodny and John MacFarlane, Ifs and Oughts, 2010](../../sources/niko-kolodny-and-john-macfarlane-ifs-and-oughts-2010.json)
* [Teo Grünberg, An Analysis of John R. Searle’s How to Derive ‘Ought’ from ‘Is’](../../sources/teo-grunberg-an-analysis-of-john-r-searles-how-to-derive-ought-from-is.json)
* [Wesley Buckwalter and John Turri, Inability and Obligation in Moral Judgment](../../sources/wesley-buckwalter-and-john-turri-inability-and-obligation-in-moral-judgment.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
