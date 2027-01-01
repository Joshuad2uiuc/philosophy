# Perry · The essential indexical

Must the shopper be sure the sugar is spilling from his own cart before it makes sense to inspect it?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/EssentialIndexical/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/EssentialIndexical/Readings.lean) · [Comparison](../../../Philosophy/Arguments/EssentialIndexical/Comparison.lean) · [Revision](../../../Philosophy/Arguments/EssentialIndexical.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Recognizing oneself as the shopper](readings/original.json) | For any cue, the supported claims about the world alone stay the same and the strict preference switches from following to inspecting if and only if three conditions hold. The cue keeps at least one original location per initially possible world, inspection could initially fail, and it succeeds in every remaining possibility. | [`reversal`](results/original-reversal.json) |
| [Degrees of belief about who one is](readings/contrast.json) | The worst-case rule favors following. Inspection has lower average cost with success and failure weights of 6 and 2. It loses that advantage with weights of 4 and 4. | [`Store.risk`](results/contrast-store-risk.json) |

## Alternative assumptions

* [Can a cue change the preferred action without changing any probability over worlds?](readings/alternatives.json)
* [Can Perry’s decision change while every possible world and every possible identity stays open?](readings/boundary.json)

## Related arguments

When is knowing whose cart leaks enough to make inspection a usable action?

* [Plan · When can a planner select an inspection that strictly beats following?](readings/exchange-plan.json)
* [Public · Can changing only possible identities reverse the availability of a successful public plan?](readings/exchange-public.json)
* [Movement · When can a name be converted into the right movement?](readings/exchange-movement.json)
* [Store · Which access conditions recover the original change?](readings/exchange-store.json)

## Comparing interpretations

When does a shared reason for wanting the mess stopped license predicting another shopper’s own inspection?

Yes requires transfer under the stipulated deliberative conditions. Assume competent reasoning and sufficient motivation when the desired result is assigned to the agent’s own action and no better alternative is given. In all normal cases, keep the desires and background for this deliberation fixed. Withhold conclusions about execution unless compliance and opportunity are supplied.

| Case | Claim to test | [Absolute reason](readings/comparison-absolute-reason.json) | [Own effective move](readings/comparison-own-effective-move.json) | [Actual identity](readings/comparison-actual-identity.json) | [Ordinary performance](readings/comparison-ordinary-performance.json) |
| --- | --- | --- | --- | --- | --- |
| Two normal shoppers know that John’s bag is leaking and both want the leak stopped. One is John, the other knows she is not. Only inspection by the owner is believed effective. | The second is thereby motivated to inspect her own bag. | [yes](results/comparison-absolute-reason-transfer.json) | [no](results/comparison-own-effective-move-transfer.json) | [no](results/comparison-actual-identity-external.json) | [no](results/comparison-ordinary-performance-transfer.json) |
| In separate occurrences two normal shoppers each take themselves to be the one whose inspection would stop the leak. They are different people. | Predict motivation in each to inspect their own cart. | [no](results/comparison-absolute-reason-first-person.json) | [yes](results/comparison-own-effective-move-first-person.json) | [no](results/comparison-actual-identity-external.json) | [yes](results/comparison-ordinary-performance-first-person.json) |
| The second is in that first-person state but mistaken about whose bag is leaking. | She is still motivated to inspect her own bag. | [no](results/comparison-absolute-reason-mistake.json) | [yes](results/comparison-own-effective-move-mistake.json) | [no](results/comparison-actual-identity-external.json) | [yes](results/comparison-ordinary-performance-mistake.json) |
| Same mistake. Her bag is intact, and checking unloads nothing in another cart. | Her inspection stops the leak. | [no](results/comparison-absolute-reason-mistake.json) | [no](results/comparison-own-effective-move-mistake.json) | [no](results/comparison-actual-identity-no-carry.json) | [no](results/comparison-ordinary-performance-mistake.json) |
| As in each, under normal conditions without separately specifying execution. | Both actually perform their own inspection. | [no](results/comparison-absolute-reason-execution.json) | [no](results/comparison-own-effective-move-execution.json) | [no](results/comparison-actual-identity-no-carry.json) | [yes](results/comparison-ordinary-performance-execution.json) |
| As in each. Each acts on the decisive motivation with full opportunity. | Both perform their own inspection. | [no](results/comparison-absolute-reason-execution.json) | [yes](results/comparison-own-effective-move-execution.json) | [no](results/comparison-actual-identity-no-carry.json) | [yes](results/comparison-ordinary-performance-execution.json) |
| As in each. The second person is physically prevented from inspecting. | Both perform their own inspection. | [no](results/comparison-absolute-reason-execution.json) | [no](results/comparison-own-effective-move-execution.json) | [no](results/comparison-actual-identity-no-carry.json) | [no](results/comparison-ordinary-performance-execution.json) |
| Al and Betty both want the bear to leave. Both take Al’s curling up to be the sole effective move and identify themselves correctly. | This motivates Betty to curl up. | [yes](results/comparison-absolute-reason-transfer.json) | [no](results/comparison-own-effective-move-transfer.json) | [no](results/comparison-actual-identity-external.json) | [no](results/comparison-ordinary-performance-transfer.json) |
| In separate cases each of Al and Betty takes their own curling up as the sole effective move toward the shared goal. Both deliberate normally. | Predict motivation in each to curl up. | [no](results/comparison-absolute-reason-first-person.json) | [yes](results/comparison-own-effective-move-first-person.json) | [no](results/comparison-actual-identity-external.json) | [yes](results/comparison-ordinary-performance-first-person.json) |

## Revisiting the inference

**Common ground** — Require that the deliberator take the relevant move to be their own. Distinguish motivation from execution.

**Assumption under review** — Withdraw the assumption that the appropriate instant for the agent's move is fixed across the represented centers.

| Case | Claim to test | [Particular person](readings/revision-particular-person.json) | [Own move](readings/revision-own-move.json) | [Own move now](readings/revision-own-move-now.json) |
| --- | --- | --- | --- | --- |
| The professor identifies himself as due to attend, knows the appointment at noon and learns that it is starting now. He wants to set off at the start. | Infer motivation to depart now under the decisive means assumption. | [yes](results/revision-particular-person-old.json) | [yes](results/revision-own-move-old.json) | [yes](results/revision-own-move-now-response.json) |
| Same professor, self-identification, clock time, schedule and desires. He still thinks it may be earlier and has no other indication that the meeting is beginning. | Infer the same decisive motivation to depart now. | [yes](results/revision-particular-person-old.json) | [yes](results/revision-own-move-old.json) | [no](results/revision-own-move-now-response.json) |

[Proposed reading](readings/reconsideration.json) — For an immediate motive under a strict appointment, require both personal and temporal alignment.

The professor can identify himself and the appointment before locating his present move in it.

**Limit** — The example leaves out uncertainty in the choice of means, travel time and execution.

**Proofs** — [`bell_only`](results/reconsideration-bell-only.json) · [`shopper`](results/reconsideration-shopper.json)

## Sources

* [Andreas Stokke, Navigation and Indexical Thought](../../sources/andreas-stokke-navigation-and-indexical-thought.json)
* [David Lewis, Attitudes De Dicto and De Se (1979)](../../sources/david-lewis-attitudes-de-dicto-and-de-se-1979.json)
* [Dilip Ninan, De Se Attitudes and Action](../../sources/dilip-ninan-de-se-attitudes-and-action.json)
* [Herman Cappelen and Josh Dever, Action without the First Person Perspective (2017 draft)](../../sources/herman-cappelen-and-josh-dever-action-without-the-first-person-perspective-2017.json)
* [John Perry, The Problem of the Essential Indexical (1979)](../../sources/john-perry-the-problem-of-the-essential-indexical-1979.json)
* [Stephan Torre and Clas Weber, What Is Special about De Se Attitudes?](../../sources/stephan-torre-and-clas-weber-what-is-special-about-de-se-attitudes.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
