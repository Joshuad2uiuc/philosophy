# Putnam · Multiple realizability

If pain plays the same role in two species, can differences in their nervous systems rule out a shared physical kind?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/MultipleRealizability/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/MultipleRealizability/Readings.lean) · [Comparison](../../../Philosophy/Arguments/MultipleRealizability/Comparison.lean) · [Revision](../../../Philosophy/Arguments/MultipleRealizability.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [One physical kind for every instance](readings/original.json) | Both starting states are in pain and have different physical labels, yet they produce identical withdrawal responses for every finite input sequence. Within each design, one wire setting picks out exactly the states in pain. Across designs, a union of physical labels picks out exactly those states, but no single label does. | [`multiple_realization`](results/original-multiple-realization.json) |
| [Comparable levels of detail](readings/contrast.json) | The two example alarms have different levels. No single level identifies pain across all states. A threshold does, but no classification using only the wire setting can. | [`common_magnitude`](results/contrast-common-magnitude.json) |

## Alternative assumptions

* [Do two locally separable designs necessarily admit a single physical threshold for pain?](readings/alternatives.json)
* [Can restored movement tell us whether a silent animal registered an earlier injury?](readings/boundary.json)

## Related arguments

Which physical state counts as pain for an individual whose own responses depart from the responses typical of the species?

* [Actual · Is the role occupant the alarm in the current organization, and does one physical atom cover both ordinary cases?](readings/exchange-actual.json)
* [Usual setting · For any assignment, is there a local correlate and a union of labels matching the normally occupied role?](readings/exchange-usual-setting.json)
* [Lineage · Can a lineage verdict depart from actual role while preserving the ordinary comparison?](readings/exchange-lineage.json)
* [Survey · Does a definite majority in each containing group preserve the exceptional verdict across groups?](readings/exchange-survey.json)
* [Balanced · Can an exceptional human favor humanity over the genus while the robot favors robots over humanity?](readings/exchange-balanced.json)
* [Unequal · Which weights yield all six strict comparisons?](readings/exchange-unequal.json)
* [Choice · Does successful ranking settle the exceptional case and restore one common physical kind?](readings/exchange-choice.json)

## Comparing interpretations

Does this common psychological type defeat the demand for a single physical type across species?

Yes means every admissible physical candidate fails somewhere in the stipulated possibilities. No leaves the demand live, without proving identity. Two pains A,B and two quiet states C,D exhaust the test. Letters indicate the membership of a class. Unless stated otherwise each state has its own physical label. Grant independent physical classifications and, for a union of labels, a nonempty profile of common physical powers possessed jointly just by its members. The listed powers exhaust those available to support a union.

| Case | Claim to test | [Recognized kinds](readings/comparison-recognized-kinds.json) | [Extensional unions](readings/comparison-extensional-unions.json) | [Causal overlap](readings/comparison-causal-overlap.json) |
| --- | --- | --- | --- | --- |
| One label covers AB and neither quiet state. No further comparison of powers. | Pain defeats the universal type demand. | [no](results/comparison-recognized-kinds-independent.json) | [no](results/comparison-extensional-unions-independent.json) | [no](results/comparison-causal-overlap-independent.json) |
| Four fine labels differ. An independent physical classification also recognizes AB as one mechanism with varying parameters. | Pain defeats the demand. | [no](results/comparison-recognized-kinds-independent.json) | [no](results/comparison-extensional-unions-independent.json) | [no](results/comparison-causal-overlap-independent.json) |
| The two different realizers have powers A and B separately. Their only connection here is that they realize pain. | Pain defeats the demand. | [yes](results/comparison-recognized-kinds-simple.json) | [no](results/comparison-extensional-unions-simple.json) | [yes](results/comparison-causal-overlap-causal-cases.json) |
| One common power ABC, also borne by a quiet state. No other shared powers. | Pain defeats the demand. | [yes](results/comparison-recognized-kinds-simple.json) | [no](results/comparison-extensional-unions-simple.json) | [yes](results/comparison-causal-overlap-causal-cases.json) |
| Powers ABC and ABD. No independent kind assigned to AB. | Pain defeats the demand. | [yes](results/comparison-recognized-kinds-simple.json) | [no](results/comparison-extensional-unions-simple.json) | [no](results/comparison-causal-overlap-causal-cases.json) |
| Power AB. No independent kind assigned to AB. | Pain defeats the demand. | [yes](results/comparison-recognized-kinds-simple.json) | [no](results/comparison-extensional-unions-simple.json) | [no](results/comparison-causal-overlap-causal-cases.json) |
| Physical labels AC, B and D. No common powers. | Pain defeats the demand. | [yes](results/comparison-recognized-kinds-independent.json) | [yes](results/comparison-extensional-unions-independent.json) | [yes](results/comparison-causal-overlap-independent.json) |
| Each individual label has its own regular effects. No shared physical power or recognized broad kind connects the pains. | Pain rules out the kind bridge required for Fodor's strict reduction in this inventory. | [yes](results/comparison-recognized-kinds-network.json) | [no](results/comparison-extensional-unions-network.json) | [yes](results/comparison-causal-overlap-network.json) |

## Revisiting the inference

**Common ground** — The physical candidate must cover all pains and exclude all quiet states across the comparisons in question.

**Assumption under review** — One fixed inventory of powers in the calibration population suffices.

| Case | Claim to test | [Named](readings/revision-named.json) | [Causal](readings/revision-causal.json) | [Fixed coding](readings/revision-fixed-coding.json) |
| --- | --- | --- | --- | --- |
| A and B alone have a common diagnostic power in calibration. Each state has its own name. Independent checks of the same coding across tasks and populations constrain all admitted continuations to preserve that diagnostic distinction. | There is a candidate that survives the transfer test. | [no](results/revision-named-before.json) | [yes](results/revision-causal-before.json) | [yes](results/revision-fixed-coding-robust.json) |
| Same calibration and separate names. The sole common indicator is an electrical peak. The comparison allows the quiet state C to generate the same peak in the second population. | The calibration warrants a candidate covering both populations under all admitted continuations. | [no](results/revision-named-before.json) | [yes](results/revision-causal-before.json) | [no](results/revision-fixed-coding-after.json) |

[Proposed reading](readings/reconsideration.json) — Identify one group of powers whose joint presence coincides with the target in every admissible continuation.

Within calibration the common power suffices. Transport requires additional constraints even when each population separately admits an exact classifier.

**Limit** — The tests use separate names, fixed target labels and conjunctions of powers. No probabilistic theory of cross-checking or identification of pain with a physical state follows.

**Proofs** — [`exact_cut`](results/reconsideration-exact-cut.json) · [`returns`](results/reconsideration-returns.json)

## Sources

* [Daniel A. Weiskopf, The Functional Unity of Special Science Kinds](../../sources/daniel-a-weiskopf-the-functional-unity-of-special-science-kinds.json)
* [David DesRoches-Dueck, Diamonds and Corkscrews, A Hybrid Account of Realization, University of Edinburgh thesis (submitted 2013)](../../sources/david-desroches-dueck-diamonds-and-corkscrews-a-hybrid-account-of-realization.json)
* [David Lewis, Mad Pain and Martian Pain (1980)](../../sources/david-lewis-mad-pain-and-martian-pain-1980.json)
* [Hilary Putnam, Brains and Behaviour](../../sources/hilary-putnam-brains-and-behaviour.json)
* [Hilary Putnam, The Nature of Mental States, ch. 10 reprint](../../sources/hilary-putnam-the-nature-of-mental-states-ch-10-reprint.json)
* [Jerry Fodor, Special Sciences (1974)](../../sources/jerry-fodor-special-sciences-1974.json)
* [Lawrence Shapiro and Thomas Polger, Identity, Variability, and Multiple Realization in the Special Sciences](../../sources/lawrence-shapiro-and-thomas-polger-identity-variability-and-multiple-realization-in.json)
* [Leonard Clapp, Disjunctive Properties, Multiple Realizations](../../sources/leonard-clapp-disjunctive-properties-multiple-realizations.json)
* [Peter Alward, Mad, Martian, but not Mad Martian Pain, Sorites 15 (2004)](../../sources/peter-alward-mad-martian-but-not-mad-martian-pain-sorites-15-2004.json)
* [William Bechtel and Jennifer Mundale, Multiple Realizability Revisited (1999)](../../sources/william-bechtel-and-jennifer-mundale-multiple-realizability-revisited-1999.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
