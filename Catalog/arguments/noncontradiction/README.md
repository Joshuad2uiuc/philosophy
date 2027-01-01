# Aristotle · Noncontradiction

If a word keeps the same definition, must every application exclude its denial?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Noncontradiction/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Noncontradiction/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Noncontradiction/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Noncontradiction.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Necessity of the definition](readings/original.json) | The predicate is consistent if and only if every case supporting denial of the definition has an accessible case where the definition lacks affirmative support. Consistency means that no case supports both affirmation and denial of the predicate. | [`boundary`](results/original-boundary.json) |
| [A contradiction in one case](readings/contrast.json) | The term agrees with its definition, differs somewhere from its negation and always receives at least one verdict. Affirmation of the definition persists across related cases. The disputed case receives both verdicts, and its denial has no related case lacking affirmation. The conflict does not occur everywhere. | [`Definition.overlap`](results/contrast-definition-overlap.json) |

## Alternative assumptions

* [Can a person make incompatible choices across cases while one judgment admits both answers?](readings/alternatives.json)
* [Can ‘human’ exclude a rival description while still supporting its own denial in one case?](readings/boundary.json)

## Related arguments

Can opposition between quantified statements exclude simultaneous affirmation and denial of one individual?

* [Opposed · Exclusion at every individual entails quantified opposition.](readings/exchange-opposed.json)
* [Outside · Quantified opposition holds for every classifier.](readings/exchange-outside.json)
* [Bare · No case supports both signs.](readings/exchange-bare.json)
* [Covered · Quantified opposition holds iff each negative instance has an accessible case lacking affirmative support.](readings/exchange-covered.json)
* [Total · No case supports both signs.](readings/exchange-total.json)
* [Mix · Determine exactly when opposition rules out every overlap across stable, answered definitions.](readings/exchange-mix.json)

## Comparing interpretations

A true essential predication excludes its negation in the same case.

Yes means the inference must hold on the selected reading at every stated case, with the predicate matching its definition and affirmative support persistent across reflexive alternatives. Test the work of this step alone. Vary whether a genuine essence or only a stable description was granted.

| Case | Claim to test | [Persistent affirmative support](readings/comparison-persistent-affirmative-support.json) | [Exclusion for every stable predicate](readings/comparison-exclusion-for-every-stable-predicate.json) | [Exclusion for essential predication](readings/comparison-exclusion-for-essential-predication.json) |
| --- | --- | --- | --- | --- |
| An affirmation of human applies here and an alternative is accessible. | Its defining description is affirmed at that alternative. | [yes](results/comparison-persistent-affirmative-support-keep.json) | [yes](results/comparison-exclusion-for-every-stable-predicate-keep.json) | [yes](results/comparison-exclusion-for-essential-predication-keep.json) |
| Human is a genuine essential predication, affirmed of Callias here. | Negative support for human is excluded for Callias here. | [no](results/comparison-persistent-affirmative-support-final-rows.json) | [yes](results/comparison-exclusion-for-every-stable-predicate-final-rows.json) | [yes](results/comparison-exclusion-for-essential-predication-revision.json) |
| The predicate pale of Callias is affirmed and stable across the chosen alternatives. It is accidental. | This particular argument from essential nature rules out supported denial of pale here. | [no](results/comparison-persistent-affirmative-support-final-rows.json) | [yes](results/comparison-exclusion-for-every-stable-predicate-final-rows.json) | [no](results/comparison-exclusion-for-essential-predication-revision.json) |
| A singular proposition applies human as an essential predicate to Callias at this time. | The aligned affirmative and negative singulars cannot both have support. | [no](results/comparison-persistent-affirmative-support-final-rows.json) | [yes](results/comparison-exclusion-for-every-stable-predicate-final-rows.json) | [yes](results/comparison-exclusion-for-essential-predication-revision.json) |
| The first subject is Callias, the second a different individual. There is no accessibility restriction connecting the subjects. | The affirmation of human of the first excludes its denial of the second. | [no](results/comparison-persistent-affirmative-support-other.json) | [no](results/comparison-exclusion-for-every-stable-predicate-other.json) | [no](results/comparison-exclusion-for-essential-predication-other.json) |
| Consider the aligned essential singulars without a requirement of an answer. | Exactly one has support. | [no](results/comparison-persistent-affirmative-support-final-rows.json) | [no](results/comparison-exclusion-for-every-stable-predicate-final-rows.json) | [no](results/comparison-exclusion-for-essential-predication-revision.json) |
| Consider the aligned essential singulars. At least one has support. | Exactly one has support. | [no](results/comparison-persistent-affirmative-support-final-rows.json) | [yes](results/comparison-exclusion-for-every-stable-predicate-final-rows.json) | [yes](results/comparison-exclusion-for-essential-predication-revision.json) |

## Revisiting the inference

**Common ground** — Given an answer to an affirmative and negative pair, test when exclusion suffices to secure exactly one supported alternative.

**Assumption under review** — Withdraw the identification of the privative term blind with the simple denial of sight. Keep possession of sight contingent.

| Case | Claim to test | [Essential predicates only](readings/revision-essential-predicates-only.json) | [General exclusion](readings/revision-general-exclusion.json) | [Qualified privation](readings/revision-qualified-privation.json) |
| --- | --- | --- | --- | --- |
| A creature is now at the stage when sight is natural. The sight question has an answer, affirmative or negative or both on a permissive reading. | Require exactly one of having sight and being blind. | [no](results/revision-essential-predicates-only-inherited.json) | [yes](results/revision-general-exclusion-inherited.json) | [yes](results/revision-qualified-privation-eligibility.json) |
| The same kind of creature is at the stage before sight is naturally present. The ordinary question about having sight still receives an answer. | Require exactly one of having sight and being blind. | [no](results/revision-essential-predicates-only-inherited.json) | [yes](results/revision-general-exclusion-inherited.json) | [no](results/revision-qualified-privation-eligibility.json) |

[Proposed reading](readings/reconsideration.json) — Use privation for a supported absence where possession is due, withhold it under contrary affirmative support.

A negative answer before that stage leaves both alternatives unsupported. The new exclusion does not establish general consistency.

**Limit** — The treatment of conflicting support gives priority to possession. Actual absence needs a further account of truth.

**Proofs** — [`ordinary`](results/reconsideration-ordinary.json) · [`returned`](results/reconsideration-returned.json)

## Sources

* [Aristotle, Categories, trans. E. M. Edghill](../../sources/aristotle-categories-trans-e-m-edghill.json)
* [Aristotle, Metaphysics, trans. W. D. Ross](../../sources/aristotle-metaphysics-trans-w-d-ross.json)
* [Aristotle, On Interpretation, trans. E. M. Edghill](../../sources/aristotle-on-interpretation-trans-e-m-edghill.json)
* [Graham Priest, Francesco Berto and Zach Weber, Dialetheism, Stanford Encyclopedia of Philosophy](../../sources/graham-priest-francesco-berto-and-zach-weber-dialetheism-stanford-encyclopedia-of.json)
* [Paula Gottlieb, Aristotle on Non-contradiction, Stanford Encyclopedia of Philosophy](../../sources/paula-gottlieb-aristotle-on-non-contradiction-stanford-encyclopedia-of-philosophy.json)
* [S. Marc Cohen, Aristotle on the Principle of Non-Contradiction](../../sources/s-marc-cohen-aristotle-on-the-principle-of-non-contradiction.json)
* [Terence Parsons, The Traditional Square of Opposition, Stanford Encyclopedia of Philosophy](../../sources/terence-parsons-the-traditional-square-of-opposition-stanford-encyclopedia-of.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
