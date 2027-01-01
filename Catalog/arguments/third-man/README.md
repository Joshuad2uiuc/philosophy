# Plato · The Third Man regress

Does the Form of Largeness belong in the same group as the things whose size it explains?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/ThirdMan/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/ThirdMan/Readings.lean) · [Comparison](../../../Philosophy/Arguments/ThirdMan/Comparison.lean) · [Revision](../../../Philosophy/Arguments/ThirdMan.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [One survey of things and Forms](readings/original.json) | There is an infinite sequence of distinct Forms in which every earlier Form participates in every later one. Both a and b participate in every Form in the sequence. | [`regress`](results/original-regress.json) |
| [Having a nature and exemplifying it](readings/contrast.json) | At least two things exemplify largeness. Every plurality of such things shares a Form. There is just one Form and it does not participate in itself. It has largeness by nature without exemplifying it. | [`modes_model`](results/contrast-modes-model.json) |

## Alternative assumptions

* [Can transmission among Forms alone preserve both original examples throughout the regress?](readings/alternatives.json)
* [Can resemblance restart the Third Man regress when a Form has largeness only by nature?](readings/boundary.json)

## Related arguments

Does the argument for one Bed stop the repeated survey of large things?

* [Originals · At most one primary.](readings/exchange-originals.json)
* [Equal · Test whether the original regress respects uniqueness if every Form counts as primary.](readings/exchange-equal.json)
* [Ranked · Can a cumulative tower coexist with a primary?](readings/exchange-ranked.json)
* [Mixed · Can a cumulative tower coexist with a primary?](readings/exchange-mixed.json)
* [Lower · Can a cumulative tower coexist with a primary?](readings/exchange-lower.json)

## Comparing interpretations

When the Form is considered in thought, does the enlarged survey still require further Forms?

Start with two distinct large particulars and a Form explaining both. No Form explains itself. An explanation means that all covered items participate in the explanatory Form. The cumulative regress requires infinitely many distinct Forms, each explaining both particulars and all earlier Forms. Say yes for entailment under the stated conditions. A thought about a Form by itself adds no item to a survey of large things.

| Case | Claim to test | [Distinct object](readings/comparison-distinct-object.json) | [Immediate extension](readings/comparison-immediate-extension.json) | [Inherited self-predication](readings/comparison-inherited-self-predication.json) | [Transmitted explanation](readings/comparison-transmitted-explanation.json) |
| --- | --- | --- | --- | --- | --- |
| Each Form counts as large. Every finite plurality of large things has a common Form. | The cumulative regress follows. | [yes](results/comparison-distinct-object-original.json) | [yes](results/comparison-immediate-extension-original.json) | [yes](results/comparison-inherited-self-predication-original.json) | [yes](results/comparison-transmitted-explanation-original.json) |
| A single first survey supplies a common Form. That Form counts as large. Nothing guarantees more surveys. | The cumulative regress follows. | [no](results/comparison-distinct-object-first-thought.json) | [no](results/comparison-immediate-extension-first-thought.json) | [no](results/comparison-inherited-self-predication-first-thought.json) | [no](results/comparison-transmitted-explanation-first-thought.json) |
| A mental content has as its distinct object the one Form explaining the two large things. | The object's being a Form implies a cumulative regress. | [no](results/comparison-distinct-object-first-thought.json) | [no](results/comparison-immediate-extension-first-thought.json) | [no](results/comparison-inherited-self-predication-first-thought.json) | [no](results/comparison-transmitted-explanation-first-thought.json) |
| Each Form is a thought of a distinct Form explaining the two original things. No further survey rule. | The cumulative regress follows. | [no](results/comparison-distinct-object-pair-case.json) | [no](results/comparison-immediate-extension-pair-case.json) | [no](results/comparison-inherited-self-predication-long.json) | [yes](results/comparison-transmitted-explanation-transmit.json) |
| As in intentional. Retain the rule that every finite plurality of large things has a common Form. Self-predication is left open. | The cumulative regress follows. | [no](results/comparison-distinct-object-inheritance.json) | [no](results/comparison-immediate-extension-inheritance.json) | [yes](results/comparison-inherited-self-predication-restored.json) | [yes](results/comparison-transmitted-explanation-transmit.json) |
| As in inherit, expressly counting each Form as large. | The cumulative regress follows. | [yes](results/comparison-distinct-object-restored.json) | [yes](results/comparison-immediate-extension-restored.json) | [yes](results/comparison-inherited-self-predication-restored.json) | [yes](results/comparison-transmitted-explanation-restored.json) |
| As in restore. Select any given thought Form. Its particular object is required only to explain the original pair and differ from that thought. | This very object must explain the thought Form too. | [no](results/comparison-distinct-object-specific.json) | [yes](results/comparison-immediate-extension-specific-rule.json) | [no](results/comparison-inherited-self-predication-specific.json) | [yes](results/comparison-transmitted-explanation-specific-rule.json) |
| Each Form is a thought. For every finite collection of earlier Forms with the original pair, some such thought has as object a Form explaining this entire collection, including the pair. | The cumulative regress follows. | [yes](results/comparison-distinct-object-coverage.json) | [yes](results/comparison-immediate-extension-coverage.json) | [yes](results/comparison-inherited-self-predication-coverage.json) | [yes](results/comparison-transmitted-explanation-coverage.json) |

## Revisiting the inference

**Common ground** — A Form covers several subjects if every one of them participates in that very Form.

**Assumption under review** — The right to compare two subjects at a time already includes the right to survey any larger group as a whole.

| Case | Claim to test | [Restricted survey](readings/revision-restricted-survey.json) | [Retain self-predication](readings/revision-retain-self-predication.json) | [Transmit through Forms](readings/revision-transmit-through-forms.json) | [Separate eligibility](readings/revision-separate-eligibility.json) |
| --- | --- | --- | --- | --- | --- |
| Motion, Rest and Being are each the same as themselves. For any two of these kinds the explanatory Form of Sameness is one fixed referent across all comparisons. | One Form of Sameness covers the three together. | [yes](results/revision-restricted-survey-fixed.json) | [yes](results/revision-retain-self-predication-fixed.json) | [yes](results/revision-transmit-through-forms-fixed.json) | [yes](results/revision-separate-eligibility-fixed.json) |
| Each pair drawn from the same three kinds has a Form of Sameness in which both participate. We suspend the interpretation that the answer named in each comparison must have the same referent. | One Form of Sameness covers the three together. | [no](results/revision-restricted-survey-two-scopes.json) | [no](results/revision-retain-self-predication-two-scopes.json) | [yes](results/revision-transmit-through-forms-stronger.json) | [no](results/revision-separate-eligibility-distinction.json) |

[Proposed reading](readings/reconsideration.json) — A fixed referent across all the paired comparisons covers the plurality. Keep the domain of participation separate from the property attributed to the explanatory Form.

The three subjects can each be the same as themselves and every pair have an answer without a joint answer. The addition step needs an independent license to survey the Form itself and a reason it cannot explain itself.

**Limit** — The cases test the explanatory structure of paired comparisons. The Sophist does not specify a mechanism for transmitting explanations to further Forms.

**Proofs** — [`again`](results/reconsideration-again.json)

## Sources

* [Alexander Nehamas, Participation and Predication in Plato’s Later Thought (1982)](../../sources/alexander-nehamas-participation-and-predication-in-platos-later-thought-1982.json)
* [Anna Marmodoro, Is Being One Only One?](../../sources/anna-marmodoro-is-being-one-only-one.json)
* [Charlotte Stough, Two Kinds of Naming in the Sophist](../../sources/charlotte-stough-two-kinds-of-naming-in-the-sophist.json)
* [David Sedley, Are Platonic Forms Concepts?](../../sources/david-sedley-are-platonic-forms-concepts.json)
* [Francis Jeffry Pelletier and Edward N. Zalta, How to Say Goodbye to the Third Man](../../sources/francis-jeffry-pelletier-and-edward-n-zalta-how-to-say-goodbye-to-the-third-man.json)
* [Michael J. Augustín, Self-Instantiation and Self-Participation](../../sources/michael-j-augustin-self-instantiation-and-self-participation.json)
* [Plato, Parmenides, trans. David Horan](../../sources/plato-parmenides-trans-david-horan.json)
* [Plato, Republic, trans. David Horan](../../sources/plato-republic-trans-david-horan.json)
* [Plato, Sophist, trans. David Horan](../../sources/plato-sophist-trans-david-horan.json)
* [S. Marc Cohen, The Logic of the Third Man](../../sources/s-marc-cohen-the-logic-of-the-third-man.json)
* [Samuel Rickless, Plato’s Parmenides, Stanford Encyclopedia of Philosophy](../../sources/samuel-rickless-platos-parmenides-stanford-encyclopedia-of-philosophy.json)
* [Sosseh Assaturian, What the Forms Are Not](../../sources/sosseh-assaturian-what-the-forms-are-not.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
