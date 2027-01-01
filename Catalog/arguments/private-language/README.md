# Wittgenstein · Private language

Can a blood pressure reading show that a diarist was wrong to record the same sensation twice?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/PrivateLanguage/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/PrivateLanguage/Readings.lean) · [Comparison](../../../Philosophy/Arguments/PrivateLanguage/Comparison.lean) · [Revision](../../../Philosophy/Arguments/PrivateLanguage.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [No independent check](readings/original.json) | Take any admission and review rules that depend only on the record. No test using the review can flag even one permitted diary for an error on the chosen date without also flagging a permitted diary that is correct on that date. | [`no_correction`](results/original-no-correction.json) |
| [A use for the sign](readings/contrast.json) | If every match requires a pressure rise, a test of the record can flag at least one incorrect entry without ever flagging a correct one. Sincerity alone permits no such test. | [`occasional_correction`](results/contrast-occasional-correction.json) |

## Alternative assumptions

* [Can successful pressure reports rule out systematic misidentification?](readings/alternatives.json)
* [Can a diarist be sure of a mistake without knowing which entry was wrong?](readings/boundary.json)

## Related arguments

Can one fallible recognizer check a private diary against an independent sample?

* [Book · Can any report derived only from the book certify an error?](readings/exchange-book.json)
* [Recognition · Characterize when unequal labels rule out same-kind episodes.](readings/exchange-recognition.json)
* [Grounded · Can a noninjective reader ever certify a mistaken mark?](readings/exchange-grounded.json)
* [Group · Does a mismatch between A and C settle the positive entry under every admissible rule?](readings/exchange-group.json)

## Comparing interpretations

Do the act of naming and the surrounding practice settle whether a positive diary mark on this occasion is right?

Yes licenses the particular verdict stated across every grouping allowed by the facts. No withholds it. Use episodes A=00, B=01, C=10, D=11 with A the initial sample. Training means an independently given correct classification. Perfect recall supplies the sample. Unless a practice is specified do not constrain the possible equivalence relations. The contrast exercises teach that either the first or the second dimension governs, without saying which. A dimension matches when its value is unchanged.

| Case | Claim to test | [Open comparison](readings/comparison-open-comparison.json) | [Single aspect](readings/comparison-single-aspect.json) | [Conjunctive comparison](readings/comparison-conjunctive-comparison.json) |
| --- | --- | --- | --- | --- |
| Bare sample with perfect memory of A and a later positive mark at B. | The mark is correct. | [no](results/comparison-open-comparison-initial.json) | [no](results/comparison-single-aspect-initial.json) | [no](results/comparison-conjunctive-comparison-initial.json) |
| Repeated accurate copies of the original association. Mark at B. | The mark is wrong. | [no](results/comparison-open-comparison-initial.json) | [no](results/comparison-single-aspect-initial.json) | [no](results/comparison-conjunctive-comparison-initial.json) |
| B independently taught as different from A. Mark at B. | The mark is wrong. | [yes](results/comparison-open-comparison-initial.json) | [yes](results/comparison-single-aspect-initial.json) | [yes](results/comparison-conjunctive-comparison-initial.json) |
| Contrast exercise. D taught as different. Mark at B. | The mark is correct. | [no](results/comparison-open-comparison-cases-test.json) | [no](results/comparison-single-aspect-cases-test.json) | [no](results/comparison-conjunctive-comparison-cases-test.json) |
| Contrast exercise. C taught as different. Mark at previously unseen B. | The mark is correct. | [no](results/comparison-open-comparison-cases-test.json) | [yes](results/comparison-single-aspect-learn.json) | [no](results/comparison-conjunctive-comparison-cases-test.json) |
| Contrast exercise. B taught as different. Mark at unseen C. | The mark is correct. | [no](results/comparison-open-comparison-cases-test.json) | [yes](results/comparison-single-aspect-learn.json) | [no](results/comparison-conjunctive-comparison-cases-test.json) |
| A is a sepia square, B a sepia circle. The role of the word as a color name is understood. | The learner should apply the word to B. | [yes](results/comparison-open-comparison-initial.json) | [yes](results/comparison-single-aspect-initial.json) | [yes](results/comparison-conjunctive-comparison-initial.json) |
| Same objects with no such background. The speaker simply points and the learner uses the word at B. | That use is established as correct. | [no](results/comparison-open-comparison-initial.json) | [no](results/comparison-single-aspect-initial.json) | [no](results/comparison-conjunctive-comparison-initial.json) |

## Revisiting the inference

**Common ground** — A verdict is warranted if a compatible rule exists and all compatible readings agree. Each taught rule picks one of the two dimensions.

**Assumption under review** — A recorded negative example already tells us which episode was rejected.

| Case | Claim to test | [Conjunctions](readings/revision-conjunctions.json) | [One feature](readings/revision-one-feature.json) | [Taught paths](readings/revision-taught-paths.json) |
| --- | --- | --- | --- | --- |
| A is positive. Training fixes the horizontal reading, directing the rejection sign to C. A second scheme would direct it to D but does not apply. B is presented directly. | The mark at B is correct. | [no](results/revision-conjunctions-old.json) | [yes](results/revision-one-feature-old.json) | [yes](results/revision-taught-paths-test.json) |
| Same physical chart and direct test at B. Horizontal and crossed use are both licensed, selecting C or D as negative. No cue settles which applies here. | The mark at B is correct. | [no](results/revision-conjunctions-old.json) | [yes](results/revision-one-feature-old.json) | [no](results/revision-taught-paths-test.json) |

[Proposed reading](readings/reconsideration.json) — Require agreement over compatible readings of the instruction as well as candidate uses of the mark.

Horizontal training selects C and settles the mark at B. A second allowed route restores ambiguity.

**Limit** — The one-feature restriction is a granted feature of this exercise. The chart supplies no justification of its own use.

**Proofs** — [`old`](results/reconsideration-old.json) · [`returns`](results/reconsideration-returns.json)

## Sources

* [A. J. Ayer, Can There Be a Private Language?, 1954](../../sources/a-j-ayer-can-there-be-a-private-language-1954.json)
* [Derek A. McDougall, The Role of Philosophical Investigations §258](../../sources/derek-a-mcdougall-the-role-of-philosophical-investigations-258.json)
* [Francis Y. Lin, Wittgenstein’s Private Language Investigation](../../sources/francis-y-lin-wittgensteins-private-language-investigation.json)
* [Ludwig Wittgenstein, Philosophical Investigations, 4th ed., 2009](../../sources/ludwig-wittgenstein-philosophical-investigations-4th-ed-2009.json)
* [Ludwig Wittgenstein, Philosophical Investigations, trans. G. E. M. Anscombe](../../sources/ludwig-wittgenstein-philosophical-investigations-trans-g-e-m-anscombe.json)
* [Stewart Candlish and George Wrisley, Private Language, Stanford Encyclopedia of Philosophy](../../sources/stewart-candlish-and-george-wrisley-private-language-stanford-encyclopedia-of.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
