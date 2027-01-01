# Quine · The attack on analyticity

Can substitution tell us which words are synonymous, or must the designer of a language first specify which meanings go together?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/Analyticity/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/Analyticity/Readings.lean) · [Comparison](../../../Philosophy/Arguments/Analyticity/Comparison.lean) · [Revision](../../../Philosophy/Arguments/Analyticity.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [The limits of substitution](readings/original.json) | Any two stable synonymy relations agree on every pair of names if and only if no two distinct names apply to exactly the same objects in the given reading. | [`unique_iff`](results/original-unique-iff.json) |
| [Meaning by stipulation](readings/contrast.json) | The designated interpretation satisfies both requirements and has no married bachelors. Every permitted interpretation excludes married bachelors, yet “bachelor” and “unmarried man” are not analytically equivalent. | [`Lexicon.weak_rule`](results/contrast-lexicon-weak-rule.json) |

## Alternative assumptions

* [Can an inhabited population make exclusion look like synonymy?](readings/alternatives.json)
* [If neither candidate word may remain fixed, can necessity still separate accidental agreement from synonymy?](readings/boundary.json)

## Related arguments

Can responses to possible cases supply the missing distinction between coextension and synonymy?

* [New · Does introducing a new sign affect old tests?](readings/exchange-new.json)
* [Old · Can an imposed identity change substitution between old words?](readings/exchange-old.json)
* [Report · What does a reaction to a picture distinguish?](readings/exchange-report.json)
* [Range · When does the full test identify Pferd with horse?](readings/exchange-range.json)
* [Wider · Can a firm rejection of unicorns secure synonymy outside the two-way comparison?](readings/exchange-wider.json)

## Comparing interpretations

When can a pupil treat a denial as turning on the use of words, and how far does that lesson reach?

A positive diagnosis for a speaker needs a contrast under fixed usage. Hold ordinary evidential standards constant. Could even an ideal demonstration confirm the positive report literally, or would every apparent confirmation require changing how the words are used? Mere actual disbelief and silence about other possibilities cannot justify a verbal diagnosis. Explicit system rules settle use within the stipulated system.

| Case | Claim to test | [Present use](readings/comparison-present-use.json) | [Word learning](readings/comparison-word-learning.json) | [Corroboration](readings/comparison-corroboration.json) |
| --- | --- | --- | --- | --- |
| A native speaker rejects as implausible a report of a three-year-old understanding the theory of types. A demonstration could convince her without changing the words. No rule against it was taught. | The denial is a matter of word use for her. | [no](results/comparison-present-use-shared.json) | [no](results/comparison-word-learning-shared.json) | [no](results/comparison-corroboration-shared.json) |
| The same speaker rejects the literal adulthood report. She learned that exclusion with the words. Every purported confirmation would require a change of use. | The denial is a matter of word use for her. | [yes](results/comparison-present-use-shared.json) | [yes](results/comparison-word-learning-shared.json) | [yes](results/comparison-corroboration-shared.json) |
| A new description makes sense of the child as adult only by using adult for unusual maturity. | The new description confirms the original literal report under unchanged usage. | [no](results/comparison-present-use-shared.json) | [no](results/comparison-word-learning-shared.json) | [no](results/comparison-corroboration-shared.json) |
| Two reports have always elicited the same disbelief. Nothing is known of possible demonstrations, word learning or rules of use. | The agreement establishes that both denials turn on word use. | [no](results/comparison-present-use-shared.json) | [no](results/comparison-word-learning-shared.json) | [no](results/comparison-corroboration-shared.json) |
| A speaker acquired the words independently of the denial. A subsequent convention now excludes adulthood at three under every literal reading she accepts. She learned no other rule implying that denial with the words. | The denial now turns on word use for her. | [yes](results/comparison-present-use-change.json) | [no](results/comparison-word-learning-change.json) | [no](results/comparison-corroboration-change.json) |
| A native speaker learned a denial with the words. Under her present literal usage an appropriate demonstration could confirm the report without a new change. | Her denial counts as a matter of word use. | [no](results/comparison-present-use-change.json) | [yes](results/comparison-word-learning-change.json) | [no](results/comparison-corroboration-change.json) |
| A system designer expressly requires every raven to be black. Consider only interpretations that respect the stipulation. | The denial of a nonblack raven follows from the chosen rule of use. | [yes](results/comparison-present-use-design.json) | [yes](results/comparison-word-learning-design.json) | [yes](results/comparison-corroboration-design.json) |
| A pupil learns to distinguish a report refutable by literal demonstration from one rescued only by changing the words. The two cases are settled on both tests. | These examples can teach a local distinction despite the absence of a general criterion. | [yes](results/comparison-present-use-shared.json) | [yes](results/comparison-word-learning-shared.json) | [yes](results/comparison-corroboration-shared.json) |
| The two examples agree on both tests. A further predicate has matching actual instances under two surviving readings, only one of which makes their coincidence mandatory. No acquisition evidence settles it. | The successful lesson supplies a determinate classification for the whole language. | [no](results/comparison-present-use-open-lesson.json) | [no](results/comparison-word-learning-open-lesson.json) | [no](results/comparison-corroboration-open-lesson.json) |

## Revisiting the inference

**Common ground** — A literal contrary case must preserve enough of the original use to concern the same subject.

**Assumption under review** — A demonstration confined to an isolated episode within the accepted theory exhausts the tests of literal use.

| Case | Claim to test | [Present use](readings/revision-present-use.json) | [Word learning](readings/revision-word-learning.json) | [Unique continuation](readings/revision-unique-continuation.json) | [Agreement on the rule](readings/revision-agreement-on-the-rule.json) |
| --- | --- | --- | --- | --- | --- |
| A pupil learns the unmarried-man criterion with bachelor. It is the only application criterion. Asking whether a man is unwed repeats the inquiry. No isolated demonstration can secure a married bachelor. | Treat the exclusion of a counterexample as a condition of word use. | [yes](results/revision-present-use-flat.json) | [yes](results/revision-word-learning-flat.json) | [yes](results/revision-unique-continuation-contrast.json) | [yes](results/revision-agreement-on-the-rule-refined.json) |
| A pupil learns the classical kinetic energy formula with the term. No isolated experiment will dislodge it. A successful rival theory abandons the formula while preserving a network of other roles for energy. | Treat the exclusion of a counterexample as a condition of word use. | [yes](results/revision-present-use-flat.json) | [yes](results/revision-word-learning-flat.json) | [no](results/revision-unique-continuation-contrast.json) | [no](results/revision-agreement-on-the-rule-refined.json) |

[Proposed reading](readings/reconsideration.json) — Assess whether the other independently retained roles support a contrary continuation under a successful theory.

Immunity to an isolated demonstration can persist even when a change of theory overturns the old equation.

**Limit** — The retained roles and success of the rival are supplied. Disagreement among continuations can leave the verdict open.

**Proofs** — [`returns`](results/reconsideration-returns.json)

## Sources

* [H. P. Grice and P. F. Strawson, In Defense of a Dogma (1956)](../../sources/h-p-grice-and-p-f-strawson-in-defense-of-a-dogma-1956.json)
* [Hilary Putnam, The Analytic and the Synthetic (1962)](../../sources/hilary-putnam-the-analytic-and-the-synthetic-1962.json)
* [Rudolf Carnap, Meaning and Synonymy in Natural Languages (1955)](../../sources/rudolf-carnap-meaning-and-synonymy-in-natural-languages-1955.json)
* [Rudolf Carnap, Meaning Postulates (1952)](../../sources/rudolf-carnap-meaning-postulates-1952.json)
* [Scott Soames, Ontology, Analyticity and Meaning](../../sources/scott-soames-ontology-analyticity-and-meaning.json)
* [W. V. O. Quine, Two Dogmas in Retrospect (1991)](../../sources/w-v-o-quine-two-dogmas-in-retrospect-1991.json)
* [W. V. O. Quine, Two Dogmas of Empiricism (1951)](../../sources/w-v-o-quine-two-dogmas-of-empiricism-1951.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
