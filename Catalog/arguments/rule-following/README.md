# Kripke on Wittgenstein · Rule-following

What fixes the answer to a new sum if past examples leave several rules open?

[All arguments](../../../Docs/Arguments.md) · [Reconstruction](../../../Philosophy/Arguments/RuleFollowing/Reconstruction.lean) · [Alternatives](../../../Philosophy/Arguments/RuleFollowing/Readings.lean) · [Comparison](../../../Philosophy/Arguments/RuleFollowing/Comparison.lean) · [Revision](../../../Philosophy/Arguments/RuleFollowing.lean)

## Two readings

| Reading | Proposed conclusion | Checked result |
| --- | --- | --- |
| [Past answers leave room](readings/original.json) | For every test and bound, some interpretation reproduces the exact questions, answers and verdict of ordinary arithmetic, yet x ⊕ 1 differs from x + 1 for some x above the bound. Its successor is one-to-one, never returns zero and reaches every number by iteration from zero. Its addition is commutative and associative and satisfies x ⊕ 0 = x and x ⊕ S(y) = S(x ⊕ y) for all x and y. | [`indistinguishable`](results/original-indistinguishable.json) |
| [A fixed counting rule](readings/contrast.json) | The equations x ⊕ 0 = x and x ⊕ (y + 1) = (x ⊕ y) + 1 hold for every x and y if and only if ⊕ is ordinary addition. | [`fixed_successor`](results/contrast-fixed-successor.json) |

## Alternative assumptions

* [How much of ordinary counting forces 68 plus 57 to equal 125?](readings/alternatives.json)
* [Does a correction to 125 tell us which operation a speaker meant in the past?](readings/boundary.json)

## Related arguments

Which patterns of hypothetical errors leave a unique addition operation compatible with a speaker’s responses?

* [Bridge · Can agreement far out in three rows fix a single earlier sum?](readings/exchange-bridge.json)
* [Tails · Can a fallible record select a unique lawful operation?](readings/exchange-tails.json)
* [Missing · What happens if entire rows are unreliable?](readings/exchange-missing.json)
* [Finite · Can a finite capacity and a follow-up test identify addition?](readings/exchange-finite.json)

## Comparing interpretations

How far do the stated constraints fix the numerical continuation?

A yes means that all candidate operations satisfying the given constraints return the stated numeral or agree everywhere if specified. A given +2 step advances by two applications of the candidate counting step. Reading that as an addition instruction requires the connection between counting and addition. Whether the facts explain the speaker’s past intentions is a further question.

| Case | Claim to test | [Separate tables](readings/comparison-separate-tables.json) | [Uniform recursion](readings/comparison-uniform-recursion.json) | [Linked instruction](readings/comparison-linked-instruction.json) | [General determination](readings/comparison-general-determination.json) |
| --- | --- | --- | --- | --- | --- |
| Both inputs were below 57 in every old example. All those sums are ordinary. | 68 + 57 must give 125. | [no](results/comparison-separate-tables-free.json) | [no](results/comparison-uniform-recursion-gap.json) | [no](results/comparison-linked-instruction-free.json) | [no](results/comparison-general-determination-free.json) |
| Add the recursive equations, generation and ordinary structural laws, allowing different counting orders that agree on the old examples. | 68 + 57 must give 125. | [no](results/comparison-separate-tables-gap.json) | [no](results/comparison-uniform-recursion-gap.json) | [no](results/comparison-linked-instruction-gap.json) | [no](results/comparison-general-determination-gap.json) |
| Take 1 as the first step after zero. Globally two counting steps advance each numeral by two. Apply this as the counting instruction for addition. | All sums are ordinary. | [no](results/comparison-separate-tables-free.json) | [yes](results/comparison-uniform-recursion-full.json) | [yes](results/comparison-linked-instruction-full.json) | [yes](results/comparison-general-determination-full.json) |
| Apply the same counting instruction for addition. The first step is 1. Two steps advance by two only as far as certified for starting numerals below 124. | 68 + 57 must give 125. | [no](results/comparison-separate-tables-free.json) | [yes](results/comparison-uniform-recursion-enough.json) | [yes](results/comparison-linked-instruction-enough.json) | [no](results/comparison-general-determination-beyond.json) |
| Use the same information as enough. | Every sum is ordinary. | [no](results/comparison-separate-tables-free.json) | [no](results/comparison-uniform-recursion-beyond.json) | [no](results/comparison-linked-instruction-beyond.json) | [no](results/comparison-general-determination-beyond.json) |
| Counting steps are standard everywhere. The addition table agrees on the low examples and has no stated connection with counting. | The sum of 68 and 57 must be 125. | [no](results/comparison-separate-tables-free.json) | [yes](results/comparison-uniform-recursion-private-law.json) | [no](results/comparison-linked-instruction-free.json) | [no](results/comparison-general-determination-free.json) |
| Start with 1 after zero. Two counting steps advance by two for every start below 1000. The next term is obtained by counting twice from 1000. | The pupil must write 1002. | [no](results/comparison-separate-tables-pupil.json) | [no](results/comparison-uniform-recursion-pupil.json) | [no](results/comparison-linked-instruction-pupil.json) | [no](results/comparison-general-determination-pupil.json) |
| Include the two-step constraint for start 1000 as well. | The pupil must write 1002 next. | [yes](results/comparison-separate-tables-lesson.json) | [yes](results/comparison-uniform-recursion-lesson.json) | [yes](results/comparison-linked-instruction-lesson.json) | [no](results/comparison-general-determination-partial-lesson.json) |

## Revisiting the inference

**Common ground** — The answer is fixed locally when the counting direction rules out a different answer in this application.

**Assumption under review** — The instruction to count the combined heap guarantees ordinary recursion across changes in how a heap was made.

| Case | Claim to test | [Linked instruction](readings/revision-linked-instruction.json) | [General determination](readings/revision-general-determination.json) | [Local recount](readings/revision-local-recount.json) |
| --- | --- | --- | --- | --- |
| Two disjoint heaps of 68 and 57 are combined. Uninterrupted counting is fixed through 125 only. Recounting these marbles gives the uninterrupted result regardless of assembly. The answer is the recount. | Require the answer 125. | [yes](results/revision-linked-instruction-local-rule.json) | [no](results/revision-general-determination-whole-fails.json) | [yes](results/revision-local-recount-assembly.json) |
| The same uninterrupted counting and answer instruction apply. Earlier sums have inputs below 57. Nothing relates counting this particular union to counting an equal intact collection. | Require the answer 125. | [yes](results/revision-linked-instruction-local-rule.json) | [no](results/revision-general-determination-whole-fails.json) | [no](results/revision-local-recount-assembly.json) |

[Proposed reading](readings/reconsideration.json) — Use ordinary counting for an assembled collection only where a link to intact counting is warranted.

Agreement among all ways of assembling each total carries the low table through 112 exactly. A link to an intact count at 125 can settle that answer without settling every addition.

**Limit** — The low table is granted in full. This tests determination by supplied constraints and cannot establish what the speaker meant.

**Proofs** — [`local_rule`](results/reconsideration-local-rule.json) · [`return_to_sum`](results/reconsideration-return-to-sum.json)

## Sources

* [Hannah Ginsborg, Wittgenstein on Going On](../../sources/hannah-ginsborg-wittgenstein-on-going-on.json)
* [Ludwig Wittgenstein, Philosophical Investigations](../../sources/ludwig-wittgenstein-philosophical-investigations.json)
* [Mark Sprevak, Kripke’s Paradox and the Church–Turing Thesis (2008)](../../sources/mark-sprevak-kripkes-paradox-and-the-churchturing-thesis-2008.json)
* [Oron Shagrir, Kripke’s Infinity Argument](../../sources/oron-shagrir-kripkes-infinity-argument.json)
* [Richard Dedekind, Essays on the Theory of Numbers, trans. W. W. Beman](../../sources/richard-dedekind-essays-on-the-theory-of-numbers-trans-w-w-beman.json)
* [Samuel James Weir, Wittgenstein on Rule Following](../../sources/samuel-james-weir-wittgenstein-on-rule-following.json)
* [Saul Kripke, Wittgenstein on Rules and Private Language (1982)](../../sources/saul-kripke-wittgenstein-on-rules-and-private-language-1982.json)

The linked readings specify the passages and how each source was used. The proposed readings and test cases are reconstructions. See [scope and credit](../../../Docs/Arguments.md#scope-and-credit).
