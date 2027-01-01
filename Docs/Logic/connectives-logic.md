[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Propositions.lean) · [Client tests](../../Tests/StudyPropositions.lean) · [Assumptions](../../Catalog/logics/studies/readings/connectives-logic.json)

# Sentence connectives and their expressive limits

**What information must a connective retain to undo or split a logical operation?**

A Boolean connective sees just the current truth values of its arguments. We compare this constraint with carrying two Boolean coordinates and with evaluating a report under both assignments to a named letter.

## Can two applications of the same operation negate a claim?

No unary Boolean function works. With two bits, move the second into the first position and put the complement of the old first bit second. Two steps flip both bits. The first step needs information hidden from anyone seeing only the first bit.

[`demi_negation`](../../Philosophy/Logic/Studies/Propositions.lean#L148) · [Record](../../Catalog/logics/studies/results/connectives-logic-demi-negation.json)

## Can we subtract Sunday’s rain from a report that it rained both days?

The conditional gives the weakest premise that suffices with Sunday’s rain to recover the full report. It holds even on a dry weekend. Whenever Sunday is dry the conjunction loses Saturday’s value, so no binary truth function can always recover it.

[`rain_subtraction`](../../Philosophy/Logic/Studies/Propositions.lean#L174) · [Record](../../Catalog/logics/studies/results/connectives-logic-rain-subtraction.json)

## What if we vary Sunday’s value and keep the report whenever either assignment works?

For a conjunction of a claim and Sunday’s rain, this recovers the claim exactly when changing Sunday alone never changes its value. Saturday’s rain passes this test. Sunday’s rain itself fails it.

[`recover_report`](../../Philosophy/Logic/Studies/Propositions.lean#L198) · [Record](../../Catalog/logics/studies/results/connectives-logic-recover-report.json)

## Scope

These are semantic tests. They leave open proof systems for the new connectives and whether adding rules preserves every inference in the original language.

## Sources and credit

- [SEP · Sentence Connectives in Formal Logic](https://plato.stanford.edu/entries/connectives-logic/#NegIteExa3), §4.3, Negation by Iteration (Example 3). Lloyd Humberstone asks whether applying a connective twice could give classical negation and discusses four-valued semantics. We test a concrete operation on pairs of bits.
- [SEP · Sentence Connectives in Formal Logic](https://plato.stanford.edu/entries/connectives-logic/#LogSubExa4), §4.4, Logical Subtraction (Example 4). Humberstone presents the weekend rain example, Hudson’s conditional proposal and the difficulty with unrestricted cancellation. Our test of forgetting a named letter adds an independence condition.

## Compare

[Classical propositional logic](logic-propositional.md) · [Classical first-order quantification](logic-classical.md)
