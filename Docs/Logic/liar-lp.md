[Logic](../Logic.md) · [Worked examples](../LogicExamples.md) · [Lean module](../../Philosophy/Examples/Paradox.lean) · [Client tests](../../Tests/ParadoxExamples.lean) · [Assumptions](../../Catalog/logics/studies/readings/liar-lp.json)

# The Liar and the truth teller

**If a sentence says of itself that it is false, does every sentence become true?**

In Priest’s Logic of Paradox (LP), each sentence can be true only, false only or both. A claim that a sentence is true takes the sentence’s full value. Negation exchanges truth and falsity.

## Can the Liar be just true or just false?

Neither works. The Liar must have the same value as its own negation. Only the value both survives that exchange in LP.

[`Liar.both_signs`](../../Philosophy/Examples/Paradox.lean#L40) · [Record](../../Catalog/logics/studies/results/liar-lp-liar-both-signs.json)

## Must a second sentence that affirms its own truth also be true?

No. Give the Liar both truth and falsity, and the truth teller falsity alone. Each sentence then agrees with what it says, yet the truth teller lacks positive support.

[`Liar.nontrivial`](../../Philosophy/Examples/Paradox.lean#L53) · [Record](../../Catalog/logics/studies/results/liar-lp-liar-nontrivial.json)

## What if the sentence says that it lacks positive support?

No value works. If the sentence has positive support, its report of missing support is false. If it lacks support, that report is true. LP negation cannot perform this test. When the sole input is both, every formula built from it with negation, conjunction and disjunction stays both.

[`Liar.no_absence_fixed_point`](../../Philosophy/Examples/Paradox.lean#L72) · [`Liar.absence_undefinable`](../../Philosophy/Examples/Paradox.lean#L79) · [Record](../../Catalog/logics/studies/results/liar-lp-liar-no-absence-fixed-point.json)

## Scope

The model concerns two named sentences. The separate test for missing positive support operates outside their language. The example leaves open whether any actual contradiction is true.

## Sources and credit

- [The Logic of Paradox](https://grahampriest.net/?ddownload=793), §III, pp. 224–225 and §VII, pp. 232–233, especially argument (xiv). Priest writes, “A liar sentence, if true, is false, and if false is true.” We test the consequence alongside a second sentence that affirms its own truth.
- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#TrutTheo), §2.3.1, Truth Theory. Graham Priest, Koji Tanaka and Zach Weber explain the Liar using a truth predicate and self-reference. The two sentences here use equality of truth values.

## Compare

[Kripke’s Strong Kleene fixed points](kripke-truth.md) · [Gupta and Belnap’s revision theory of truth](truth-revision.md)
