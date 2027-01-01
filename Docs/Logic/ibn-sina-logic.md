[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Syllogisms.lean) · [Client tests](../../Tests/StudySyllogisms.lean) · [Assumptions](../../Catalog/logics/studies/readings/ibn-sina-logic.json)

# Avicenna on reversing a negative premise

**If no animal is always asleep, can we infer that no sleeper is always an animal?**

The same individuals exist throughout the times under consideration. A subject term picks out anyone to whom it applies at least once. We distinguish failing to hold at all times from never holding while another description applies.

## What goes wrong when we exchange animals and sleepers?

Both animals in the example are awake at first and asleep later. Neither sleeps all the time, but the cat that sleeps later remains an animal throughout. The reversed premise fails.

[`Avicenna.sleeping_cat`](../../Philosophy/Logic/Studies/Syllogisms.lean#L155) · [Record](../../Catalog/logics/studies/results/ibn-sina-logic-avicenna-sleeping-cat.json)

## Suppose no A is always B. If every C is B at least once, must it follow that no C is always A?

For every choice of C, this works exactly when the negative premise can be reversed to say that no B is always A. A single B that is always A supplies a counterexample by itself.

[`Avicenna.cesare_iff_conversion`](../../Philosophy/Logic/Studies/Syllogisms.lean#L138) · [Record](../../Catalog/logics/studies/results/ibn-sina-logic-avicenna-cesare-iff-conversion.json)

## If nothing is black and white at the same time, what follows about samples that were white once?

No such sample was always black. It could have turned black later. To exclude black whenever the item counts as a sample, it suffices to require white whenever it counts as a sample.

[`Avicenna.painted_sample`](../../Philosophy/Logic/Studies/Syllogisms.lean#L191) · [`Avicenna.apart_converts`](../../Philosophy/Logic/Studies/Syllogisms.lean#L167) · [`Avicenna.qualified_cesare`](../../Philosophy/Logic/Studies/Syllogisms.lean#L172) · [`Avicenna.while_cesare`](../../Philosophy/Logic/Studies/Syllogisms.lean#L185) · [Record](../../Catalog/logics/studies/results/ibn-sina-logic-avicenna-painted-sample.json)

## Scope

These are temporal tests of selected categorical inferences. They do not interpret necessity as permanence or reconstruct all of Avicenna’s modal syllogistic.

## Sources and credit

- [SEP · Ibn Sina’s Logic](https://plato.stanford.edu/entries/ibn-sina-logic/#ModaReadRefeDesc), §3.1.1, Modality and reading, with Appendix A, rows for referential one-sided absoluteness and descriptional unrestricted perpetuity. Riccardo Strobino distinguishes a person or thing throughout its existence from that same individual while a given description applies.
- [SEP · Ibn Sina’s Logic](https://plato.stanford.edu/entries/ibn-sina-logic/#ConvCateProp), §4.3, Conversion of Categorical Propositions. Strobino gives the animal and sleep example for the failure of conversion. The two-time cat model makes that failure explicit.
- [SEP · Ibn Sina’s Logic](https://plato.stanford.edu/entries/ibn-sina-logic/#CateSyll), §5.1.1, Categorical syllogistic, second figure in the table of modal combinations and discussion of conversion. The second figure has the same predicate in both premises. Our test isolates the role of conversion in a single form, later called Cesare.
- [Avicenna (Ibn Sina) on logic](https://iep.utm.edu/ibn-sina-avicenna-logic/), §6, The Categorical Syllogistic, discussion of Cesare at al-Qiyās 114–115. Chatti presents the qualified form in which both premises concern what holds while each subject description applies.
- [Avicenna’s Theory of Science](https://www.ucpress.edu/books/avicennas-theory-of-science/hardcover), Chapter 6, pp. 156–157, especially text 6.14, translation of Qiyās II.1, 75.4–76.4. Avicenna contrasts the ordinary scientific reading of a negative premise with a weaker one. His example of white and black motivates the changing sample.

## Compare

[Al-Fārābī on the reach of a syllogism](al-farabi-logic.md) · [Aristotelian syllogisms and Stoic alternatives](logic-ancient.md)
