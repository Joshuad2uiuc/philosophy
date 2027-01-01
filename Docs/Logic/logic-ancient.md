[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Traditions.lean) · [Client tests](../../Tests/StudyTraditions.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-ancient.json)

# Aristotelian syllogisms and Stoic alternatives

**When does a conclusion need an instance of a term, and when does it need exclusive alternatives?**

For Aristotle’s examples we let terms pick out classes and state existence separately. For one Stoic inference we take two whole claims as alternatives when exactly one holds in every situation considered.

## If every square is a rectangle and every rectangle a quadrilateral, must every square be a quadrilateral?

Yes. Barbara passes any instance through both inclusions. This works even in a collection with no squares.

[`Syllogistic.barbara`](../../Philosophy/Logic/Studies/Traditions.lean#L27) · [Record](../../Catalog/logics/studies/results/logic-ancient-syllogistic-barbara.json)

## If every prizewinner is a pianist and every prizewinner a poet, is some pianist a poet?

Darapti works given a prizewinner. Without that assumption, one person can be the only pianist and a different person the only poet, with no prizes awarded.

[`Syllogistic.empty_middle`](../../Philosophy/Logic/Studies/Traditions.lean#L48) · [Record](../../Catalog/logics/studies/results/logic-ancient-syllogistic-empty-middle.json)

## If either lamp is on and the left is lit, can we rule out the right?

A changeover switch warrants the fourth Stoic inference. Wiring the left lamp permanently on preserves the guarantee of light but allows both to shine together.

[`Stoic.lamps`](../../Philosophy/Logic/Studies/Traditions.lean#L93) · [Record](../../Catalog/logics/studies/results/logic-ancient-stoic-lamps.json)

## Scope

These modern tests cover two categorical forms and a pair of disjunctive inferences. They leave the ancient accounts of necessity and proof reduction open.

## Sources and credit

- [SEP · Ancient Logic](https://plato.stanford.edu/entries/logic-ancient/#NonModSyl), §2.4, Non-modal Syllogistic. Susanne Bobzien describes the term positions and categorical sentence forms in Aristotle’s syllogistic.
- [SEP · Aristotle’s Logic](https://plato.stanford.edu/entries/aristotle-logic/#MetProPerDedConRed), §5.2, Methods of Proof, discussion of conversion. Robin Smith identifies the nonempty terms assumed in the move from a universal affirmative to its particular converse.
- [SEP · Aristotle’s Logic](https://plato.stanford.edu/entries/aristotle-logic/#DedFigMoo), §5.4, The Deductions in the Figures. Smith lists Barbara in the first figure and Darapti in the third.
- [Prior Analytics](https://classics.mit.edu/Aristotle/prior.1.i.html), I.4 and I.6, first universal affirmative arguments. In I.6 Aristotle gives a proof by picking an instance of the middle term. This motivates the explicit witness.
- [SEP · Ancient Logic](https://plato.stanford.edu/entries/logic-ancient/#SynSemComPro), §5.2, Syntax and Semantics of Complex Propositions. Bobzien describes necessary exclusivity for Stoic disjunction and reports a later inclusive variant.
- [SEP · Ancient Logic](https://plato.stanford.edu/entries/logic-ancient/#StoSyl), §5.4, Stoic Syllogistic. Bobzien distinguishes the fourth and fifth indemonstrables by which additional premise is given.
- [Lives of the Eminent Philosophers](https://topostext.org/work/221), VII.72 and VII.81. Reports the Stoic use of disjunction and the two basic inferences from it.

## Compare

[Al-Fārābī on the reach of a syllogism](al-farabi-logic.md) · [Avicenna on reversing a negative premise](ibn-sina-logic.md) · [Bolzano’s deducibility under variation](bolzano-logic.md) · [Port-Royal logic and the extension of an idea](port-royal-logic.md)
