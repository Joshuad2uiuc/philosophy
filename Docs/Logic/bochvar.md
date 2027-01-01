[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/WeakKleene.lean) · [Client tests](../../Tests/StudyWeakKleene.lean) · [Assumptions](../../Catalog/logics/studies/readings/bochvar.json)

# Bochvar’s weak Kleene logic (B₃)

**When can a conclusion introduce a new atom while preserving truth?**

An undefined atom makes every formula containing it undefined. B₃ requires a true conclusion whenever all premises are true. For classically satisfiable premises, this amounts to classical entailment with every atom of the conclusion present in the premises.

## If p is true, must p ∨ q be true?

No. Set p to true and leave q undefined. The undefined value spreads to the whole disjunction.

[`Examples.b3_addition_fails`](../../Philosophy/Logic/Studies/WeakKleene.lean#L194) · [Record](../../Catalog/logics/studies/results/bochvar-examples-b3-addition-fails.json)

## What if q ∨ ¬q is also a true premise?

Now p ∨ q follows. For q ∨ ¬q to be true, q must have a Boolean value. Either value lets the truth of p settle the disjunction.

[`Examples.b3_addition_restored`](../../Philosophy/Logic/Studies/WeakKleene.lean#L202) · [Record](../../Catalog/logics/studies/results/bochvar-examples-b3-addition-restored.json)

## Can p and ¬p entail a fresh atom q?

Yes. No assignment makes both premises true. Even leaving p undefined gives two undefined premises, so there is no counterexample.

[`Examples.b3_fresh_consequence`](../../Philosophy/Logic/Studies/WeakKleene.lean#L215) · [Record](../../Catalog/logics/studies/results/bochvar-examples-b3-fresh-consequence.json)

## General result

Bochvar consequence is classical consequence plus inclusion of conclusion atoms whenever the premises have a Boolean model.

[`b3_iff`](../../Philosophy/Logic/Studies/WeakKleene.lean#L122) · [Record](../../Catalog/logics/studies/results/bochvar-b3-iff.json)

## Scope

The test covers single conclusions built with negation, conjunction and disjunction. When the premises have no classical model, every conclusion follows even if it introduces a fresh atom.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values: gaps and gluts. João Marcos, Adam Přenosil and Paul Egré present the weak Kleene tables and the truth preservation rule for Bochvar’s B₃.
- [Characterizing Logical Consequence in Paraconsistent Weak Kleene](https://www.collegepublications.co.uk/downloads/silfs00029.pdf#page=189), Table 1, p. 167, and §4, p. 174 (PDF p. 189). Ciuni and Carrara compare the two directions of atom inclusion. Their summary of Bochvar consequence on p. 174 omits the exception for unsatisfiable premises required by the truth preservation rule used here.
- [Logics of left variable inclusion and Płonka sums of matrices](https://arxiv.org/abs/1804.08897), §1, pp. 1–2. The authors connect Bochvar logic to right variable inclusion and distinguish a separate route to consequence through inconsistent premises.

## Compare

[What a second scan can undo](repairs.md) · [Two questions about a parcel](parcel.md) · [LP with an explicit consistency operator](formal-consistency.md) · [Priest’s minimally inconsistent LP](minimal-lp.md) · [Paraconsistent weak Kleene logic (PWK)](pwk.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md)
