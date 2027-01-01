[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Algebras.lean) · [Client tests](../../Tests/StudyAlgebras.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-algebraic-propositional.json)

# Algebraic propositional logic

**When can a truth table forget a distinction between values?**

A logical matrix assigns operations to negation and a binary connective. A conclusion follows if every assignment designating all the premises also designates the conclusion.

## How can a single slot test replacement in both inputs of a connective?

Allow arbitrary fixed values in the other slots. Replacing one input at a time proves that agreement on all such tests is the greatest congruence respecting designation.

[`leibniz_greatest`](../../Philosophy/Logic/Studies/Algebras.lean#L92) · [Record](../../Catalog/logics/studies/results/logic-algebraic-propositional-leibniz-greatest.json)

## Can a four-valued table with a changing tag reduce to Boolean conjunction and negation?

Yes. Only the first bit determines acceptance, and neither operation reads the tag when computing that bit. Dropping the tag preserves and reflects every consequence.

[`tag_removal`](../../Philosophy/Logic/Studies/Algebras.lean#L182) · [Record](../../Catalog/logics/studies/results/logic-algebraic-propositional-tag-removal.json)

## What if negation reads the tag?

Both tagged versions of true still pass. Negating now accepts the version with a false tag and rejects the one with a true tag, so merging them loses a distinction.

[`visible_tag`](../../Philosophy/Logic/Studies/Algebras.lean#L195) · [Record](../../Catalog/logics/studies/results/logic-algebraic-propositional-visible-tag.json)

## Scope

The replacement argument covers this signature. The reduction example uses a specific projection and does not classify algebraizable logics.

## Sources and credit

- [SEP · Algebraic Propositional Logic](https://plato.stanford.edu/entries/logic-algebraic-propositional/#LogiMatr), §6, Logical matrices, especially the characterization of the Leibniz congruence. Ramon Jansana presents Tarski’s matrix consequence and the congruence associated with Blok and Pigozzi.
- [Logics of left variable inclusion and Płonka sums of matrices](https://arxiv.org/abs/1804.08897), Preliminaries, p. 4, compatibility and the Leibniz congruence. Supplies the condition that a congruence must respect designated values.

## Compare

[The calculus of binary relations](algebra-logic-tradition.md) · [Peirce’s Alpha existential graphs](peirce-logic.md) · [Combining logics by pairing connectives](logic-combining.md) · [Quantum logic with two polarization tests](qt-quantlog.md)
