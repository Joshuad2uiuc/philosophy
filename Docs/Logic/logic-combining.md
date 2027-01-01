[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Algebras.lean) · [Client tests](../../Tests/StudyAlgebras.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-combining.json)

# Combining logics by pairing connectives

**Which inferences survive when one connective applies different operations in two components?**

A variable receives a pair of independently chosen values. Each connective acts coordinate by coordinate, and both results must be designated. The language keeps one unary and one binary pair of operations.

## When does product consequence coincide with agreement between the two components?

Whenever each component can satisfy the premises. A counterexample in either component then pairs with a satisfying assignment in the other.

[`common_consequence`](../../Philosophy/Logic/Studies/Algebras.lean#L154) · [Record](../../Catalog/logics/studies/results/logic-combining-common-consequence.json)

## Can we recover the first input after pairing conjunction with disjunction?

No. Give the inputs (true, false) and (true, true). Both output coordinates pass, but the first input fails in the second coordinate. Conjunction alone permits the inference.

[`projection_lost`](../../Philosophy/Logic/Studies/Algebras.lean#L220) · [Record](../../Catalog/logics/studies/results/logic-combining-projection-lost.json)

## Can the pair validate an inference rejected by one component?

Yes. A tag-sensitive negation lets an atom and its negation both pass while another atom fails. Pairing with classical negation makes the premises impossible together, so the product entails that other atom vacuously.

[`blocked_countermodel`](../../Philosophy/Logic/Studies/Algebras.lean#L237) · [Record](../../Catalog/logics/studies/results/logic-combining-blocked-countermodel.json)

## Scope

This is a fragment of product matrix semantics. It does not treat the full embeddings, admissibility or completeness of meet-combination.

## Sources and credit

- [SEP · Combining Logics](https://plato.stanford.edu/entries/logic-combining/#NewPersCombLogi), §4.6, New perspectives on combining logics, final paragraphs on meet combination. Walter Carnielli and Marcelo Esteban Coniglio discuss pairing operations of the same arity and looking for shared laws.
- [On meet-combination of logics](https://doi.org/10.1093/logcom/exr035), Concluding discussion of products of matrix semantics and inherited constructors. Source for the distinction between paired connectives and embeddings of the components.
- [Preservation of admissible rules when combining logics](https://arxiv.org/abs/1601.02905), Preprint pp. 5–6, definition of the class of product matrices. Gives the coordinate operations and the Cartesian product of designated sets.

## Compare

[Algebraic propositional logic](logic-algebraic-propositional.md)
