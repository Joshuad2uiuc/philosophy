[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Graphs.lean) · [Client tests](../../Tests/StudyGraphs.lean) · [Assumptions](../../Catalog/logics/studies/readings/peirce-logic.json)

# Peirce’s Alpha existential graphs

**Which changes to a sheet of assertions preserve what follows from it?**

The blank sheet is true. Side-by-side inscriptions assert both claims, and each enclosing cut negates its contents. Square brackets denote cuts. A derivation transforms the sheet by layout changes, deletion or insertion, copying or removing duplicates, and double cuts.

## How does nesting change what we may erase?

Under an even number of cuts, p q can become q. Under an odd number, the licensed change runs from q to p q. Each enclosing cut reverses the direction of a derivation.

[`erasure_and_insertion`](../../Philosophy/Logic/Studies/Graphs.lean#L151) · [Record](../../Catalog/logics/studies/results/peirce-logic-erasure-and-insertion.json)

## Can [p [q]] and [q [r]] yield [p [r]]?

Yes. Temporarily write p. Removing the inner copy of p leaves a double cut around q. Repeat with q to get r, then discharge p using the derived conditional rule.

[`chain`](../../Philosophy/Logic/Studies/Graphs.lean#L188) · [Record](../../Catalog/logics/studies/results/peirce-logic-chain.json)

## Can a copy in a separate cut license deletion?

No. An outer p licenses removing the inner p in p [p q]. Changing the source to [p] makes that move unsafe. With p false and q true, [p] [p q] holds but [p] [q] fails.

[`sibling_boundary`](../../Philosophy/Logic/Studies/Graphs.lean#L208) · [Record](../../Catalog/logics/studies/results/peirce-logic-sibling-boundary.json)

## Scope

This reconstruction uses the inclusive copying rule from Peirce’s 1906 presentation. It proves soundness for propositional Alpha graphs, leaving completeness, identity lines and quantified Beta graphs open.

## Sources and credit

- [SEP · Peirce’s Deductive Logic](https://plato.stanford.edu/entries/peirce-logic/#Sema), §2.2, Alpha system, Semantics. Sun-Joo Shin gives the two-valued interpretation of empty space, sentence letters, cuts and juxtaposition.
- [SEP · Peirce’s Deductive Logic](https://plato.stanford.edu/entries/peirce-logic/#RefoTranRule), §2.2, Alpha system, Reformulated Transformation Rules RR1–RR3. Shin’s presentation links erasure and insertion to even and odd depth and describes local copying permissions.
- [Prolegomena to an Apology for Pragmaticism](https://www.gnusystems.ca/ProlegomPrag.htm), CP 4.564–567, conditional scrolls and the first three permissions. Peirce permits copying into the same or any included area. The double cut may be removed when there is nothing between its boundaries.

## Compare

[The calculus of binary relations](algebra-logic-tradition.md) · [Algebraic propositional logic](logic-algebraic-propositional.md) · [Classical propositional logic](logic-propositional.md)
