[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Ramification.lean) · [Client tests](../../Tests/StudyRamification.lean) · [Assumptions](../../Catalog/logics/studies/readings/principia-mathematica.json)

# Ramified types in Principia Mathematica

**If two individuals agree on predicative properties, how much else must they have in common?**

All properties here take one individual as argument. The order of a definition must exceed that of each predicate it quantifies over. Comprehension admits each formula’s extension at its computed order. Reducibility asks for a first-order property true of exactly the same individuals.

## Can two definitions apply to exactly the same individuals yet have different orders?

Yes. Compare P(x) with the claim that for every first-order Q, Q(x) implies P(x). Taking the always-true Q recovers P(x). The second definition still requires order two.

[`same_extension`](../../Philosophy/Logic/Studies/Ramification.lean#L82) · [Record](../../Catalog/logics/studies/results/principia-mathematica-same-extension.json)

## Why does agreement at the next order imply agreement below it?

Having every property of a at order n is itself a property at order n + 1. It holds of a. If every such higher property passes from a to b, this one passes too. Its quantifier prevents placing this definition at order n.

[`descend`](../../Philosophy/Logic/Studies/Ramification.lean#L102) · [Record](../../Catalog/logics/studies/results/principia-mathematica-descend.json)

## Can we reverse that inference from order one to order two?

Reducibility supplies a first-order representative for each second-order property. Without it, two individuals can share the first bit that all first-order tests observe and differ on a second bit visible to higher tests. Both comparison models satisfy the fragment’s comprehension rule.

[`reducibility_boundary`](../../Philosophy/Logic/Studies/Ramification.lean#L183) · [Record](../../Catalog/logics/studies/results/principia-mathematica-reducibility-boundary.json)

## Scope

The language has predicate quantifiers, implication and first-order predicate parameters. It follows the Introduction’s account of predicativity. The comparison concerns these extension families and gives no independence proof for the full Principia system.

## Sources and credit

- [SEP · Principia Mathematica](https://plato.stanford.edu/entries/principia-mathematica/#RamiTheoType), §4.1.2, The “Ramified” Theory of Types and Propositional Functions, Church’s formulation and comprehension. Bernard Linsky and Andrew David Irvine explain Alonzo Church’s reconstruction of the distinction between argument types and orders.
- [SEP · Principia Mathematica](https://plato.stanford.edu/entries/principia-mathematica/#AxioRedu), §4.1.2, The Axiom of Reducibility, ∗12·1. Linsky and Irvine distinguish the lowest eligible order in the Introduction from the narrower matrix criterion in ∗12. The fragment has no individual quantifiers, so first-order bodies are quantifier-free.
- [SEP · Principia Mathematica](https://plato.stanford.edu/entries/principia-mathematica/#IdenPM), §4.1.2, Identity in PM, ∗13·01. The directional test checks whether every predicative property of one individual belongs to another. Lean equality is kept separate.
- [Principia Mathematica, Volume I](https://www.gutenberg.org/cache/epub/78050/pg78050-images.html), Introduction, chapter II, §§V–VI, pp. 55–60 and ∗12, p. 172. The hierarchy and the descent argument about identity come from Whitehead and Russell. The two-bit comparison is our construction.

## Compare

[Church’s simple type theory](type-theory-church.md) · [Finite Hume’s principle and the logicist program](logicism.md)
