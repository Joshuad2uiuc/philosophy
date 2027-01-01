[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/QuantifiedModal.lean) · [Client tests](../../Tests/StudyQuantifiedModal.lean) · [Assumptions](../../Catalog/logics/studies/readings/quantified-modal.json)

# Quantified modal logic and the Barcan formulas

**When may a quantifier move across a modal operator as the population of a world changes?**

Each world has a local domain drawn from a shared set of individuals. A variable keeps its value through a modal step. Predicates can be evaluated even where that individual falls outside the local domain.

## When do both directions of ∀x □P(x) ↔ □∀x P(x) hold for every predicate?

Exactly when the two domains agree across every accessibility edge. Worlds in separate components can have different populations. For example, both schemes hold when each world sees only itself.

[`both_iff`](../../Philosophy/Logic/Studies/QuantifiedModal.lean#L89) · [Record](../../Catalog/logics/studies/results/quantified-modal-both-iff.json)

## What changes when we reverse a move from one individual to two?

Growth defeats the Barcan formula. A property confined to the first individual remains true of everyone from the starting world but misses the newcomer. In reverse the Barcan formula holds and its converse fails because a starting individual disappears.

[`reverse_move`](../../Philosophy/Logic/Studies/QuantifiedModal.lean#L108) · [Record](../../Catalog/logics/studies/results/quantified-modal-reverse-move.json)

## If a Godlike individual could exist, must some individual here be possibly Godlike?

No. In the library's varying-domain Scott model with a one-way edge, the only possible candidate is the newcomer. The Barcan inference from ◇∃x G(x) to ∃x ◇G(x) works if domains cannot grow. This extra inference is our test of the possibility argument.

[`newcomer`](../../Philosophy/Logic/Studies/QuantifiedModal.lean#L139) · [Record](../../Catalog/logics/studies/results/quantified-modal-newcomer.json)

## General result

The Barcan formula is valid exactly when no new individuals appear along an accessible step.

[`barcan_iff`](../../Philosophy/Logic/Studies/QuantifiedModal.lean#L46) · [Record](../../Catalog/logics/studies/results/quantified-modal-barcan-iff.json)

Its converse is valid exactly when individuals never drop out along an accessible step.

[`converse_iff`](../../Philosophy/Logic/Studies/QuantifiedModal.lean#L55) · [Record](../../Catalog/logics/studies/results/quantified-modal-converse-iff.json)

## Scope

The results quantify over all unary predicates on individuals and worlds. They give semantic conditions for these inferences and leave the choice of an account of existence open.

## Sources and credit

- [SEP · Modal Logic](https://plato.stanford.edu/entries/logic-modal/#QuaModLog), §16, Quantifiers in Modal Logic. James Garson states both box formulas and explains how the converse restricts world-relative domains.
- [SEP · Ruth Barcan Marcus](https://plato.stanford.edu/entries/ruth-barcan-marcus/#ActuBarcForm), §6, Actualism and the Barcan Formula. Roberta Ballarin discusses the diamond forms and relates validity to whether accessible domains grow or shrink.
- [A Functional Calculus of First Order Based on Strict Implication](https://doi.org/10.2307/2269159), Axiom 11 on p. 2 and theorems 37–38 on pp. 7–8. Barcan states the possibility and existence principles with strict implication. We test their modern semantic counterparts.

## Compare

[Intuitionistic predicate logic](intuitionistic-predicate.md) · [Intuitionistic propositional logic](logic-intuitionistic.md) · [Normal modal logic from K to S5](logic-modal.md) · [Hybrid logic with names and a binder](logic-hybrid.md) · [Intensional logic and the scope of possibility](logic-intensional.md) · [Positive and negative free logic](logic-free.md)
