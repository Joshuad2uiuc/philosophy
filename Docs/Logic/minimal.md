[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Intermediate.lean) · [Client tests](../../Tests/StudyIntermediate.lean) · [Assumptions](../../Catalog/logics/studies/readings/minimal.json)

# Minimal propositional logic

**What can a contradiction establish without a general rule of explosion?**

A mark on a world means it supports absurdity. Marks and atomic evidence persist independently. Negating a claim says that every accessible stage supporting it is marked. With no marks the ordinary intuitionistic semantics returns.

## A report supports p and ¬p. Does that settle an unrelated question q?

It establishes ¬q because the contradiction marks the current stage and every later stage. In an entirely marked model, p can hold everywhere while q holds nowhere.

[`negative_explosion`](../../Philosophy/Logic/Studies/Intermediate.lean#L58) · [Record](../../Catalog/logics/studies/results/minimal-negative-explosion.json)

## Does an unmarked starting point guarantee that absurdity implies any claim?

No. A future marked stage missing even one atom defeats the implication now. At a fixed valuation, explosion holds exactly when every accessible marked stage supports every atom.

[`explosion_iff`](../../Philosophy/Logic/Studies/Intermediate.lean#L72) · [Record](../../Catalog/logics/studies/results/minimal-explosion-iff.json)

## Can every claim satisfy excluded middle while double negation elimination fails?

Yes. Mark every world and leave p unsupported. Every negation holds, so every disjunction of a claim with its negation holds, yet ¬¬p holds without p. Given a decision about p, eliminating its double negation requires exactly the inference from absurdity to p.

[`all_decisions`](../../Philosophy/Logic/Studies/Intermediate.lean#L109) · [Record](../../Catalog/logics/studies/results/minimal-all-decisions.json)

## Scope

These are semantic results. A fixed valuation can already support every atom at a marked world. Requiring explosion under every possible valuation would exclude such a world.

## Sources and credit

- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#SubiInteLogi), §6.1, Subintuitionistic and Intermediate Logics. Joan Moschovakis identifies the removal of ex falso and the surviving principle that a contradiction implies every negation.
- [Classifying Material Implications over Minimal Logic](https://arxiv.org/abs/1606.08092), Forcing clauses on pp. 9–10 and Propositions 8, 9 and 13. Diener and McKubre-Jordens use persistent abnormal worlds and give the model in which every world is abnormal. Their full models name every upward closed set by an atom. We also examine arbitrary fixed valuations and the cost of eliminating one double negation.

## Compare

[Intuitionistic propositional logic](logic-intuitionistic.md) · [Gödel–Dummett and Jankov intermediate logics](intermediate.md)
