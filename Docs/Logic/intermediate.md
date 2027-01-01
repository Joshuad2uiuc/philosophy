[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Intermediate.lean) · [Client tests](../../Tests/StudyIntermediate.lean) · [Assumptions](../../Catalog/logics/studies/readings/intermediate.json)

# Gödel–Dummett and Jankov intermediate logics

**Which laws distinguish a line of evidence from branches that can later meet?**

Absurdity holds nowhere. Fix a point in a reflexive and transitive frame and vary every persistent assignment of the letters. Gödel–Dummett prelinearity asks whether one of two implications holds. Jankov’s testability asks for a choice between ¬p and ¬¬p.

## What is the smallest obstruction to always having p → q or q → p?

A point needs two incomparable accessible stages, making three distinct stages in all. Put p at and above one branch point and q at and above the other. Each point defeats one implication. Comparable futures always validate the disjunction.

[`least_fork`](../../Philosophy/Logic/Studies/Intermediate.lean#L156) · [Record](../../Catalog/logics/studies/results/intermediate-least-fork.json)

## When can we always choose between ¬p and ¬¬p?

Exactly when every two accessible stages have a common extension. If p appears anywhere, it then persists to a meeting point with any rival branch, preventing that branch from supporting ¬p.

[`testable_iff`](../../Philosophy/Logic/Studies/Intermediate.lean#L177) · [Record](../../Catalog/logics/studies/results/intermediate-testable-iff.json)

## What changes when two terminal branches acquire a shared final stage?

The fork fails weak excluded middle. The four-point diamond validates it under every valuation, yet prelinearity still fails because the two middle stages remain incomparable.

[`reunion`](../../Philosophy/Logic/Studies/Intermediate.lean#L222) · [Record](../../Catalog/logics/studies/results/intermediate-reunion.json)

## Scope

The frame arguments use classical reasoning about models. They characterize the two schemata at a point and leave completeness of the corresponding calculi open.

## Sources and credit

- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#SubiInteLogi), §6.1, Subintuitionistic and Intermediate Logics. Joan Moschovakis describes Gödel–Dummett logic LC and Jankov logic KC by the principles each adds to intuitionistic logic.
- [Classifying Material Implications over Minimal Logic](https://arxiv.org/abs/1606.08092), Proposition 11 and §6, model W4. Diener and McKubre-Jordens use the sets above two incomparable points to defeat prelinearity and separate the principles on a diamond. We reconstruct their example and establish the exact common-extension condition for testability at a point.

## Compare

[Intuitionistic propositional logic](logic-intuitionistic.md) · [Minimal propositional logic](minimal.md)
