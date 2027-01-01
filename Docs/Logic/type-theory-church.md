[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Types.lean) · [Client tests](../../Tests/StudyTypes.lean) · [Assumptions](../../Catalog/logics/studies/readings/type-theory-church.json)

# Church’s simple type theory

**How can quantifying over properties of functions force every input to use the same number of iterations?**

Individuals have type A. Endomaps have type A → A. An iterate belongs to every predicate on endomaps that contains the original function and is closed under one more application. A weaker comparison tests orbits separately at each input.

## Does the higher-order test allow a different iteration count for each input?

A common positive count must work on every input. One of the predicates tested is membership in the family of positive powers itself.

[`Church.uniform_iff`](../../Philosophy/Logic/Studies/Types.lean#L45) · [Record](../../Catalog/logics/studies/results/type-theory-church-church-uniform-iff.json)

## If an iterate fixes exactly one point, must the original function fix that point?

Yes. The iterate commutes with the function. Applying the function to the fixed point therefore gives another fixed point of the iterate, which must be the original one.

[`Church.fixed_point`](../../Philosophy/Logic/Studies/Types.lean#L76) · [Record](../../Catalog/logics/studies/results/type-theory-church-church-fixed-point.json)

## What breaks if we test only one input at a time, or drop uniqueness?

Flipping a Boolean can reach false from either input, but its constant-false candidate needs different counts and wrongly predicts a fixed point of the flip. Flipping twice really does give the identity, whose two fixed points leave uniqueness unavailable.

[`Church.flip_boundary`](../../Philosophy/Logic/Studies/Types.lean#L85) · [Record](../../Catalog/logics/studies/results/type-theory-church-church-flip-boundary.json)

## Scope

This is a shallow reading using all Lean predicates at the indicated types. The pointwise alternative is our control. It makes no claim about general Henkin models, proof search or completeness.

## Sources and credit

- [SEP · Church’s Type Theory](https://plato.stanford.edu/entries/type-theory-church/#Exam), §1.2.2, Examples, example 3. Christoph Benzmüller and Peter Andrews give the higher-order definition ITERATE+ and the fixed-point problem THM15B.
- [SEP · Church’s Type Theory](https://plato.stanford.edu/entries/type-theory-church/#Sema), §2, Semantics. Benzmüller and Andrews distinguish full function domains from the restricted domains allowed by Henkin semantics.
- [Proving Theorems of Type Theory Automatically with TPS](https://cdn.aaai.org/AAAI/2005/ISD05-004.pdf), THM15B, pp. 1–2 of the PDF. Andrews reports the use of commutation between a function and its iterate in the automated proof.

## Compare

[Ramified types in Principia Mathematica](principia-mathematica.md) · [Finite Hume’s principle and the logicist program](logicism.md) · [Combinatory logic with S and K](logic-combinatory.md) · [The lambda calculus](lambda-calculus.md) · [Intuitionistic type theory](type-theory-intuitionistic.md)
