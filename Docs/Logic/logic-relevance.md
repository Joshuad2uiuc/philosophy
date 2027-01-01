[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Relevance.lean) · [Client tests](../../Tests/StudyRelevance.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-relevance.json)

# Relevance logic

**How can an identity conditional hold at the designated point yet fail inside a larger implication?**

Propositions are sets of points. At a point x, A → B requires that combining x with every A point yields a B point. Test validity at a neutral point. The two-point example combines Boolean values by disjunction.

## Does A imply the identity conditional B → B?

It can fail. Let A hold only at the upper point and B only at zero. At zero, B → B holds. At the upper point, combining with zero produces the upper point, where B fails. The same model also refutes B → (A → B).

[`Relevant.identity_boundary`](../../Philosophy/Logic/Studies/Relevance.lean#L90) · [Record](../../Catalog/logics/studies/results/logic-relevance-relevant-identity-boundary.json)

## When can we supply an argument before its conditional?

A → ((A → B) → B) holds at zero for every valuation exactly when combining two points is commutative. Singleton propositions detect any difference in order.

[`Relevant.application_iff`](../../Philosophy/Logic/Studies/Relevance.lean#L46) · [Record](../../Catalog/logics/studies/results/logic-relevance-relevant-application-iff.json)

## Does exchange also allow a repeated use to collapse into one?

No. Addition of natural numbers is commutative, so application works in either order. A single unit added twice counts as two. This defeats contraction, which in the associative case requires idempotence.

[`Relevant.counting`](../../Philosophy/Logic/Studies/Relevance.lean#L104) · [Record](../../Catalog/logics/studies/results/logic-relevance-relevant-counting.json)

## Scope

This study uses the functional case of ternary semantics for implication. It varies the algebraic laws individually. Only the associative, commutative and idempotent examples are semilattices. It makes no completeness claim for a full relevance logic.

## Sources and credit

- [SEP · Relevance Logic](https://plato.stanford.edu/entries/logic-relevance/#Sem), §1, Semantics for Relevant Implication. Edwin Mares gives Routley and Meyer’s ternary clause, credits Urquhart’s precursor and explains how symmetry affects application.
- [Geometric Models for Relevant Logics](https://consequently.org/papers/geometric-models.pdf), §1, Models for relevant logics, pp. 2–3. Restall presents Alasdair Urquhart’s combination of information points and evaluation at zero in the implicational fragment of R.

## Compare

[Relevant logic B with Routley star](routley-star.md) · [Connexive logic](logic-connexive.md) · [Linear logic](logic-linear.md) · [Substructural logics and the Lambek calculus](logic-substructural.md)
