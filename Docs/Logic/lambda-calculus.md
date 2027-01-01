[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Lambda.lean) · [Client tests](../../Tests/StudyLambda.lean) · [Assumptions](../../Catalog/logics/studies/readings/lambda-calculus.json)

# The lambda calculus

**How can the choice of which function application to reduce first change the cost or prevent termination?**

Terms contain variables, abstractions and applications. A variable’s index records its distance from the binder. At each step the evaluator searches even beneath abstractions and chooses the first or last reducible application in a traversal that visits the root, function and argument in that order.

## What happens if we apply λx.λy.x y to a free y, then to z?

The answer is y z. Substitution shifts the incoming variable across the inner binder, keeping it free. Letting that binder capture y would instead give z z.

[`capture_boundary`](../../Philosophy/Logic/Studies/Lambda.lean#L169) · [Record](../../Catalog/logics/studies/results/lambda-calculus-capture-boundary.json)

## Can a term with a normal form run forever?

Yes. In K I Ω the function K I discards its argument. Leftmost reduction reaches the identity in two steps. Rightmost reduction repeatedly contracts Ω, reproducing the entire starting term after any number of steps.

[`strategy_boundary`](../../Philosophy/Logic/Studies/Lambda.lean#L189) · [Record](../../Catalog/logics/studies/results/lambda-calculus-strategy-boundary.json)

## When both orders terminate, is leftmost always faster?

No. In (λx. z x x) ((λy. y) w), leftmost copies the argument and needs three steps. Rightmost reduces it once before substitution and reaches the same normal form z w w in two.

[`duplication_cost`](../../Philosophy/Logic/Studies/Lambda.lean#L208) · [Record](../../Catalog/logics/studies/results/lambda-calculus-duplication-cost.json)

## Scope

This is untyped beta reduction without sharing. The examples count contractions and prove one infinite run. They leave general normalization, confluence and optimality open.

## Sources and credit

- [SEP · The Lambda Calculus](https://plato.stanford.edu/entries/lambda-calculus/#VarBouFre), §2.1, Variables, bound and free. Jesse Alama and Johannes Korbmacher explain why beta substitution must prevent free variables from becoming bound.
- [SEP · The Lambda Calculus](https://plato.stanford.edu/entries/lambda-calculus/#RedStr), §4.2, Reduction strategies. Alama and Korbmacher contrast leftmost and rightmost reduction on K I Ω and distinguish termination from optimality. We track the initial reducible applications K I and Ω explicitly.
- [Lambda calculus notation with nameless dummies](https://lawrencecpaulson.github.io/papers/deBruijn-nameless-dummies.pdf), §§6–7, substitution and shifting. De Bruijn gives simultaneous substitution with shifts across binders. Our version starts the indices at zero.

## Compare

[Combinatory logic with S and K](logic-combinatory.md) · [Church’s simple type theory](type-theory-church.md) · [Intuitionistic type theory](type-theory-intuitionistic.md)
