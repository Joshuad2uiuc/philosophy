[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Combinators.lean) · [Client tests](../../Tests/StudyCombinators.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-combinatory.json)

# Combinatory logic with S and K

**How much can we compute with application and just two combinators?**

K a b returns a, and S f g a becomes (f a) (g a). A step may contract either side of an application. To eliminate one binder, bracket abstraction marks its variable separately from all free names.

## If two terms return every input unchanged, must one reduce to the other?

No. S K K and S K (K K) both return their argument. Each is already irreducible before application, and the terms are distinct.

[`identity_observations`](../../Philosophy/Logic/Studies/Combinators.lean#L102) · [Record](../../Catalog/logics/studies/results/logic-combinatory-identity-observations.json)

## Can S and K implement a binder that uses its input twice?

Yes. Compiling λx. y (x x) and applying it to a reduces to y (a a). The proof gives substitution for every body in this fragment, including those that ignore the input.

[`bracket_applied`](../../Philosophy/Logic/Studies/Combinators.lean#L131) · [Record](../../Catalog/logics/studies/results/logic-combinatory-bracket-applied.json)

## Can one choice finish a computation while another keeps it running?

Yes. Write I for S K K and D for S I I. In K K (D D) the outer K immediately returns K. Reducing D D first leads back to the starting term by a nonempty cycle.

[`reduction_choice`](../../Philosophy/Logic/Studies/Combinators.lean#L162) · [Record](../../Catalog/logics/studies/results/logic-combinatory-reduction-choice.json)

## Scope

These are directed reductions in untyped combinatory logic. The binder example treats one abstraction over a body without further binders. No general normalization or extensional equality theorem is assumed.

## Sources and credit

- [SEP · Combinatory Logic](https://plato.stanford.edu/entries/logic-combinatory/#ReduEquaTheiForm), §2.1, Reduction, equality and their formalizations, inequational calculus. Katalin Bimbó gives the S and K rules and closure under application, and distinguishes an extra rule for extensionality.
- [SEP · Combinatory Logic](https://plato.stanford.edu/entries/logic-combinatory/#ExisFixePoinCombComp), §2.3, The existence of fixed points and combinatorial completeness. Bimbó presents Schönfinkel’s basis, alternative identities, self-application and the clauses for bracket abstraction.
- [On the Complexity of the Standard Translation of Lambda Calculus into Combinatory Logic](https://doi.org/10.4467/20842589RM.18.002.8835), Definition 1.7 and Fact 1.8, p. 23. The substitution property motivates our directed proof. Our variant uses S on every application, even a constant one.
- [SEP · The Lambda Calculus](https://plato.stanford.edu/entries/lambda-calculus/#RedStr), §4.2, Reduction strategies. Jesse Alama and Johannes Korbmacher distinguish reaching a normal form from ensuring a reduction strategy finds it. The example here uses S and K.

## Compare

[The lambda calculus](lambda-calculus.md) · [Church’s simple type theory](type-theory-church.md) · [Intuitionistic type theory](type-theory-intuitionistic.md)
