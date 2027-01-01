[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Degrees.lean) · [Client tests](../../Tests/StudyDegrees.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-fuzzy.json)

# Łukasiewicz, Gödel and product fuzzy logics

**How much truth survives repeated applications of a partly true rule?**

Rational grades range from zero to one. Each strong conjunction has a matching implication. Residuation gives the exact trade between the degree of a rule and the bound on its conclusion.

## A rubric counts clarity twice. What happens to a clarity score of ¾?

Gödel conjunction keeps every repeated score unchanged. Łukasiewicz conjunction gives ½ and product gives 9/16.

[`Fuzzy.double_count`](../../Philosophy/Logic/Studies/Degrees.lean#L202) · [Record](../../Catalog/logics/studies/results/logic-fuzzy-fuzzy-double-count.json)

## Warmth scores ¾. How high must comfort score for “warm implies comfortable” to reach ¾?

The exact minimum is ½ for Łukasiewicz, ¾ for Gödel and 9/16 for product. Each bound is necessary and sufficient.

[`Fuzzy.comfort`](../../Philosophy/Logic/Studies/Degrees.lean#L218) · [Record](../../Catalog/logics/studies/results/logic-fuzzy-fuzzy-comfort.json)

## Tallness starts at degree one. If every implication from one person to the next scores at least ¾, what is guaranteed after four steps?

The sharp lower bounds for tallness after four steps are zero for Łukasiewicz, ¾ for Gödel and 81/256 for product. For each logic, one chain can attain the bound at every step.

[`Fuzzy.four_steps`](../../Philosophy/Logic/Studies/Degrees.lean#L260) · [`Fuzzy.chain_bound`](../../Philosophy/Logic/Studies/Degrees.lean#L240) · [`Fuzzy.tight`](../../Philosophy/Logic/Studies/Degrees.lean#L253) · [Record](../../Catalog/logics/studies/results/logic-fuzzy-fuzzy-four-steps.json)

## Scope

The calculations use rational grades and finite chains. Completeness over the real interval and the interpretation of vagueness remain open here.

## Sources and credit

- [SEP · Fuzzy Logic](https://plato.stanford.edu/entries/logic-fuzzy/#FuzzConnBaseTNorm), §1, Fuzzy connectives based on t-norms. Petr Cintula, Christian G. Fermüller and Carles Noguera present strong conjunctions and their residual implications.
- [SEP · Fuzzy Logic](https://plato.stanford.edu/entries/logic-fuzzy/#FuzzLogiVagu), §10, Fuzzy logic and vagueness. The authors explain how local tolerance enters a sorites argument. We use four steps for comparison.
- [Metamathematics of Fuzzy Logic](https://dai.fmph.uniba.sk/~guller/fuzzy/matlab_documentation_22/hajek.pdf#page=40), §2.1, Theorem 2.1.8, p. 30. Hájek derives the three implications from the corresponding conjunctions.

## Compare

[Supervaluation and vagueness](vagueness.md)
