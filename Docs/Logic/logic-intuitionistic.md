[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Deduction.lean) · [Client tests](../../Tests/StudyDeduction.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-intuitionistic.json)

# Intuitionistic propositional logic

**When does the impossibility of refuting a claim give us the claim itself?**

Evidence persists along a reflexive and transitive relation. A disjunction needs a supported side now. An implication must work at every accessible stage, including the present. Negation means implication to absurdity.

## Can we refute the claim that either p or its negation holds?

Any such refutation would give us the right disjunct and defeat itself. Yet if p holds on just one of two terminal branches, the root supports neither excluded middle nor the weaker choice between ¬p and ¬¬p.

[`double_negated_decision`](../../Philosophy/Logic/Studies/Deduction.lean#L119) · [Record](../../Catalog/logics/studies/results/logic-intuitionistic-double-negated-decision.json)

## How much extra evidence makes ¬¬p imply p?

A decision between p and ¬p for this particular claim suffices. Without it, p may first hold on both terminal branches. Then the root supports ¬¬p while p still lacks support there.

[`stability_with_decision`](../../Philosophy/Logic/Studies/Deduction.lean#L130) · [Record](../../Catalog/logics/studies/results/logic-intuitionistic-stability-with-decision.json)

## Must one of p and q imply the other?

Yes when every pair of accessible stages is comparable. Persistence then rules out opposing counterexamples. On a fork, p alone on one branch and q alone on the other defeat both implications at the root.

[`linear_futures`](../../Philosophy/Logic/Studies/Deduction.lean#L142) · [Record](../../Catalog/logics/studies/results/logic-intuitionistic-linear-futures.json)

## Scope

The derivations are intuitionistic. The proof about linear futures uses classical reasoning about models. The examples give no completeness theorem or account of quantifiers.

## Sources and credit

- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#RejeTertNonDatu), §1, Rejection of Tertium Non Datur. Joan Moschovakis explains Brouwer’s objection to unrestricted excluded middle and the intuitionistic proof of its double negation.
- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#KripBethSemaForIntuLogi), §5.1, Kripke and Beth semantics for intuitionistic logic. Moschovakis gives Kripke’s forcing clauses, a branching counterexample to weak excluded middle and the comparison law on linear frames. We use persistent preorders and test linearity above one stage.
- [Semantical Analysis of Intuitionistic Logic I](https://doi.org/10.1016/S0049-237X%2808%2971685-9), §1, The model theory, pp. 94–95. Kripke gives the reflexive and transitive relation, persistence of atomic truth and the propositional clauses. Our evaluator treats the point of evaluation as an argument and defines negation through absurdity.

## Compare

[Intuitionistic predicate logic](intuitionistic-predicate.md) · [Quantified modal logic and the Barcan formulas](quantified-modal.md) · [Minimal propositional logic](minimal.md) · [Gödel–Dummett and Jankov intermediate logics](intermediate.md)
