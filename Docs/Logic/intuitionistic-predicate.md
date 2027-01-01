[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/ConstructiveQuantifiers.lean) · [Client tests](../../Tests/StudyConstructiveQuantifiers.lean) · [Assumptions](../../Catalog/logics/studies/readings/intuitionistic-predicate.json)

# Intuitionistic predicate logic

**When must a witness be available, and which individuals does a universal statement cover?**

In Kripke semantics for intuitionistic predicate logic (IQC), information persists as domains grow. An existential requires a witness here. A universal covers the current domain and every individual available at every later node.

## A single sample will test positive later. Is there already a positive sample?

No. The first node forces ¬∀x ¬P(x), equivalently ¬¬∃x P(x), while the sample supplies a witness only at the second node. A current witness always implies the negative test.

[`Delayed.sample`](../../Philosophy/Logic/Studies/ConstructiveQuantifiers.lean#L180) · [Record](../../Catalog/logics/studies/results/intuitionistic-predicate-delayed-sample.json)

## If both branches fill a post, is there one applicant whose appointment cannot be ruled out?

No. With two applicants present throughout, each loses on one branch. The root forces ¬¬∃x P(x) but fails to force ∃x ¬¬P(x). The reverse implication holds in every model.

[`Fork.split_decision`](../../Philosophy/Logic/Studies/ConstructiveQuantifiers.lean#L227) · [Record](../../Catalog/logics/studies/results/intuitionistic-predicate-fork-split-decision.json)

## If every registrant has checked in or registration has closed, may we conclude that everyone has checked in or registration has closed?

A newcomer can arrive unchecked when registration closes. The premise holds throughout, yet at the start neither conclusion is forced. Freezing the initial roster preserves the premise and restores the conclusion. This shift holds for every interpretation exactly when no accessible step adds individuals.

[`Roster.newcomer`](../../Philosophy/Logic/Studies/ConstructiveQuantifiers.lean#L261) · [Record](../../Catalog/logics/studies/results/intuitionistic-predicate-roster-newcomer.json)

## Scope

The study works directly with persistent propositions and families of them. It leaves out equality and proof-system completeness. The characterization of constant domains uses classical reasoning about the models.

## Sources and credit

- [SEP · Intuitionistic Logic](https://plato.stanford.edu/entries/logic-intuitionistic/#KripBethSemaForIntuLogi), §5.1, Kripke and Beth semantics for intuitionistic logic. Joan Moschovakis gives the Kripke forcing clauses and the delayed singleton countermodel. The branching example varies her construction.
- [Semantical Analysis of Intuitionistic Logic I](https://doi.org/10.1016/S0049-237X%2808%2971685-9), pp. 101–102, Figure 3 and accompanying note. Kripke gives the growing-domain countermodel, notes that the shift holds with a fixed domain and explains the two quantifier clauses. The registration example adapts his diagram.

## Compare

[Intuitionistic propositional logic](logic-intuitionistic.md) · [Quantified modal logic and the Barcan formulas](quantified-modal.md)
