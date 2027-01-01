[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Quantifiers.lean) · [Client tests](../../Tests/StudyQuantifiers.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-classical.json)

# Classical first-order quantification

**When can a single witness serve everyone?**

All variables range over one nonempty domain. Names denote, equality is identity and binary relations can be arbitrary. Each new binder takes the first slot in the assignment.

## If one adviser advises everyone, does everyone have an adviser?

Yes. Choose the common adviser once and reuse that witness for each student.

[`share`](../../Philosophy/Logic/Studies/Quantifiers.lean#L81) · [Record](../../Catalog/logics/studies/results/logic-classical-share.json)

## If everyone has an adviser, must there be a common adviser?

No. In a group of two where each advises only themselves, both have advisers and neither advises both.

[`separate`](../../Philosophy/Logic/Studies/Quantifiers.lean#L87) · [Record](../../Catalog/logics/studies/results/logic-classical-separate.json)

## Must there be a student for whom the conditional ‘if this student passes, everyone passes’ holds?

Yes. A failing student makes the antecedent false. If nobody fails, any student works. The second case uses classical reasoning and an inhabited class.

[`pivotal`](../../Philosophy/Logic/Studies/Quantifiers.lean#L100) · [Record](../../Catalog/logics/studies/results/logic-classical-pivotal.json)

## Scope

The fragment includes constants and binary relations. It leaves out function symbols of positive arity and makes no claim about proof-system completeness.

## Sources and credit

- [SEP · Classical Logic](https://plato.stanford.edu/entries/logic-classical/#Sem), §4, Semantics. Stewart Shapiro and Teresa Kouri Kissel describe Tarskian satisfaction, including how a quantifier varies an assignment.
- [Foundation first-order semantics](https://github.com/FormalizedFormalLogic/Foundation/blob/9a1b8963da1e9669ce60034a7fa761ea9593bc2c/Foundation/FirstOrder/Tarski/Basic.lean), FFL.FirstOrder.Tarski.Struc, Semiterm.val and Semiformula.Eval. Foundation already provides first-order structures and a term and formula evaluator. This study uses an independent language to vary quantifier ranges and denotation.

## Compare

[Classical propositional logic](logic-propositional.md) · [Sentence connectives and their expressive limits](connectives-logic.md) · [Many-sorted quantification](logic-many-sorted.md)
