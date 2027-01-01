[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Relevance.lean) · [Client tests](../../Tests/StudyRelevance.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-connexive.json)

# Connexive logic

**What makes a denial of a conditional hold now, before its antecedent is established?**

In Wansing’s constructive system C, evidence for and against a claim persists as information grows. The denial of A → B requires evidence against B at every extension with evidence for A. Negation swaps the two kinds of evidence.

## Does C always support the denial of A → ¬A?

Yes. Both Aristotle schemata and both Boethius schemata hold. For material implication a false antecedent already defeats one of each pair.

[`Connexive.theses`](../../Philosophy/Logic/Studies/Relevance.lean#L167) · [Record](../../Catalog/logics/studies/results/logic-connexive-connexive-theses.json)

## If A and evidence against B arrive together tomorrow, when can we deny A → B?

In the two-stage model C supports the denial today because every stage supporting A also counts against B. N4 requires A at the current stage, so its denial waits until tomorrow. Both positive tests fail today.

[`Connexive.advance_denial`](../../Philosophy/Logic/Studies/Relevance.lean#L178) · [Record](../../Catalog/logics/studies/results/logic-connexive-connexive-advance-denial.json)

## Does accepting a conditional together with its denial make everything follow?

No. The conditional from A and its negation to their disjunction is valid, and so is its denial. A one-state model still refutes the inference from a contradiction to an unrelated claim.

[`Connexive.contradiction_boundary`](../../Philosophy/Logic/Studies/Relevance.lean#L191) · [Record](../../Catalog/logics/studies/results/logic-connexive-connexive-contradiction-boundary.json)

## Scope

These are semantic results for propositional C, with selected comparisons to Nelson’s N4 and material implication. Other connexive systems can use different clauses or reject contradictions.

## Sources and credit

- [SEP · Connexive Logic](https://plato.stanford.edu/entries/logic-connexive/#preamble), Introduction, schemata AT, AT′, BT and BT′. Heinrich Wansing presents the modern schemata called Aristotle’s and Boethius’ theses and discusses the history of their attribution.
- [SEP · Connexive Logic](https://plato.stanford.edu/entries/logic-connexive/#ConConLog), §4.5.1, FDE-based constructive connexive logic. Wansing gives his system C, the contrasting N4 falsification clause and the example of a valid conditional whose denial is also valid.

## Compare

[Relevant logic B with Routley star](routley-star.md) · [Relevance logic](logic-relevance.md) · [Linear logic](logic-linear.md) · [Substructural logics and the Lambek calculus](logic-substructural.md)
