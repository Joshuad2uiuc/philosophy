[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Star.lean) · [Client tests](../../Tests/StudyStar.lean) · [Assumptions](../../Catalog/logics/studies/readings/routley-star.json)

# Relevant logic B with Routley star

**Can a contradiction coexist with a working rule of modus ponens?**

A proposition holds at a set of points. Negation tests for absence at a paired point, and pairing twice returns to the original point. A → B at w requires B at y for each link Rwxy with A at x. At each normal point the linked pairs are exactly those with x = y. Consequence preserves truth at normal points.

## Can p and ¬p both hold without q or p → q?

Yes. Take two points 0 and 1 paired by star, with only 0 normal. Let p hold only at 0 and q only at 1. At 0 both p and ¬p hold. The link R000 defeats p → q, even though ¬p ∨ q holds there. At 1 neither p nor ¬p holds.

[`conflicting_reports`](../../Philosophy/Logic/Studies/Star.lean#L149) · [Record](../../Catalog/logics/studies/results/routley-star-conflicting-reports.json)

## Does modus ponens guarantee the formula ((A → B) ∧ A) → B?

No. The rule works at all normal points. The formula requires Rwww at every point for all assignments. Combining points by exclusive or sends 1 and 1 to 0, so at 1 we have q → p and q without p. Ordinary Boolean or validates the formula.

[`detachment_boundary`](../../Philosophy/Logic/Studies/Star.lean#L161) · [Record](../../Catalog/logics/studies/results/routley-star-detachment-boundary.json)

## Which of the two tables validates (A → B) → (¬B → ¬A)?

Exclusive or does. Its links satisfy C8, which sends Rabc to Ra(c*)(b*). Ordinary or fails this test. At 1 it makes p → q true and ¬q → ¬p false. Contraposition as an inference at normal points survives in both models.

[`contraposition_boundary`](../../Philosophy/Logic/Studies/Star.lean#L180) · [Record](../../Catalog/logics/studies/results/routley-star-contraposition-boundary.json)

## Scope

This is the simplified propositional semantics for B. Two examples connect it to the functional implication study. The general results allow arbitrary links at non-normal points. Completeness and the stronger logic R are outside the study.

## Sources and credit

- [SEP · Paraconsistent Logic](https://plato.stanford.edu/entries/logic-paraconsistent/#ReleLogi), §3.7, Relevant Logics. Graham Priest, Koji Tanaka and Zach Weber explain the star operation and the simplified semantics of Priest, Sylvan and Restall.
- [SEP · Relevance Logic](https://plato.stanford.edu/entries/logic-relevance/#Sem), §1, Semantics for Relevant Implication. Edwin Mares presents Routley and Meyer’s ternary clause and distinguishes detachment as a rule from its expression as a conditional.
- [SEP · Relevance Logic](https://plato.stanford.edu/entries/logic-relevance/#Neg), §2, Semantics for Negation. Mares credits Richard and Val Routley with the star treatment of negation.
- [Relevant Logics](https://doi.org/10.1017/CBO9780511801174.013), §§10.2.4–10.2.8 and §10.4.2, condition C8. Priest specifies B’s normality condition and gives C8 as an additional constraint on links.

## Compare

[Relevance logic](logic-relevance.md) · [Connexive logic](logic-connexive.md)
