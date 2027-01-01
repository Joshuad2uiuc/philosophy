[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/WeakKleene.lean) · [Client tests](../../Tests/StudyWeakKleene.lean) · [Assumptions](../../Catalog/logics/studies/readings/pwk.json)

# Paraconsistent weak Kleene logic (PWK)

**Which premises can help rule out a false conclusion when undefined premises count as acceptable?**

An undefined atom makes every formula containing it undefined. PWK preserves nonfalsity, so both true and undefined premises count. Keep the premises whose atoms all occur in the conclusion and test whether those premises classically entail it.

## Does p ∧ q entail p?

No. Set p to false and leave q undefined. The conjunction is undefined and therefore acceptable in PWK, even though p is false.

[`Examples.pwk_projection_fails`](../../Philosophy/Logic/Studies/WeakKleene.lean#L228) · [Record](../../Catalog/logics/studies/results/pwk-examples-pwk-projection-fails.json)

## Can p and ¬p force an unrelated q?

No. Leave p undefined and set q to false. Both premises are undefined and the conclusion is false.

[`Examples.pwk_explosion_fails`](../../Philosophy/Logic/Studies/WeakKleene.lean#L235) · [Record](../../Catalog/logics/studies/results/pwk-examples-pwk-explosion-fails.json)

## Do the same premises entail q ∨ (p ∧ ¬p)?

Yes. Both premises can be acceptable together only when p is undefined. That value now spreads to the conclusion, even if q is false.

[`Examples.pwk_expanded_conclusion`](../../Philosophy/Logic/Studies/WeakKleene.lean#L242) · [Record](../../Catalog/logics/studies/results/pwk-examples-pwk-expanded-conclusion.json)

## General result

PWK accepts exactly the classical inferences supported by premises confined to the conclusion’s vocabulary.

[`pwk_iff`](../../Philosophy/Logic/Studies/WeakKleene.lean#L159) · [Record](../../Catalog/logics/studies/results/pwk-pwk-iff.json)

## Scope

The test covers single conclusions built with negation, conjunction and disjunction. It allows an empty set of retained premises, in which case the conclusion must be a classical tautology.

## Sources and credit

- [SEP · Many-Valued Logic](https://plato.stanford.edu/entries/logic-manyvalued/#TwoThreTrutValuGapsGlut), §2.2, From two to three truth values: gaps and gluts. João Marcos, Adam Přenosil and Paul Egré describe the weak Kleene tables and the PWK consequence rule associated with Halldén.
- [Characterizing Logical Consequence in Paraconsistent Weak Kleene](https://www.collegepublications.co.uk/downloads/silfs00029.pdf#page=189), Table 1, p. 167, and Theorem 14, p. 172. Ciuni and Carrara give the truth tables and characterize PWK using classical entailment, tautologies and a sufficient subset of premises.
- [Logics of left variable inclusion and Płonka sums of matrices](https://arxiv.org/abs/1804.08897), Definition 10 and Example 11, p. 8. The authors identify PWK with left variable inclusion for classical logic. We prove the subset test and the equivalent test using all premises that pass the atom restriction.

## Compare

[Bochvar’s weak Kleene logic (B₃)](bochvar.md) · [Strong Kleene logic and its neighbors](logic-manyvalued.md)
