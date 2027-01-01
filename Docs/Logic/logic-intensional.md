[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Intensions.lean) · [Client tests](../../Tests/StudyIntensions.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-intensional.json)

# Intensional logic and the scope of possibility

**When can a description be evaluated before moving to another possible world?**

An individual concept picks one object at each world from a fixed domain. A de re reading follows the present object into an accessible world. A de dicto reading looks up the description there.

## When do the two scope readings agree for every property?

Exactly when the concept keeps its current value at every accessible world. To detect any change, test for the present object at the particular world where the value changes.

[`Concept.scope_iff_rigid`](../../Philosophy/Logic/Studies/Intensions.lean#L36) · [Record](../../Catalog/logics/studies/results/logic-intensional-concept-scope-iff-rigid.json)

## Can we replace the chair by the name of today’s chair when asking about tomorrow?

The two expressions agree today. Tomorrow the office changes hands. Following today’s holder and looking up tomorrow’s holder then give opposite answers to each of the two identity tests.

[`Concept.rotating_chair`](../../Philosophy/Logic/Studies/Intensions.lean#L55) · [Record](../../Catalog/logics/studies/results/logic-intensional-concept-rotating-chair.json)

## If everyone has a name at every time, must some available expression always name the chair?

No. Constant names cover both people at both times, but no single constant name tracks the changing chair.

[`Concept.coverage_without_choice`](../../Philosophy/Logic/Studies/Intensions.lean#L84) · [Record](../../Catalog/logics/studies/results/logic-intensional-concept-coverage-without-choice.json)

## Scope

This fragment uses total concepts. The converse test ranges over all world-sensitive properties, which may exceed those expressible in a particular language.

## Sources and credit

- [SEP · Intensional Logic](https://plato.stanford.edu/entries/logic-intensional/#SemFor), §3.4, The Semantics Formally, equations (2)–(4). Melvin Fitting gives the implication from local rigidity to agreement between the two scopes in first-order intensional logic.
- [SEP · Intensional Logic](https://plato.stanford.edu/entries/logic-intensional/#SemFor), §3.4.2, Possible Extra Requirements, equations (16)–(17) and the following choice schema. Fitting separates naming every object at a state from having a concept that selects witnesses across states.
- [First-order intensional logic](https://doi.org/10.1016/j.apal.2003.11.014), §5.1, De Re/De Dicto Difficulties, author’s manuscript · [manuscript](https://id144254.securedata.net/melvinfitting/bookspapers/pdf/papers/foil.pdf). The two readings of possibility differ in where the object of predication is selected.

## Compare

[Quantified modal logic and the Barcan formulas](quantified-modal.md) · [Positive and negative free logic](logic-free.md)
