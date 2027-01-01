[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Abstraction.lean) · [Client tests](../../Tests/StudyAbstraction.lean) · [Assumptions](../../Catalog/logics/studies/readings/logicism.json)

# Finite Hume’s principle and the logicist program

**How much arithmetic follows when numbers identify concepts of equal size?**

Hume’s principle identifies the numbers of two finite concepts exactly when a table pairs every member on one side with exactly one on the other, without omissions or repeats. The resulting objects can enter further counts.

## Can two guests and two chairs have the same number but different extensions?

Yes. An explicit seating plan pairs the guests with the chairs. Hume’s principle forces the same number, while Basic Law V distinguishes the groups because their members differ.

[`Numbers.seating`](../../Philosophy/Logic/Studies/Abstraction.lean#L201) · [Record](../../Catalog/logics/studies/results/logicism-numbers-seating.json)

## Can one finite list contain the numbers of every finite concept?

No. Start with the empty list and repeatedly add the number of the current list. Its earlier entries each count a shorter list, so the new number must be fresh. The process outgrows every finite inventory.

[`Numbers.no_finite_inventory`](../../Philosophy/Logic/Studies/Abstraction.lean#L253) · [Record](../../Catalog/logics/studies/results/logicism-numbers-no-finite-inventory.json)

## Does Hume’s principle decide whether Julius Caesar is the number of a pair?

No. Keep the object named Caesar fixed at label 2. Using list length makes Caesar the number of a pair. Adding three to every length leaves Caesar outside the range while preserving the equality of the numbers assigned to any two fixed rosters. Now count the distinct objects among Caesar and the number of a pair. That roster has one entry in the first interpretation and two in the second.

[`Numbers.caesar`](../../Philosophy/Logic/Studies/Abstraction.lean#L309) · [`Numbers.nested`](../../Philosophy/Logic/Studies/Abstraction.lean#L325) · [Record](../../Catalog/logics/studies/results/logicism-numbers-caesar.json)

## Scope

The proofs use Lean’s natural numbers and induction in the metatheory. They leave open whether Hume’s principle is logical and whether arithmetic reduces to pure logic.

## Sources and credit

- [SEP · Logicism and Neologicism](https://plato.stanford.edu/entries/logicism/#HumPriCaePro), §1.2.2, Hume’s Principle and the Caesar Problem. Neil Tennant presents Frege’s criterion for number identity and the problem of identifying an arbitrary individual with a number.
- [SEP · Logicism and Neologicism](https://plato.stanford.edu/entries/logicism/#FreTreNatNum), §1.2.4, Frege’s treatment of the natural numbers. Tennant describes zero, immediate succession and induction. Our construction adjoins the preceding roster’s number at each step.
- [SEP · Logicism and Neologicism](https://plato.stanford.edu/entries/logicism/#Exe), §4.3, Execution. Tennant discusses Heck’s restriction of Hume’s principle to finite extensions, motivating the scope of the examples.
- [Frege’s Principle](https://rkheck.frege.org/pdf/published/Originals/FregesPrinciple.pdf#page=2), p. 2 of the author’s PDF. Heck distinguishes proving Hume’s principle from using it to establish laws of arithmetic.

## Compare

[Ramified types in Principia Mathematica](principia-mathematica.md) · [Church’s simple type theory](type-theory-church.md) · [Russell’s class and self-membership](russell-lp.md) · [Frege’s Basic Law V for concept extensions](frege-logic.md) · [Second-order and higher-order quantification](logic-higher-order.md)
