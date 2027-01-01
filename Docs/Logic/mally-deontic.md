[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Mally.lean) · [Client tests](../../Tests/StudyMally.lean) · [Assumptions](../../Catalog/logics/studies/readings/mally-deontic.json)

# Mally’s deontic logic

**If a borrower misses a deadline, can returning the book on time still be a duty?**

Read “A requires B” as “if A holds here, B is obligatory here.” Mally’s Law I transfers a duty from B to C whenever B implies C at the current world. The repair tests that implication across all worlds and drops Law III, which moves “if A” inside the duty.

## Do Laws I, IV and V alone make every fact a duty and every duty a fact?

Yes. Any true claim follows materially from U, so Law I transfers the duty in IV to it. If a duty went unfulfilled, its false content would imply the negation of U. Law I would then make U require its own negation, which V forbids.

[`collapse`](../../Philosophy/Logic/Studies/Mally.lean#L59) · [Record](../../Catalog/logics/studies/results/mally-deontic-collapse.json)

## Could we restrict Law I and keep Law III?

Only at the price of collapse under the amended conditions. When P holds, “if P is false, P is obligatory” holds vacuously. Law III puts that conditional inside the duty. Its content entails P classically, so even the restricted rule makes P obligatory. The remaining laws exclude unfulfilled duties as well.

[`selection_iff`](../../Philosophy/Logic/Studies/Mally.lean#L93) · [Record](../../Catalog/logics/studies/results/mally-deontic-selection-iff.json)

## What happens when the borrower actually returns the book late?

In the repaired model only the punctual history is acceptable. Punctual return remains obligatory and lateness is a fact without being a duty. The implication from punctuality to lateness holds vacuously in the actual history and fails in the acceptable one. This same pair of histories refutes both original laws I and III.

[`overdue`](../../Philosophy/Logic/Studies/Mally.lean#L130) · [Record](../../Catalog/logics/studies/results/mally-deontic-overdue.json)

## Scope

This is a classical semantic reconstruction. The repair interprets U as truth and models Centrone’s rule RI′ with implication throughout a model. In the calculus the premise must be a theorem. The study does not establish completeness.

## Sources and credit

- [SEP · Mally’s Deontic Logic](https://plato.stanford.edu/entries/mally-deontic/#MallFormLang), §2, Mally’s Formal Language. Gert-Jan Lokhorst, Stefania Centrone and Pierluigi Minari explain Mally’s definition of a requirement and his constant U for the unconditionally obligatory.
- [SEP · Mally’s Deontic Logic](https://plato.stanford.edu/entries/mally-deontic/#MallAxio), §3, Mally’s Axioms. The five laws follow the entry’s reading of Mally’s 1926 system, including the choice in §3.4 to treat U as a constant in Law IV.
- [SEP · Mally’s Deontic Logic](https://plato.stanford.edu/entries/mally-deontic/#MengCrit), §6, Menger’s Criticism and the Deontic Collapse. Karl Menger identified the equivalence in 1939. We follow the entry’s later derivation, which isolates the laws used in each direction.
- [SEP · Mally’s Deontic Logic](https://plato.stanford.edu/entries/mally-deontic/#AlteDeonPrin), §10.2, Alternative Deontic Principles. Centrone’s amended system Mm keeps the definition of requirement, replaces Law I with a rule and drops Law III. The test of restoring III and the library example are our own.

## Compare

[Deontic logic and contrary-to-duty obligations](logic-deontic.md) · [Preference logic and comparisons of outcome sets](logic-preference.md)
