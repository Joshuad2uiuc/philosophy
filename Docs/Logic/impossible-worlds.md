[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/ModalAlternatives.lean) · [Client tests](../../Tests/StudyModalAlternatives.lean) · [Assumptions](../../Catalog/logics/studies/readings/impossible-worlds.json)

# Impossible worlds and limits on inference

**Which inferences survive when an ordinary world can access a point that ignores some logical rules?**

Only ordinary worlds count when testing validity. One kind of exceptional point keeps propositional reasoning but makes every box false. A more permissive point uses a record that assigns truth separately to whole formulas.

## If every ordinary point validates the necessity of p implying itself, can we put a second box around that claim?

No. When all points respect propositional rules, p implies itself everywhere. One box is valid. A reachable point where every box is false defeats the second box at the ordinary point.

[`Worlds.one_box_only`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L242) · [Record](../../Catalog/logics/studies/results/impossible-worlds-worlds-one-box-only.json)

## Can an observer know a conjunction but lack knowledge of its first part?

Yes. Both ordinary and exceptional points affirm the conjunction. The open record omits the first part. With both points ordinary the inference holds again, even though accessibility stays unchanged.

[`Worlds.missing_part`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L279) · [Record](../../Catalog/logics/studies/results/impossible-worlds-worlds-missing-part.json)

## Can we restore that inference without making the observer know every logical truth?

Yes. Require the record to include the first part of each conjunction it affirms. The observer can then extract the first part, while the record still omits even the implication from p to itself.

[`Worlds.limited_closure`](../../Philosophy/Logic/Studies/ModalAlternatives.lean#L308) · [Record](../../Catalog/logics/studies/results/impossible-worlds-worlds-limited-closure.json)

## Scope

This fragment has atoms, implication, conjunction and a box. We use the box for necessity in the first example and knowledge in the others. The examples test semantic rules without settling what impossible worlds are.

## Sources and credit

- [SEP · Impossible Worlds](https://plato.stanford.edu/entries/impossible-worlds/#ImpWorNonNorModLog), §5.1 Impossible Worlds in Non-Normal Modal Logics. Francesco Berto and Mark Jago explain Kripke’s exceptional points and the failure of repeated necessitation. Our example uses a self-implication.
- [SEP · Impossible Worlds](https://plato.stanford.edu/entries/impossible-worlds/#ImpWorEpiLog), §5.3 Impossible Worlds in Epistemic Logic. Berto and Jago describe Rantala’s treatment of complex formulas at open worlds. The restricted record in the final example is our proposed test.
- [Impossible Worlds](https://research-repository.st-andrews.ac.uk/bitstream/handle/10023/18355/Impossible_Worlds_OUP.pdf?isAllowed=y&sequence=1), §5.3, pp. 112–114. Sets out the normal-world test for consequence and the problem of entirely unconstrained records.

## Compare

[Neighborhood semantics for evidence](neighborhood.md) · [Multi-modal logic and product frames](phil-multimodallogic.md)
