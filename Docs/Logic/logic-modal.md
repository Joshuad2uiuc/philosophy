[Logic](../Logic.md) · [Lean module](../../Philosophy/Logic/Studies/Modal.lean) · [Client tests](../../Tests/StudyModal.lean) · [Assumptions](../../Catalog/logics/studies/readings/logic-modal.json)

# Normal modal logic from K to S5

**Which properties of accessibility turn a claim about possible worlds into a valid inference?**

A box requires truth at every accessible world. A diamond requires a witness among those worlds. Varying the proposition over all sets of worlds tests whether an inference depends on the frame alone.

## If p and the implication from p to q are both necessary, must q be necessary?

Yes. At each accessible world the two premises yield q by modus ponens. This works on every frame, giving the distribution axiom of K.

[`distribution`](../../Philosophy/Logic/Studies/Modal.lean#L33) · [Record](../../Catalog/logics/studies/results/logic-modal-distribution.json)

## If every necessity is possible (D), must it also be true here (T)?

No. Two worlds that can only move to each other always have an exit. A proposition true only at the other world is necessary here and false here.

[`switch_frame`](../../Philosophy/Logic/Studies/Modal.lean#L96) · [Record](../../Catalog/logics/studies/results/logic-modal-switch-frame.json)

## In S4, must a possibility remain possible after every move, as axiom 5 requires?

No. On a one-way street where waiting is allowed, accessibility is reflexive and transitive. Staying at the starting point is possible there. Once you move on, returning is impossible.

[`s4_without_five`](../../Philosophy/Logic/Studies/Modal.lean#L106) · [Record](../../Catalog/logics/studies/results/logic-modal-s4-without-five.json)

## General result

On the frames considered here, T and 5 together characterize equivalence relations.

[`s5_iff`](../../Philosophy/Logic/Studies/Modal.lean#L82) · [Record](../../Catalog/logics/studies/results/logic-modal-s5-iff.json)

## Scope

The proofs characterize individual schemes D, T, B, 4 and 5 and their combination T with 5 for S5. They leave deductive completeness open.

## Sources and credit

- [SEP · Modal Logic](https://plato.stanford.edu/entries/logic-modal/#ModLog), §2, Modal Logics. James Garson presents distribution and necessitation in K, named for Saul Kripke.
- [SEP · Modal Logic](https://plato.stanford.edu/entries/logic-modal/#PosWorSem), §6, Possible Worlds Semantics. Garson gives the accessibility interpretation of necessity and possibility.
- [SEP · Modal Logic](https://plato.stanford.edu/entries/logic-modal/#ModAxiConFra), §7, Modal Axioms and Conditions on Frames. Garson relates axiom schemes to conditions on accessibility. We use T for the scheme he calls M.

## Compare

[Quantified modal logic and the Barcan formulas](quantified-modal.md) · [Hybrid logic with names and a binder](logic-hybrid.md) · [Strict and variably strict conditionals](logic-conditionals.md) · [Provability logic GL](logic-provability.md)
